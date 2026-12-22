//! Assignment-generated type constraints through the real native solver.
#![forbid(unsafe_code)]
use fln_core::expr::{BinderInfo, Expr, FVarId, Literal, MVarId, NatLit};
use fln_core::level::{LMVarId, Level};
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::Outcome;
use fln_elab::constraint::ConstraintKind;
use fln_elab::constraint::unify::{UnificationBudget, UnificationError, UnificationTransparency};
use fln_elab::mvar::MetavarKind;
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
fn pi(domain: Expr, body: Expr) -> Expr {
    Expr::forall_e(name("x"), domain, body, BinderInfo::Default)
}
fn budget() -> UnificationBudget {
    UnificationBudget::new(Budget::for_stack_bytes(1024 * 1024))
}
fn transaction() -> ElabTxn {
    ElabTxn::new(
        bootstrap_nat_environment(budget().kernel).unwrap(),
        KVMap::new(),
        19,
    )
}
fn goal(txn: &mut ElabTxn, text: &str, type_: Expr) -> MVarId {
    let id = MVarId(name(text));
    txn.mvars.declare(
        id.clone(),
        id.0.clone(),
        type_,
        txn.lctx.clone(),
        MetavarKind::Natural,
        0,
        None,
    );
    id
}
fn local(txn: &mut ElabTxn, text: &str, type_: Expr) -> Expr {
    let id = FVarId(name(text));
    txn.lctx
        .add_param(id.clone(), id.0.clone(), type_, BinderInfo::Default);
    Expr::fvar(id)
}
fn unchanged(actual: &ElabTxn, before: &ElabTxn) {
    let mut expected = before.clone();
    expected.budget.heartbeats_consumed = actual.budget.heartbeats_consumed;
    assert_eq!(actual, &expected);
}
fn pair() -> (ElabTxn, MVarId, MVarId) {
    let mut txn = transaction();
    let a = goal(&mut txn, "A", Expr::sort(Level::one()));
    let x = goal(&mut txn, "value", Expr::mvar(a.clone()));
    (txn, a, x)
}

#[test]
fn a_literal_assignment_infers_its_missing_type_in_both_orientations() {
    for reverse in [false, true] {
        let (mut txn, a, x) = pair();
        let env = txn.env.clone();
        let (left, right) = (Expr::mvar(x.clone()), numeral(7));
        let (left, right) = if reverse {
            (right, left)
        } else {
            (left, right)
        };
        let report = txn.unify(&left, &right, budget()).unwrap();
        assert_eq!(txn.mvars.get_assigned_expr(&a), Some(&nat()));
        assert_eq!(txn.mvars.get_assigned_expr(&x), Some(&numeral(7)));
        assert_eq!(report.kernel_checks, 4);
        assert!(report.residual_metavariables.is_empty());
        assert_eq!(txn.env, env);
    }
}

#[test]
fn inferred_types_propagate_their_universe_without_defaulting() {
    let mut txn = transaction();
    let u = LMVarId(name("u"));
    let a = goal(&mut txn, "A", Expr::sort(Level::mvar(u.clone())));
    let x = goal(&mut txn, "value", Expr::mvar(a.clone()));
    let report = txn.unify(&Expr::mvar(x), &numeral(3), budget()).unwrap();
    assert_eq!(txn.mvars.get_assigned_expr(&a), Some(&nat()));
    assert_eq!(
        txn.universes.instantiate(&Level::mvar(u.clone())).unwrap(),
        Level::one()
    );
    assert_eq!(report.universe_assignments, vec![u]);
    assert_eq!(report.kernel_checks, 4);
}

#[test]
fn a_neutral_value_infers_dependent_type_indices() {
    let mut txn = transaction();
    let family = local(&mut txn, "Family", pi(nat(), Expr::sort(Level::one())));
    let value_type = Expr::app(family.clone(), numeral(5));
    let value = local(&mut txn, "known", value_type);
    let index = goal(&mut txn, "index", nat());
    let expected = Expr::app(family, Expr::mvar(index.clone()));
    let x = goal(&mut txn, "value", expected);
    let report = txn.unify(&Expr::mvar(x), &value, budget()).unwrap();
    assert_eq!(txn.mvars.get_assigned_expr(&index), Some(&numeral(5)));
    assert_eq!(report.kernel_checks, 4);
}

#[test]
fn applied_patterns_infer_a_dependent_result_type_family() {
    let mut txn = transaction();
    let family = goal(&mut txn, "Family", pi(nat(), Expr::sort(Level::one())));
    let f = goal(
        &mut txn,
        "function",
        pi(
            nat(),
            Expr::app(Expr::mvar(family.clone()), Expr::bvar(0).unwrap()),
        ),
    );
    let x = local(&mut txn, "argument", nat());
    let report = txn
        .unify(&Expr::app(Expr::mvar(f.clone()), x.clone()), &x, budget())
        .unwrap();
    let family_value = Expr::lam(name("n"), nat(), nat(), BinderInfo::Default);
    // Binder names are not part of conversion; check both assignments through
    // the normal unifier instead of asserting the fresh binder's spelling.
    txn.unify(&Expr::mvar(family), &family_value, budget())
        .unwrap();
    let identity = Expr::lam(
        name("n"),
        nat(),
        Expr::bvar(0).unwrap(),
        BinderInfo::Default,
    );
    txn.unify(&Expr::mvar(f), &identity, budget()).unwrap();
    assert_eq!(report.kernel_checks, 4);
    assert!(report.residual_metavariables.is_empty());
}

#[test]
fn neutral_application_type_hints_do_not_skip_argument_checking() {
    for invalid in [false, true] {
        let mut txn = transaction();
        let op = local(&mut txn, "op", pi(nat(), nat()));
        let a = goal(&mut txn, "A", Expr::sort(Level::one()));
        let x = goal(&mut txn, "value", Expr::mvar(a.clone()));
        let argument = if invalid {
            Expr::sort(Level::zero())
        } else {
            numeral(7)
        };
        let value = Expr::app(op, argument);
        let before = txn.clone();
        let outcome = txn.unify(&Expr::mvar(x), &value, budget());
        if invalid {
            assert!(
                matches!(outcome, Err(UnificationError::AssignmentCheck { outcome, .. })
                if matches!(*outcome, Outcome::Complete(Verdict::Rejected { .. })))
            );
            unchanged(&txn, &before);
        } else {
            assert_eq!(outcome.unwrap().kernel_checks, 4);
            assert_eq!(txn.mvars.get_assigned_expr(&a), Some(&nat()));
        }
    }
}

#[test]
fn sort_assignments_infer_successor_universes_not_cumulativity() {
    let mut txn = transaction();
    let a = goal(
        &mut txn,
        "A",
        Expr::sort(Level::succ(Level::one()).unwrap()),
    );
    let x = goal(&mut txn, "value", Expr::mvar(a.clone()));
    let report = txn
        .unify(&Expr::mvar(x), &Expr::sort(Level::zero()), budget())
        .unwrap();
    assert_eq!(
        txn.mvars.get_assigned_expr(&a),
        Some(&Expr::sort(Level::one()))
    );
    assert_eq!(report.kernel_checks, 4);
}

#[test]
fn queued_type_inference_does_not_count_awakened_obligations_as_solved() {
    let (mut txn, a, x) = pair();
    let selected = txn.postpone(
        ConstraintKind::DefEq {
            lhs: Expr::mvar(x.clone()),
            rhs: numeral(11),
        },
        0,
    );
    let watcher = txn.postpone(
        ConstraintKind::HasType {
            expr: Expr::mvar(x.clone()),
            expected_type: Expr::mvar(a.clone()),
        },
        0,
    );
    let report = txn
        .solve_defeq_constraints_with(&[selected], budget(), &|| false)
        .unwrap();
    assert_eq!(report.unification.awakened.len(), 1);
    assert_eq!(report.unification.awakened[0].id, watcher);
    assert!(matches!(
        report.unification.awakened[0].kind,
        ConstraintKind::HasType { .. }
    ));
    assert_eq!(report.solved, vec![selected]);
    assert_eq!(report.unification.kernel_checks, 4);
    assert_eq!(txn.mvars.get_assigned_expr(&a), Some(&nat()));
    assert_eq!(txn.mvars.get_assigned_expr(&x), Some(&numeral(11)));
}

#[test]
fn inference_cannot_assign_opaque_or_deeper_type_holes() {
    for (kind, depth) in [(MetavarKind::SyntheticOpaque, 0), (MetavarKind::Natural, 1)] {
        let mut txn = transaction();
        let a = MVarId(name("A"));
        txn.mvars.declare(
            a.clone(),
            a.0.clone(),
            Expr::sort(Level::one()),
            txn.lctx.clone(),
            kind,
            depth,
            None,
        );
        let x = goal(&mut txn, "value", Expr::mvar(a));
        let before = txn.clone();
        assert!(matches!(
            txn.unify(&Expr::mvar(x), &numeral(7), budget()),
            Err(UnificationError::Deferred(_))
        ));
        unchanged(&txn, &before);
    }
}

#[test]
fn inferred_types_cannot_escape_an_older_metavariable_context() {
    let mut txn = transaction();
    let a = goal(&mut txn, "A", Expr::sort(Level::one()));
    let t = local(&mut txn, "T", Expr::sort(Level::one()));
    let value = local(&mut txn, "known", t);
    let x = goal(&mut txn, "value", Expr::mvar(a));
    let before = txn.clone();
    assert!(matches!(
        txn.unify(&Expr::mvar(x), &value, budget()),
        Err(UnificationError::Deferred(_))
    ));
    unchanged(&txn, &before);
}

#[test]
fn a_later_failure_rolls_back_inferred_types_and_values() {
    let (mut txn, _, x) = pair();
    let before = txn.clone();
    assert!(matches!(
        txn.unify_many_with(
            &[(Expr::mvar(x), numeral(7)), (numeral(0), numeral(1)),],
            budget(),
            &|| false
        ),
        Err(UnificationError::Deferred(_))
    ));
    unchanged(&txn, &before);
    assert!(txn.budget.heartbeats_consumed > 0);
}

#[test]
fn resource_stops_and_final_cancellation_do_not_publish_inferred_types() {
    let (base, _, x) = pair();
    let equation = [(Expr::mvar(x.clone()), numeral(7))];
    let polls = Cell::new(0usize);
    base.clone()
        .unify_many_with(&equation, budget(), &|| {
            polls.set(polls.get() + 1);
            false
        })
        .unwrap();
    let total = polls.get();
    for stop in [0, total / 2, total - 1] {
        let mut txn = base.clone();
        let polls = Cell::new(0usize);
        assert!(matches!(
            txn.unify_many_with(&equation, budget(), &|| {
                let current = polls.get();
                polls.set(current + 1);
                current >= stop
            }),
            Err(UnificationError::Cancelled)
        ));
        unchanged(&txn, &base);
    }
    let mut txn = base.clone();
    let mut limited = budget();
    limited.max_assignments = 1;
    assert!(matches!(
        txn.unify(&Expr::mvar(x), &numeral(7), limited),
        Err(UnificationError::AssignmentLimit { limit: 1 })
    ));
    unchanged(&txn, &base);
    txn.unify_many_with(&equation, budget(), &|| false).unwrap();
}

#[test]
fn assignment_typing_still_checks_the_sort_of_an_inferred_type() {
    let mut txn = transaction();
    // A : Prop cannot be assigned Nat : Type, even though value : A can
    // syntactically acquire a natural-number value and generate A = Nat.
    let a = goal(&mut txn, "A", Expr::sort(Level::zero()));
    let x = goal(&mut txn, "value", Expr::mvar(a.clone()));
    let before = txn.clone();
    assert!(matches!(txn.unify(&Expr::mvar(x), &numeral(7), budget()),
        Err(UnificationError::AssignmentCheck { id, outcome })
            if id == a && matches!(*outcome, Outcome::Complete(Verdict::Rejected { .. }))));
    unchanged(&txn, &before);
}

#[test]
fn a_closed_type_mismatch_retains_the_real_kernel_rejection() {
    let mut txn = transaction();
    let x = goal(&mut txn, "value", nat());
    let before = txn.clone();
    assert!(
        matches!(txn.unify(&Expr::mvar(x), &Expr::sort(Level::zero()), budget()),
        Err(UnificationError::AssignmentCheck { outcome, .. })
            if matches!(*outcome, Outcome::Complete(Verdict::Rejected { .. })))
    );
    unchanged(&txn, &before);
}

fn carrier_alias(txn: &mut ElabTxn, text: &str, value: Expr) -> Expr {
    use fln_env::constants::{
        ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
    };
    let declaration = DefinitionVal {
        base: ConstantVal {
            name: name(text),
            level_params: vec![],
            type_: Expr::sort(Level::one()),
        },
        value,
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: vec![name(text)],
    };
    assert!(matches!(
        fln_kernel::check(
            &txn.env,
            &fln_kernel::Declaration::Defn(declaration.clone()),
            budget().kernel,
        ),
        Outcome::Complete(Verdict::Accepted { .. })
    ));
    txn.env = txn.env.add_decl(ConstantInfo::Defn(declaration)).unwrap();
    Expr::const_(name(text), vec![])
}

#[test]
fn closed_assignment_types_preserve_default_opacity_and_batch_atomicity() {
    let mut base = transaction();
    let hidden = carrier_alias(&mut base, "HiddenCarrier", nat());
    let wrapped = carrier_alias(&mut base, "CarrierWrapper", hidden.clone());
    base.env = fln_elab::reducibility::register(
        &base.env,
        &name("HiddenCarrier"),
        fln_elab::reducibility::Reducibility::Irreducible,
    )
    .unwrap();
    let visible = local(&mut base, "visible", nat());
    let opaque = local(&mut base, "opaque", hidden.clone());
    for (expected, value) in [
        (hidden.clone(), visible.clone()),
        (wrapped.clone(), visible),
        (nat(), opaque.clone()),
    ] {
        for mode in [
            UnificationTransparency::Abbreviations,
            UnificationTransparency::Instances,
            UnificationTransparency::Default,
        ] {
            for reverse in [false, true] {
                let mut txn = base.clone();
                let earlier = goal(&mut txn, "beforeFailure", nat());
                let target = goal(&mut txn, "opaqueAssignment", expected.clone());
                let pair = (Expr::mvar(target), value.clone());
                let pair = if reverse { (pair.1, pair.0) } else { pair };
                let before = txn.clone();
                let mut limits = budget();
                limits.transparency = mode;
                assert!(matches!(
                    txn.unify_many_with(
                        &[(Expr::mvar(earlier), numeral(9)), pair],
                        limits,
                        &|| false,
                    ),
                    Err(UnificationError::Deferred(_))
                ));
                unchanged(&txn, &before);
            }
        }
    }
    for expected in [hidden.clone(), wrapped.clone()] {
        let mut txn = base.clone();
        let target = goal(&mut txn, "sameCarrier", expected.clone());
        let mut limits = budget();
        limits.transparency = UnificationTransparency::Default;
        txn.unify(&Expr::mvar(target), &opaque, limits).unwrap();
        let mut txn = base.clone();
        let target = goal(&mut txn, "sameCarrier", expected.clone());
        let before = txn.clone();
        let result = txn.unify(&Expr::mvar(target), &opaque, budget());
        if expected == hidden {
            result.unwrap();
        } else {
            assert!(matches!(result, Err(UnificationError::Deferred(_))));
            unchanged(&txn, &before);
        }
    }
    let mut txn = base;
    let target = goal(&mut txn, "explicitAll", nat());
    let mut all = budget();
    all.transparency = UnificationTransparency::SafeDefinitions;
    txn.unify(&Expr::mvar(target), &opaque, all).unwrap();
}

#[test]
fn closed_assignment_types_use_at_least_implicit_transparency() {
    let mut base = transaction();
    let carrier = carrier_alias(&mut base, "OrdinaryCarrier", nat());
    let marked = carrier_alias(&mut base, "MarkedCarrier", nat());
    base.env = fln_elab::reducibility::register(
        &base.env,
        &name("MarkedCarrier"),
        fln_elab::reducibility::Reducibility::ImplicitReducible,
    )
    .unwrap();
    let value = local(&mut base, "value", nat());
    // Lean 4.36 checkTypesAndAssign uses withImplicitConfig by default.
    // The solver's None mode disables native delta and retains K1 checking.
    for (mode, opens_ordinary) in [
        (UnificationTransparency::None, true),
        (UnificationTransparency::Abbreviations, false),
        (UnificationTransparency::Instances, false),
        (UnificationTransparency::Implicit, false),
        (UnificationTransparency::Default, true),
        (UnificationTransparency::SafeDefinitions, true),
    ] {
        for (expected, accepts) in [(&carrier, opens_ordinary), (&marked, true)] {
            let mut txn = base.clone();
            let target = goal(&mut txn, "typed", expected.clone());
            let before = txn.clone();
            let mut limits = budget();
            limits.transparency = mode;
            let result = txn.unify(&Expr::mvar(target.clone()), &value, limits);
            if accepts {
                result.unwrap();
                assert_eq!(txn.mvars.get_assigned_expr(&target), Some(&value));
            } else {
                assert!(matches!(result, Err(UnificationError::Deferred(_))));
                unchanged(&txn, &before);
            }
        }
    }
}

#[test]
fn assignment_compares_the_declared_carrier_before_unfolding() {
    let mut base = transaction();
    let carrier = carrier_alias(&mut base, "Counter", nat());
    let counter = local(&mut base, "count", carrier.clone());
    let get = local(&mut base, "get", pi(nat(), carrier.clone()));
    for value in [counter, Expr::app(get, numeral(1))] {
        for mode in [
            UnificationTransparency::Abbreviations,
            UnificationTransparency::Instances,
            UnificationTransparency::Implicit,
            UnificationTransparency::Default,
        ] {
            let mut limits = budget();
            limits.transparency = mode;
            for expected in [nat(), carrier.clone()] {
                let mut txn = base.clone();
                let target = goal(&mut txn, "target", expected.clone());
                let before = txn.clone();
                let result = txn.unify(&Expr::mvar(target.clone()), &value, limits);
                if expected == carrier || mode == UnificationTransparency::Default {
                    result.unwrap();
                    assert_eq!(txn.mvars.get_assigned_expr(&target), Some(&value));
                } else {
                    assert!(matches!(result, Err(UnificationError::Deferred(_))));
                    unchanged(&txn, &before);
                }
            }
        }
    }
}

#[test]
fn equal_assignment_result_types_do_not_hide_opaque_argument_conversions() {
    let mut base = transaction();
    let hidden = carrier_alias(&mut base, "HiddenArgument", nat());
    base.env = fln_elab::reducibility::register(
        &base.env,
        &name("HiddenArgument"),
        fln_elab::reducibility::Reducibility::Irreducible,
    )
    .unwrap();
    let op = local(&mut base, "consume", pi(hidden.clone(), nat()));
    let visible = local(&mut base, "visible", nat());
    let opaque = local(&mut base, "opaque", hidden);
    let invalid = Expr::app(op.clone(), visible);
    for reverse in [false, true] {
        let mut txn = base.clone();
        let target = goal(&mut txn, "result", nat());
        let pair = (Expr::mvar(target), invalid.clone());
        let pair = if reverse { (pair.1, pair.0) } else { pair };
        let before = txn.clone();
        assert!(matches!(
            txn.unify(&pair.0, &pair.1, budget()),
            Err(UnificationError::Deferred(_))
        ));
        unchanged(&txn, &before);
    }
    // Only the attribute-based opacity restriction disappears in this mode.
    // A conversion inside the argument still goes through both kernel checks.
    let mut all = budget();
    all.transparency = UnificationTransparency::SafeDefinitions;
    let mut open = base.clone();
    let result = goal(&mut open, "result", nat());
    let report = open
        .unify(&Expr::mvar(result.clone()), &invalid, all)
        .unwrap();
    assert_eq!(report.kernel_checks, 2);
    assert_eq!(open.mvars.get_assigned_expr(&result), Some(&invalid));
    let mut wrong = base.clone();
    let result = goal(&mut wrong, "result", nat());
    let before = wrong.clone();
    let ill_typed = Expr::app(op.clone(), Expr::sort(Level::zero()));
    assert!(matches!(
        wrong.unify(&Expr::mvar(result), &ill_typed, all),
        Err(UnificationError::AssignmentCheck { outcome, .. })
            if matches!(*outcome, Outcome::Complete(Verdict::Rejected { .. }))
    ));
    unchanged(&wrong, &before);

    let mut txn = base;
    let target = goal(&mut txn, "result", nat());
    let valid = Expr::app(op, opaque);
    let equations = [(Expr::mvar(target.clone()), valid.clone())];
    let before = txn.clone();
    let polls = Cell::new(0);
    let report = txn
        .unify_many_with(&equations, budget(), &|| {
            polls.set(polls.get() + 1);
            false
        })
        .unwrap();
    assert_eq!(report.kernel_checks, 2);
    assert_eq!(txn.mvars.get_assigned_expr(&target), Some(&valid));
    for stop in 0..polls.get() {
        let mut cancelled = before.clone();
        let reached = Cell::new(0);
        assert!(matches!(
            cancelled.unify_many_with(&equations, budget(), &|| {
                let current = reached.get();
                reached.set(current + 1);
                current >= stop
            }),
            Err(UnificationError::Cancelled)
        ));
        unchanged(&cancelled, &before);
    }
}

#[test]
fn aliased_mvar_head_preserves_reducible_alias_at_instances_transparency() {
    for reverse in [false, true] {
        let mut txn = transaction();
        let alias = carrier_alias(&mut txn, "MyAlias", nat());
        txn.env = fln_elab::reducibility::register(
            &txn.env,
            &name("MyAlias"),
            fln_elab::reducibility::Reducibility::Reducible,
        )
        .unwrap();
        let out = goal(&mut txn, "out", Expr::sort(Level::one()));
        let inst_param = goal(&mut txn, "instParam", Expr::sort(Level::one()));
        let second = if reverse {
            (alias.clone(), Expr::mvar(inst_param.clone()))
        } else {
            (Expr::mvar(inst_param.clone()), alias.clone())
        };
        let mut limits = budget();
        limits.transparency = UnificationTransparency::Instances;
        txn.unify_many_with(
            &[
                (Expr::mvar(inst_param.clone()), Expr::mvar(out.clone())),
                second,
            ],
            limits,
            &|| false,
        )
        .unwrap();
        assert_eq!(
            txn.mvars.get_assigned_expr(&out),
            Some(&alias),
            "aliased MVar head must bind the reducible alias before unfolding it"
        );
    }
}

#[test]
fn assignment_value_type_checks_projection_through_semireducible_alias_at_instances_transparency() {
    let mut txn = transaction();
    let proj = boxed_field(&mut txn, Expr::sort(Level::one()));
    let u = LMVarId(name("u"));
    let target = goal(&mut txn, "carrier", Expr::sort(Level::mvar(u.clone())));
    let mut limits = budget();
    limits.transparency = UnificationTransparency::Instances;
    txn.unify(&Expr::mvar(target.clone()), &proj, limits)
        .unwrap();
    assert_eq!(txn.mvars.get_assigned_expr(&target), Some(&proj));
    assert_eq!(
        txn.universes.instantiate(&Level::mvar(u)).unwrap(),
        Level::one()
    );
}

#[test]
fn opening_the_projection_receiver_preserves_the_declared_field_type() {
    let mut txn = transaction();
    let carrier = carrier_alias(&mut txn, "FieldCarrier", nat());
    let proj = boxed_field(&mut txn, carrier.clone());
    let mut limits = budget();
    limits.transparency = UnificationTransparency::Instances;
    let wrong = goal(&mut txn, "wrong", nat());
    let before = txn.clone();
    assert!(matches!(
        txn.unify(&Expr::mvar(wrong), &proj, limits),
        Err(UnificationError::Deferred(_))
    ));
    unchanged(&txn, &before);
    let target = goal(&mut txn, "field", carrier);
    txn.unify(&Expr::mvar(target.clone()), &proj, limits)
        .unwrap();
    assert_eq!(txn.mvars.get_assigned_expr(&target), Some(&proj));
}

fn boxed_field(txn: &mut ElabTxn, field_type: Expr) -> Expr {
    use fln_elab::records::{RecordBudget, RecordSpec, record_declarations};
    use fln_env::constants::{
        ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
    };
    use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
    use fln_env::pmap::CollisionBudget;
    use fln_kernel::capability::{Published, admit};
    use fln_kernel::council::{Council, CouncilOutcome, convene};

    let mut field_locals = fln_elab::LocalContext::new();
    let type_fvar = FVarId(name("_boxed_type_field"));
    let type_decl = field_locals
        .add_param(type_fvar, name("type"), field_type, BinderInfo::Default)
        .clone();
    let spec = RecordSpec {
        name: name("BoxedType"),
        level_params: vec![],
        parameters: vec![],
        fields: vec![type_decl],
        result_level: Level::succ(Level::one()).unwrap(),
        is_class: false,
    };
    for decl in record_declarations(&spec, RecordBudget::default()).unwrap() {
        let Outcome::Complete(admitted) = admit(&txn.env, decl, budget().kernel) else {
            panic!("BoxedType declaration must admit");
        };
        let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
        else {
            panic!("BoxedType declaration must be kernel accepted");
        };
        txn.env = match checked.publish(
            DeclarationBudget::default(),
            CollisionBudget::default(),
            None,
        ) {
            Outcome::Complete(Published::Committed(DeclarationCommitted::Published(r))) => {
                r.environment
            }
            Outcome::Complete(Published::BlockCommitted(r)) => r.environment,
            other => panic!("unexpected publish outcome: {other:?}"),
        };
    }
    let boxed_alias = DefinitionVal {
        base: ConstantVal {
            name: name("BoxedAlias"),
            level_params: vec![],
            type_: Expr::sort(Level::succ(Level::one()).unwrap()),
        },
        value: Expr::const_(name("BoxedType"), vec![]),
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: vec![name("BoxedAlias")],
    };
    assert!(matches!(
        fln_kernel::check(
            &txn.env,
            &fln_kernel::Declaration::Defn(boxed_alias.clone()),
            budget().kernel
        ),
        Outcome::Complete(Verdict::Accepted { .. })
    ));
    txn.env = txn.env.add_decl(ConstantInfo::Defn(boxed_alias)).unwrap();
    let boxed = local(txn, "bp", Expr::const_(name("BoxedAlias"), vec![]));
    Expr::proj(name("BoxedType"), 0, boxed)
}
