//! Field-driven record inference through the real transactional unifier.
#![forbid(unsafe_code)]

use fln_core::expr::{BinderInfo, Expr, FVarId, Literal, MVarId, NatLit};
use fln_core::level::Level;
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::Outcome;
use fln_elab::constraint::unify::{UnificationBudget, UnificationError, UnificationTransparency};
use fln_elab::lctx::LocalDecl;
use fln_elab::mvar::MetavarKind;
use fln_elab::records::{RecordBudget, RecordSpec, record_declarations};
use fln_elab::txn::ElabTxn;
use fln_env::constants::{ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints};
use fln_env::environment::{DeclarationBudget, DeclarationCommitted, Environment};
use fln_env::pmap::CollisionBudget;
use fln_kernel::Declaration;
use fln_kernel::capability::{Published, admit};
use fln_kernel::council::{Council, CouncilOutcome, convene};
use fln_kernel::verdict::Budget;

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}
fn constant(text: &str) -> Expr {
    Expr::const_(name(text), vec![])
}
fn numeral(n: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(n)))
}
fn apply(head: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(head, Expr::app)
}
fn mk(record: &str, fields: impl IntoIterator<Item = Expr>) -> Expr {
    apply(constant(&format!("{record}.mk")), fields)
}
fn proj(record: &str, index: u64, receiver: &Expr) -> Expr {
    Expr::proj(name(record), index, receiver.clone())
}
fn binder(text: &str, type_: Expr) -> LocalDecl {
    LocalDecl {
        id: FVarId(name(text)),
        user_name: name(text),
        type_,
        value: None,
        binder_info: BinderInfo::Default,
        index: 0,
    }
}
fn spec(text: &str, parameters: Vec<LocalDecl>, fields: Vec<LocalDecl>) -> RecordSpec {
    RecordSpec {
        name: name(text),
        level_params: vec![],
        parameters,
        fields,
        result_level: Level::one(),
        is_class: false,
    }
}
fn budget() -> UnificationBudget {
    let mut budget = UnificationBudget::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    budget.transparency = UnificationTransparency::None;
    budget
}
fn publish_block(env: &Environment, declaration: Declaration) -> Environment {
    let Outcome::Complete(admitted) = admit(env, declaration, budget().kernel) else {
        panic!("block admission did not complete");
    };
    let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted) else {
        panic!("block admission was rejected");
    };
    let Outcome::Complete(Published::BlockCommitted(publication)) = checked.publish(
        DeclarationBudget::default(),
        CollisionBudget::default(),
        None,
    ) else {
        panic!("block publication did not complete");
    };
    publication.environment
}
fn add_record(txn: &mut ElabTxn, spec: RecordSpec) {
    let block = record_declarations(&spec, RecordBudget::default())
        .unwrap()
        .into_iter()
        .next()
        .unwrap();
    // Core Expr::Proj does not need the separately generated projection defs.
    txn.env = publish_block(&txn.env, block);
}
fn transaction() -> ElabTxn {
    let mut env = Environment::new();
    for declaration in [
        fln_elab::seed::nat_inductive_seed_declaration(),
        fln_elab::seed::bool_seed_declaration(),
        fln_elab::seed::eq_seed_declaration(),
    ] {
        env = publish_block(&env, declaration);
    }
    let mut txn = ElabTxn::new(env, KVMap::new(), 23);
    add_record(
        &mut txn,
        spec(
            "PairN",
            vec![],
            vec![
                binder("left", constant("Nat")),
                binder("right", constant("Nat")),
            ],
        ),
    );
    let a = binder("A", Expr::sort(Level::one()));
    add_record(
        &mut txn,
        spec(
            "Box",
            vec![a.clone()],
            vec![binder("value", Expr::fvar(a.id.clone()))],
        ),
    );
    add_record(&mut txn, spec("EmptyBox", vec![a], vec![]));
    let mut unit = spec("UniverseUnit", vec![], vec![]);
    unit.level_params = vec![name("u")];
    unit.result_level = Level::param(name("u")).succ().unwrap();
    add_record(&mut txn, unit);
    txn
}

fn transaction_with_large_instance_journal() -> ElabTxn {
    let mut txn = transaction();
    // Valid long names and ordinary priority updates build a journal larger than
    // one equation's step budget without introducing hundreds of declarations.
    // Its effective instance set has no bearing on the unrelated Box equation.
    let class_text = format!("Unrelated{}", "x".repeat(1024));
    let class = name(&class_text);
    // A nullary constructor has a supported registration index, so priority
    // updates exercise the journal without failing checkImpossibleInstance.
    add_record(&mut txn, spec(&class_text, vec![], vec![]));
    txn.env = fln_elab::instances::register_class(&txn.env, &class).unwrap();
    let constructor = Name::str(class.clone(), "mk");
    for priority in 0..64 {
        txn.env = fln_elab::instances::set_instance(&txn.env, &constructor, priority).unwrap();
    }
    let registry = fln_elab::instances::InstanceRegistry::read(&txn.env).unwrap();
    assert!(registry.is_class(&class));
    assert!(!registry.is_class(&name("Box")));
    assert_eq!(registry.candidates(&class).len(), 1);
    let journal = txn
        .env
        .extension(&name("FrankenLean.sourceInstances.v1"))
        .unwrap();
    let bytes: usize = journal.entries().map(|entry| entry.payload.len()).sum();
    assert!(u64::try_from(bytes).unwrap() > budget().max_steps);
    txn
}

fn local(txn: &mut ElabTxn, text: &str, type_: Expr) -> Expr {
    let id = FVarId(name(text));
    txn.lctx
        .add_param(id.clone(), id.0.clone(), type_, BinderInfo::Default);
    Expr::fvar(id)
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
fn unchanged(actual: &ElabTxn, before: &ElabTxn) {
    assert_eq!(actual.mvars, before.mvars);
    assert_eq!(actual.universes, before.universes);
    assert_eq!(actual.constraints, before.constraints);
    assert_eq!(actual.env, before.env);
    assert_eq!(actual.lctx, before.lctx);
    assert_eq!(actual.options, before.options);
    assert_eq!(actual.seed, before.seed);
}

fn projection_transaction(status: fln_elab::reducibility::Reducibility) -> ElabTxn {
    let mut txn = transaction();
    let projection = record_declarations(
        &spec(
            "PairN",
            vec![],
            vec![
                binder("left", constant("Nat")),
                binder("right", constant("Nat")),
            ],
        ),
        RecordBudget::default(),
    )
    .unwrap()
    .into_iter()
    .find(|declaration| {
        matches!(declaration, Declaration::Defn(value) if value.base.name == name("PairN.left"))
    })
    .expect("the record builder generates its named left projection");
    let identity = Declaration::Defn(DefinitionVal {
        base: ConstantVal {
            name: name("identity"),
            level_params: vec![],
            type_: Expr::forall_e(
                name("n"),
                constant("Nat"),
                constant("Nat"),
                BinderInfo::Default,
            ),
        },
        value: Expr::lam(
            name("n"),
            constant("Nat"),
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        ),
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: vec![name("identity")],
    });
    for declaration in [projection, identity] {
        let admitted = admit(&txn.env, declaration, budget().kernel)
            .into_complete()
            .expect("fixture admission must answer");
        let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
        else {
            panic!("fixture definition must pass ordinary kernel admission");
        };
        let Outcome::Complete(Published::Committed(DeclarationCommitted::Published(result))) =
            checked.publish(
                DeclarationBudget::default(),
                CollisionBudget::default(),
                None,
            )
        else {
            panic!("checked fixture definition must publish");
        };
        txn.env = result.environment;
    }
    txn.env = fln_elab::reducibility::register(&txn.env, &name("identity"), status).unwrap();
    txn
}

fn receiver_identity(
    txn: &mut ElabTxn,
    text: &str,
    record: &str,
    status: fln_elab::reducibility::Reducibility,
) -> Expr {
    let declaration = Declaration::Defn(DefinitionVal {
        base: ConstantVal {
            name: name(text),
            level_params: vec![],
            type_: Expr::forall_e(
                name("record"),
                constant(record),
                constant(record),
                BinderInfo::Default,
            ),
        },
        value: Expr::lam(
            name("record"),
            constant(record),
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        ),
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: vec![name(text)],
    });
    let admitted = admit(&txn.env, declaration, budget().kernel)
        .into_complete()
        .expect("receiver identity admission must answer");
    let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted) else {
        panic!("receiver identity must pass kernel admission");
    };
    let Outcome::Complete(Published::Committed(DeclarationCommitted::Published(result))) = checked
        .publish(
            DeclarationBudget::default(),
            CollisionBudget::default(),
            None,
        )
    else {
        panic!("receiver identity must publish");
    };
    txn.env = fln_elab::reducibility::register(&result.environment, &name(text), status).unwrap();
    constant(text)
}

fn default_budget() -> UnificationBudget {
    let mut limits = budget();
    limits.transparency = UnificationTransparency::Default;
    limits
}

#[test]
fn primitive_projection_inference_retains_the_whole_folded_receiver() {
    use fln_elab::reducibility::Reducibility;

    for (status, retained) in [
        (Reducibility::Semireducible, true),
        (Reducibility::ImplicitReducible, true),
        (Reducibility::Irreducible, true),
        (Reducibility::Reducible, false),
        (Reducibility::InstanceReducible, false),
    ] {
        for index in [0, 1] {
            for reversed in [false, true] {
                let mut txn = transaction();
                let identity = receiver_identity(&mut txn, "holdPair", "PairN", status);
                let receiver = goal(&mut txn, "receiver", constant("PairN"));
                let known = Expr::app(identity, mk("PairN", [numeral(7), numeral(9)]));
                let left = proj("PairN", index, &Expr::mvar(receiver.clone()));
                let right = proj("PairN", index, &known);
                let (left, right) = if reversed {
                    (right, left)
                } else {
                    (left, right)
                };
                let before = txn.clone();
                let result = txn.unify(&left, &right, default_budget());
                if retained {
                    let report = result.unwrap_or_else(|error| {
                        panic!("{status:?}, index={index}, reversed={reversed}: {error:?}")
                    });
                    assert_eq!(txn.mvars.get_assigned_expr(&receiver), Some(&known));
                    assert_eq!(report.expression_assignments, vec![receiver]);
                    assert!(report.kernel_checks > 0);
                    assert!(report.residual_metavariables.is_empty());
                } else {
                    // The pin reduces constructors and instance-reducible receivers
                    // before its projection rule; one value cannot invent a record.
                    assert!(matches!(result, Err(UnificationError::Deferred(_))));
                    unchanged(&txn, &before);
                }
            }
        }
    }
}

#[test]
fn projection_receiver_inference_keeps_dependent_proof_fields() {
    let mut txn = transaction();
    let field = binder("x", constant("Nat"));
    let equality = |x: Expr| {
        apply(
            Expr::const_(name("Eq"), vec![Level::one()]),
            [constant("Nat"), x.clone(), x],
        )
    };
    add_record(
        &mut txn,
        spec(
            "Proven",
            vec![],
            vec![
                field.clone(),
                binder("proof", equality(Expr::fvar(field.id))),
            ],
        ),
    );
    let identity = receiver_identity(
        &mut txn,
        "holdProven",
        "Proven",
        fln_elab::reducibility::Reducibility::Semireducible,
    );
    let x = local(&mut txn, "n", constant("Nat"));
    let proof = local(&mut txn, "h", equality(x.clone()));
    let receiver = goal(&mut txn, "receiver", constant("Proven"));
    let known = Expr::app(identity, mk("Proven", [x, proof]));
    let report = txn
        .unify(
            &proj("Proven", 0, &Expr::mvar(receiver.clone())),
            &proj("Proven", 0, &known),
            default_budget(),
        )
        .unwrap();
    assert_eq!(txn.mvars.get_assigned_expr(&receiver), Some(&known));
    assert_eq!(report.expression_assignments, vec![receiver]);
    assert!(report.kernel_checks > 0);
    assert!(report.residual_metavariables.is_empty());
}

#[test]
fn lazy_projection_delta_compares_only_the_selected_constructor_fields() {
    let mut txn = transaction();
    let left_identity = receiver_identity(
        &mut txn,
        "holdLeft",
        "PairN",
        fln_elab::reducibility::Reducibility::Semireducible,
    );
    let right_identity = receiver_identity(
        &mut txn,
        "holdRight",
        "PairN",
        fln_elab::reducibility::Reducibility::Semireducible,
    );
    let unused = goal(&mut txn, "unused", constant("Nat"));
    let left = Expr::app(
        left_identity,
        mk("PairN", [numeral(7), Expr::mvar(unused.clone())]),
    );
    let right = Expr::app(right_identity, mk("PairN", [numeral(7), numeral(9)]));
    let report = txn
        .unify(
            &proj("PairN", 0, &left),
            &proj("PairN", 0, &right),
            default_budget(),
        )
        .unwrap();
    assert!(!txn.mvars.is_assigned(&unused));
    assert!(report.expression_assignments.is_empty());
    assert!(
        txn.unify(
            &proj("PairN", 0, &left),
            &proj("PairN", 1, &right),
            default_budget(),
        )
        .is_err()
    );
    assert!(!txn.mvars.is_assigned(&unused));
}

#[test]
fn projection_delta_fallback_respects_opacity_and_preserves_eager_whnf() {
    use fln_elab::reducibility::Reducibility;

    for status in [Reducibility::Semireducible, Reducibility::Irreducible] {
        let mut txn = transaction();
        let identity = receiver_identity(&mut txn, "holdPair", "PairN", status);
        let receiver = Expr::app(identity, mk("PairN", [numeral(7), numeral(9)]));
        let projection = proj("PairN", 0, &receiver);
        let before = txn.clone();
        let result = txn.unify(&projection, &numeral(7), default_budget());
        if status == Reducibility::Semireducible {
            result.unwrap();
            let locals = txn.lctx.clone();
            assert_eq!(
                txn.whnf_with(&projection, &locals, default_budget())
                    .unwrap(),
                numeral(7)
            );
        } else {
            assert!(matches!(result, Err(UnificationError::Deferred(_))));
        }
        unchanged(&txn, &before);
    }
}

#[test]
fn projection_delta_fallback_reduces_an_applied_function_field() {
    let mut txn = transaction();
    let nat_function = Expr::forall_e(
        name("n"),
        constant("Nat"),
        constant("Nat"),
        BinderInfo::Default,
    );
    add_record(
        &mut txn,
        spec(
            "Callable",
            vec![],
            vec![binder("run", nat_function), binder("tag", constant("Nat"))],
        ),
    );
    let identity = receiver_identity(
        &mut txn,
        "holdCallable",
        "Callable",
        fln_elab::reducibility::Reducibility::Semireducible,
    );
    let function = Expr::lam(
        name("n"),
        constant("Nat"),
        Expr::app(constant("Nat.succ"), Expr::bvar(0).unwrap()),
        BinderInfo::Default,
    );
    let receiver = Expr::app(identity, mk("Callable", [function, numeral(9)]));
    txn.unify(
        &Expr::app(proj("Callable", 0, &receiver), numeral(4)),
        &numeral(5),
        default_budget(),
    )
    .unwrap();
}

#[test]
fn projection_delta_fallback_reduces_a_recursor_major() {
    let mut txn = transaction();
    let identity = receiver_identity(
        &mut txn,
        "holdPair",
        "PairN",
        fln_elab::reducibility::Reducibility::Semireducible,
    );
    let receiver = Expr::app(identity, mk("PairN", [numeral(7), numeral(9)]));
    let motive = Expr::lam(
        name("n"),
        constant("Nat"),
        constant("Nat"),
        BinderInfo::Default,
    );
    let step = Expr::lam(
        name("n"),
        constant("Nat"),
        Expr::lam(
            name("ih"),
            constant("Nat"),
            Expr::app(constant("Nat.succ"), Expr::bvar(0).unwrap()),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let recursor = apply(
        Expr::const_(name("Nat.rec"), vec![Level::one()]),
        [motive, numeral(0), step, proj("PairN", 0, &receiver)],
    );
    txn.unify(&recursor, &numeral(7), default_budget()).unwrap();
}

#[test]
fn a_later_mismatch_rolls_back_the_folded_projection_receiver() {
    let mut txn = transaction();
    let identity = receiver_identity(
        &mut txn,
        "holdPair",
        "PairN",
        fln_elab::reducibility::Reducibility::Semireducible,
    );
    let receiver = goal(&mut txn, "receiver", constant("PairN"));
    let unknown = Expr::mvar(receiver);
    let known = Expr::app(identity, mk("PairN", [numeral(7), numeral(9)]));
    let before = txn.clone();
    assert!(
        txn.unify_many_with(
            &[
                (proj("PairN", 0, &unknown), proj("PairN", 0, &known)),
                (proj("PairN", 1, &unknown), numeral(8)),
            ],
            default_budget(),
            &|| false,
        )
        .is_err()
    );
    unchanged(&txn, &before);
}

#[test]
fn projection_receiver_trials_preserve_scope_type_and_metavariable_permissions() {
    for case in 0..4 {
        let mut txn = transaction();
        let identity = receiver_identity(
            &mut txn,
            "holdPair",
            "PairN",
            fln_elab::reducibility::Reducibility::Semireducible,
        );
        let receiver = MVarId(name("receiver"));
        txn.mvars.declare(
            receiver.clone(),
            receiver.0.clone(),
            constant(if case == 0 { "Bool" } else { "PairN" }),
            txn.lctx.clone(),
            if case == 2 {
                MetavarKind::SyntheticOpaque
            } else {
                MetavarKind::Natural
            },
            u32::from(case == 3),
            None,
        );
        let field = if case == 1 {
            local(&mut txn, "late", constant("Nat"))
        } else {
            numeral(7)
        };
        let known = Expr::app(identity, mk("PairN", [field, numeral(9)]));
        let before = txn.clone();
        assert!(
            txn.unify(
                &proj("PairN", 0, &Expr::mvar(receiver)),
                &proj("PairN", 0, &known),
                default_budget(),
            )
            .is_err(),
            "case {case} must not publish a receiver assignment",
        );
        unchanged(&txn, &before);
    }
}

#[test]
fn projection_receiver_trials_roll_back_on_resource_stops_and_cancellation() {
    use std::cell::Cell;

    let mut initial = transaction();
    let identity = receiver_identity(
        &mut initial,
        "holdPair",
        "PairN",
        fln_elab::reducibility::Reducibility::Semireducible,
    );
    let receiver = goal(&mut initial, "receiver", constant("PairN"));
    let known = Expr::app(identity, mk("PairN", [numeral(7), numeral(9)]));
    let equations = [(
        proj("PairN", 0, &Expr::mvar(receiver)),
        proj("PairN", 0, &known),
    )];
    let polls = Cell::new(0_u64);
    let mut control = initial.clone();
    let report = control
        .unify_many_with(&equations, default_budget(), &|| {
            polls.set(polls.get() + 1);
            false
        })
        .unwrap();
    let mut steps = default_budget();
    steps.max_steps = report.unifier_steps - 1;
    let mut nodes = default_budget();
    nodes.max_visited_nodes = report.visited_nodes - 1;
    let mut assignments = default_budget();
    assignments.max_assignments = 0;
    for limits in [steps, nodes, assignments] {
        let mut txn = initial.clone();
        assert!(matches!(
            txn.unify_many_with(&equations, limits, &|| false),
            Err(UnificationError::StepLimit { .. }
                | UnificationError::NodeLimit { .. }
                | UnificationError::AssignmentLimit { .. })
        ));
        unchanged(&txn, &initial);
    }
    let stop = polls.get();
    let calls = Cell::new(0_u64);
    let mut txn = initial.clone();
    assert!(matches!(
        txn.unify_many_with(&equations, default_budget(), &|| {
            calls.set(calls.get() + 1);
            calls.get() >= stop
        }),
        Err(UnificationError::Cancelled)
    ));
    unchanged(&txn, &initial);
}

#[test]
fn projection_inference_opens_wrappers_at_their_own_transparency() {
    use fln_elab::reducibility::Reducibility;

    for (transparency, status, accepted) in [
        (
            UnificationTransparency::Abbreviations,
            Reducibility::Reducible,
            true,
        ),
        (
            UnificationTransparency::Instances,
            Reducibility::InstanceReducible,
            true,
        ),
        (
            UnificationTransparency::Implicit,
            Reducibility::ImplicitReducible,
            true,
        ),
        (
            UnificationTransparency::Default,
            Reducibility::ImplicitReducible,
            true,
        ),
        (
            UnificationTransparency::Abbreviations,
            Reducibility::InstanceReducible,
            false,
        ),
        (
            UnificationTransparency::Instances,
            Reducibility::ImplicitReducible,
            false,
        ),
        (
            UnificationTransparency::Implicit,
            Reducibility::Semireducible,
            false,
        ),
        (
            UnificationTransparency::Default,
            Reducibility::Irreducible,
            false,
        ),
    ] {
        for reversed in [false, true] {
            let mut txn = projection_transaction(status);
            let receiver = goal(&mut txn, "receiver", constant("PairN"));
            let known = mk("PairN", [numeral(7), numeral(9)]);
            let left = Expr::app(constant("PairN.left"), Expr::mvar(receiver.clone()));
            let projected = Expr::app(constant("PairN.left"), known.clone());
            let right = Expr::app(
                constant("identity"),
                Expr::app(constant("identity"), projected),
            );
            let (left, right) = if reversed {
                (right, left)
            } else {
                (left, right)
            };
            let before = txn.clone();
            let mut limits = budget();
            limits.transparency = transparency;
            let result = txn.unify(&left, &right, limits);
            if accepted {
                let report = result.unwrap_or_else(|error| {
                    panic!("{transparency:?}, {status:?}, reversed={reversed}: {error:?}")
                });
                assert_eq!(txn.mvars.get_assigned_expr(&receiver), Some(&known));
                assert_eq!(report.expression_assignments, vec![receiver]);
                assert!(report.kernel_checks > 0);
                assert!(report.residual_metavariables.is_empty());
            } else {
                assert!(
                    matches!(result, Err(UnificationError::Deferred(_))),
                    "{transparency:?}, {status:?}, reversed={reversed}: {result:?}"
                );
                unchanged(&txn, &before);
            }
        }
    }
}

#[test]
fn a_projected_value_alone_cannot_invent_the_other_record_fields() {
    let mut txn = projection_transaction(fln_elab::reducibility::Reducibility::ImplicitReducible);
    let receiver = goal(&mut txn, "receiver", constant("PairN"));
    let before = txn.clone();
    let mut limits = budget();
    limits.transparency = UnificationTransparency::Implicit;
    assert!(matches!(
        txn.unify(
            &Expr::app(constant("PairN.left"), Expr::mvar(receiver)),
            &Expr::app(constant("identity"), numeral(7)),
            limits,
        ),
        Err(UnificationError::Deferred(_))
    ));
    unchanged(&txn, &before);
}

#[test]
fn a_singleton_projection_recovers_the_record_in_both_orientations() {
    for reversed in [false, true] {
        let mut txn = transaction();
        let r = goal(
            &mut txn,
            "record",
            Expr::app(constant("Box"), constant("Nat")),
        );
        let record = Expr::mvar(r.clone());
        let projection = proj("Box", 0, &record);
        let value = numeral(7);
        let (a, b) = if reversed {
            (&value, &projection)
        } else {
            (&projection, &value)
        };
        let report = txn.unify(a, b, budget()).unwrap();
        assert_eq!(
            txn.mvars.instantiate(&record),
            mk("Box", [constant("Nat"), numeral(7)])
        );
        assert_eq!(report.expression_assignments, vec![r]);
        assert_eq!(report.kernel_checks, 2);
        assert!(report.residual_metavariables.is_empty());
    }
}

#[test]
fn unrelated_instance_journals_do_not_exhaust_singleton_inversion() {
    let mut txn = transaction_with_large_instance_journal();
    let r = goal(
        &mut txn,
        "record",
        Expr::app(constant("Box"), constant("Nat")),
    );
    let record = Expr::mvar(r.clone());
    let before = txn.clone();
    let report = txn
        .unify(&proj("Box", 0, &record), &numeral(7), budget())
        .unwrap();
    assert_eq!(
        txn.mvars.instantiate(&record),
        mk("Box", [constant("Nat"), numeral(7)])
    );
    assert_eq!(report.expression_assignments, vec![r]);
    assert_eq!(report.kernel_checks, 2);
    assert!(report.residual_metavariables.is_empty());
    assert!(report.unifier_steps < 10_000);
    assert_eq!(txn.env, before.env);
    assert_eq!(txn.constraints, before.constraints);
    assert_eq!(txn.lctx, before.lctx);
}

#[test]
fn large_class_or_malformed_registries_cannot_authorize_singleton_inversion() {
    let base = transaction_with_large_instance_journal();
    for malformed in [false, true] {
        let mut txn = base.clone();
        txn.env = if malformed {
            txn.env
                .push_extension_entry(&name("FrankenLean.sourceInstances.v1"), vec![0xff])
                .unwrap()
        } else {
            fln_elab::instances::register_class(&txn.env, &name("Box")).unwrap()
        };
        let r = goal(
            &mut txn,
            "dictionary",
            Expr::app(constant("Box"), constant("Nat")),
        );
        let before = txn.clone();
        assert!(matches!(
            txn.unify(&proj("Box", 0, &Expr::mvar(r)), &numeral(7), budget()),
            Err(UnificationError::Deferred(_))
        ));
        unchanged(&txn, &before);
    }
}

#[test]
fn singleton_inversion_keeps_residual_values_as_obligations() {
    let mut txn = transaction();
    let x = goal(&mut txn, "field", constant("Nat"));
    let r = goal(
        &mut txn,
        "record",
        Expr::app(constant("Box"), constant("Nat")),
    );
    let record = Expr::mvar(r);
    let value = Expr::app(constant("Nat.succ"), Expr::mvar(x.clone()));
    let report = txn
        .unify(&proj("Box", 0, &record), &value, budget())
        .unwrap();
    assert_eq!(report.residual_metavariables, vec![x.clone()]);
    assert!(!txn.mvars.is_assigned(&x));
    assert_eq!(
        txn.mvars.instantiate(&record),
        mk("Box", [constant("Nat"), value])
    );
}

#[test]
fn multiple_fields_are_not_guessed_from_one_projection() {
    let mut txn = transaction();
    let r = goal(&mut txn, "record", constant("PairN"));
    let before = txn.clone();
    assert!(matches!(
        txn.unify(&proj("PairN", 0, &Expr::mvar(r)), &numeral(7), budget()),
        Err(UnificationError::Deferred(_))
    ));
    unchanged(&txn, &before);
}

#[test]
fn a_late_mismatch_discards_the_reconstructed_record() {
    let mut txn = transaction();
    let r = goal(
        &mut txn,
        "record",
        Expr::app(constant("Box"), constant("Nat")),
    );
    let record = Expr::mvar(r);
    let before = txn.clone();
    assert!(
        txn.unify_many_with(
            &[
                (proj("Box", 0, &record), numeral(7)),
                (proj("Box", 0, &record), numeral(9)),
            ],
            budget(),
            &|| false
        )
        .is_err()
    );
    unchanged(&txn, &before);
    assert!(txn.budget.heartbeats_consumed > before.budget.heartbeats_consumed);
}

#[test]
fn applied_record_holes_are_solved_as_checked_lambda_patterns() {
    let mut txn = transaction();
    let f = goal(
        &mut txn,
        "wrap",
        Expr::forall_e(
            name("n"),
            constant("Nat"),
            Expr::app(constant("Box"), constant("Nat")),
            BinderInfo::Default,
        ),
    );
    let n = local(&mut txn, "n", constant("Nat"));
    let receiver = Expr::app(Expr::mvar(f.clone()), n.clone());
    let report = txn.unify(&proj("Box", 0, &receiver), &n, budget()).unwrap();
    let expected = Expr::lam(
        name("n"),
        constant("Nat"),
        mk("Box", [constant("Nat"), Expr::bvar(0).unwrap()]),
        BinderInfo::Default,
    );
    assert_eq!(txn.mvars.get_assigned_expr(&f), Some(&expected));
    assert_eq!(report.kernel_checks, 2);
    assert!(report.residual_metavariables.is_empty());
}

#[test]
fn dependent_receiver_parameters_are_substituted_before_inversion() {
    let mut txn = transaction();
    let f = goal(
        &mut txn,
        "pack",
        Expr::forall_e(
            name("A"),
            Expr::sort(Level::one()),
            Expr::forall_e(
                name("a"),
                Expr::bvar(0).unwrap(),
                Expr::app(constant("Box"), Expr::bvar(1).unwrap()),
                BinderInfo::Default,
            ),
            BinderInfo::Implicit,
        ),
    );
    let a_type = local(&mut txn, "A", Expr::sort(Level::one()));
    let a = local(&mut txn, "a", a_type.clone());
    let receiver = apply(Expr::mvar(f.clone()), [a_type, a.clone()]);
    let report = txn.unify(&proj("Box", 0, &receiver), &a, budget()).unwrap();
    assert_eq!(report.expression_assignments, vec![f.clone()]);
    assert_eq!(report.kernel_checks, 2);
    let assigned = txn.mvars.get_assigned_expr(&f).unwrap();
    assert!(!assigned.has_fvar());
    assert!(!assigned.has_expr_mvar());
    txn.unify(&proj("Box", 0, &receiver), &a, budget()).unwrap();
}

#[test]
fn registered_classes_are_left_to_instance_synthesis() {
    let mut txn = transaction();
    txn.env = fln_elab::instances::register_class(&txn.env, &name("Box")).unwrap();
    let r = goal(
        &mut txn,
        "dictionary",
        Expr::app(constant("Box"), constant("Nat")),
    );
    let before = txn.clone();
    assert!(matches!(
        txn.unify(&proj("Box", 0, &Expr::mvar(r)), &numeral(7), budget()),
        Err(UnificationError::Deferred(_))
    ));
    unchanged(&txn, &before);
}

#[test]
fn a_bad_field_value_is_vetoed_by_k1_without_assignment_publication() {
    let mut txn = transaction();
    let r = goal(
        &mut txn,
        "record",
        Expr::app(constant("Box"), constant("Nat")),
    );
    let before = txn.clone();
    assert!(matches!(
        txn.unify(
            &proj("Box", 0, &Expr::mvar(r)),
            &constant("Bool.true"),
            budget()
        ),
        Err(UnificationError::AssignmentCheck { .. })
    ));
    unchanged(&txn, &before);
}

#[test]
fn inversion_does_not_capture_a_local_outside_the_holes_scope() {
    let mut txn = transaction();
    let r = goal(
        &mut txn,
        "record",
        Expr::app(constant("Box"), constant("Nat")),
    );
    let late = local(&mut txn, "late", constant("Nat"));
    let before = txn.clone();
    assert!(matches!(
        txn.unify(&proj("Box", 0, &Expr::mvar(r)), &late, budget()),
        Err(UnificationError::Deferred(_))
    ));
    unchanged(&txn, &before);
}

#[test]
fn opaque_and_deeper_holes_are_not_assigned_by_projection_inversion() {
    for (kind, depth) in [(MetavarKind::SyntheticOpaque, 0), (MetavarKind::Natural, 1)] {
        let mut txn = transaction();
        let r = MVarId(name("record"));
        txn.mvars.declare(
            r.clone(),
            r.0.clone(),
            Expr::app(constant("Box"), constant("Nat")),
            txn.lctx.clone(),
            kind,
            depth,
            None,
        );
        let before = txn.clone();
        assert!(matches!(
            txn.unify(&proj("Box", 0, &Expr::mvar(r)), &numeral(7), budget()),
            Err(UnificationError::Deferred(_))
        ));
        unchanged(&txn, &before);
    }
}

#[test]
fn malformed_projection_metadata_cannot_choose_a_constructor() {
    for (family, index) in [("PairN", 0), ("Box", 1), ("Unknown", 0)] {
        let mut txn = transaction();
        let r = goal(
            &mut txn,
            "record",
            Expr::app(constant("Box"), constant("Nat")),
        );
        let before = txn.clone();
        assert!(matches!(
            txn.unify(&proj(family, index, &Expr::mvar(r)), &numeral(7), budget()),
            Err(UnificationError::Deferred(_))
        ));
        unchanged(&txn, &before);
    }
}

#[test]
fn exhaustion_and_final_cancellation_leave_no_partial_reconstruction() {
    use std::cell::Cell;
    let mut initial = transaction();
    let r = goal(
        &mut initial,
        "record",
        Expr::app(constant("Box"), constant("Nat")),
    );
    let equations = [(proj("Box", 0, &Expr::mvar(r)), numeral(7))];
    let polls = Cell::new(0_u64);
    let mut control = initial.clone();
    let report = control
        .unify_many_with(&equations, budget(), &|| {
            polls.set(polls.get() + 1);
            false
        })
        .unwrap();
    assert_eq!(report.kernel_checks, 2);
    let mut step_limit = budget();
    step_limit.max_steps = report.unifier_steps - 1;
    let mut node_limit = budget();
    node_limit.max_visited_nodes = report.visited_nodes - 1;
    let mut assignment_limit = budget();
    assignment_limit.max_assignments = 0;
    for limits in [step_limit, node_limit, assignment_limit] {
        let mut txn = initial.clone();
        assert!(matches!(
            txn.unify_many_with(&equations, limits, &|| false),
            Err(UnificationError::StepLimit { .. }
                | UnificationError::NodeLimit { .. }
                | UnificationError::AssignmentLimit { .. })
        ));
        unchanged(&txn, &initial);
        assert!(txn.budget.heartbeats_consumed > initial.budget.heartbeats_consumed);
    }
    let stop = polls.get();
    let calls = Cell::new(0_u64);
    let mut txn = initial.clone();
    assert!(matches!(
        txn.unify_many_with(&equations, budget(), &|| {
            calls.set(calls.get() + 1);
            calls.get() >= stop
        }),
        Err(UnificationError::Cancelled)
    ));
    unchanged(&txn, &initial);
    assert_eq!(
        txn.budget.heartbeats_consumed,
        control.budget.heartbeats_consumed
    );
}
