#![forbid(unsafe_code)]

use std::process::Command;

use fln_checker::defeq::{DefEqBudget, DefEqOutcome, DefEqStop, def_eq, def_eq_with};
use fln_checker::environment::{
    ConstantDeclaration, ConstantEntry, ConstantEnvironment, ConstantKind, ConstantSafety,
    ConstructorDeclaration, DefinitionBody, DefinitionSafety, EnvironmentBudget,
    EnvironmentOutcome, InductiveDeclaration, QuotientKind, RecursorDeclaration, RecursorRule,
    ReducibilityHint,
};
use fln_checker::instantiate::InstantiationRefusal;
use fln_checker::term::{TermBudget, TermLimit, TermStop};
use fln_checker::whnf::{
    FreeBinding, ProjectionRule, WhnfBudget, WhnfContext, WhnfLimit, WhnfOutcome, WhnfPhase,
    WhnfRefusal, WhnfResult, WhnfStop, whnf, whnf_with,
};
use fln_checker::wire::{
    DecodeBudget, DecodeOutcome, ExprId, ExprNode, LevelNode, NamePart, WireExpr, WireName,
    decode_expr, decode_name,
};
use fln_core::expr::{BinderInfo, Expr, FVarId};
use fln_core::level::Level;
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_hash::canon::{CanonWriter, Canonical, SCHEMA_EXPR};

fn primary_name(component: impl Into<String>) -> Name {
    Name::str(Name::anonymous(), component)
}

fn constant(component: impl Into<String>) -> Expr {
    Expr::const_(primary_name(component), Vec::new())
}

fn decoded(expression: &Expr) -> WireExpr {
    match decode_expr(&expression.to_canonical_bytes(), DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(value)) => value,
        other => panic!("primary-produced expression did not decode: {other:?}"),
    }
}

fn checker_name(component: impl Into<String>) -> WireName {
    let name = primary_name(component);
    match decode_name(&name.to_canonical_bytes(), DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(value)) => value,
        other => panic!("primary-produced name did not decode: {other:?}"),
    }
}

fn complete(outcome: WhnfOutcome) -> WhnfResult {
    match outcome {
        WhnfOutcome::Complete(result) => result,
        WhnfOutcome::Refused(refusal) => panic!("unexpected refusal: {refusal:?}"),
        WhnfOutcome::Inconclusive(stop) => panic!("unexpected non-answer: {stop:?}"),
        WhnfOutcome::InternalFault(fault) => panic!("unexpected internal fault: {fault:?}"),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Frozen {
    Bound(u32),
    Free(String),
    Meta(String),
    Sort,
    Constant(String),
    Apply(Box<Frozen>, Box<Frozen>),
    Lambda(Box<Frozen>, Box<Frozen>),
    Forall(Box<Frozen>, Box<Frozen>),
    Let {
        type_: Box<Frozen>,
        value: Box<Frozen>,
        body: Box<Frozen>,
        non_dependent: bool,
    },
    Nat(Vec<u64>),
    String(String),
    Metadata(Box<Frozen>),
    Projection {
        structure: String,
        index: u64,
        expression: Box<Frozen>,
    },
}

fn model_name(name: &WireName) -> String {
    match name.parts().last() {
        Some(NamePart::Text(value)) => value.clone(),
        Some(NamePart::Numeric { value, overflowed }) => {
            format!("{value}:overflow={overflowed}")
        }
        None => String::new(),
    }
}

fn frozen(term: &WireExpr, root: ExprId) -> Frozen {
    match term.node(root).expect("well-formed checker expression") {
        ExprNode::Bound { index } => Frozen::Bound(*index),
        ExprNode::Free { name } => Frozen::Free(model_name(name)),
        ExprNode::Meta { name } => Frozen::Meta(model_name(name)),
        ExprNode::Sort { .. } => Frozen::Sort,
        ExprNode::Constant { name, .. } => Frozen::Constant(model_name(name)),
        ExprNode::Apply { function, argument } => Frozen::Apply(
            Box::new(frozen(term, *function)),
            Box::new(frozen(term, *argument)),
        ),
        ExprNode::Lambda {
            binder_type, body, ..
        } => Frozen::Lambda(
            Box::new(frozen(term, *binder_type)),
            Box::new(frozen(term, *body)),
        ),
        ExprNode::Forall {
            binder_type, body, ..
        } => Frozen::Forall(
            Box::new(frozen(term, *binder_type)),
            Box::new(frozen(term, *body)),
        ),
        ExprNode::Let {
            type_,
            value,
            body,
            non_dependent,
            ..
        } => Frozen::Let {
            type_: Box::new(frozen(term, *type_)),
            value: Box::new(frozen(term, *value)),
            body: Box::new(frozen(term, *body)),
            non_dependent: *non_dependent,
        },
        ExprNode::NatLiteral { limbs_le } => Frozen::Nat(limbs_le.to_vec()),
        ExprNode::StringLiteral(value) => Frozen::String(value.clone()),
        ExprNode::Metadata { expression, .. } => {
            Frozen::Metadata(Box::new(frozen(term, *expression)))
        }
        ExprNode::Projection {
            structure_name,
            index,
            expression,
        } => Frozen::Projection {
            structure: model_name(structure_name),
            index: *index,
            expression: Box::new(frozen(term, *expression)),
        },
    }
}

fn output_model(result: &WhnfResult) -> Frozen {
    frozen(&result.term, result.term.root())
}

fn apply(function: Frozen, argument: Frozen) -> Frozen {
    Frozen::Apply(Box::new(function), Box::new(argument))
}

fn identity() -> Expr {
    Expr::lam(
        Name::anonymous(),
        Expr::sort(Level::zero()),
        Expr::bvar(0).expect("identity bound variable packs"),
        BinderInfo::Default,
    )
}

fn binary_function() -> Expr {
    let body = Expr::app(
        Expr::bvar(1).expect("outer bound variable packs"),
        Expr::bvar(0).expect("inner bound variable packs"),
    );
    Expr::lam(
        primary_name("left"),
        Expr::sort(Level::zero()),
        Expr::lam(
            primary_name("right"),
            Expr::sort(Level::zero()),
            body,
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    )
}

fn projection_context(parameter_count: usize) -> WhnfContext {
    WhnfContext::new(
        Vec::new(),
        vec![ProjectionRule::new(
            checker_name("GeneratedStructure"),
            checker_name("GeneratedConstructor"),
            parameter_count,
        )],
        ConstantEnvironment::empty(),
    )
}

fn definition_entry_with_constant_safety(
    name: impl Into<String>,
    level_parameters: Vec<WireName>,
    value: WireExpr,
    hint: ReducibilityHint,
    constant_safety: ConstantSafety,
    safety: DefinitionSafety,
) -> ConstantEntry {
    ConstantEntry::new(
        checker_name(name),
        ConstantDeclaration::definition(
            level_parameters,
            decoded(&Expr::sort(Level::zero())),
            constant_safety,
            DefinitionBody::new(value, hint, safety, Vec::new()),
        ),
    )
}

fn definition_entry(
    name: impl Into<String>,
    level_parameters: Vec<WireName>,
    value: WireExpr,
    hint: ReducibilityHint,
    safety: DefinitionSafety,
) -> ConstantEntry {
    definition_entry_with_constant_safety(
        name,
        level_parameters,
        value,
        hint,
        if safety == DefinitionSafety::Unsafe {
            ConstantSafety::Unsafe
        } else {
            ConstantSafety::Safe
        },
        safety,
    )
}

fn header_entry(
    name: impl Into<String>,
    kind: ConstantKind,
    safety: ConstantSafety,
) -> ConstantEntry {
    ConstantEntry::new(
        checker_name(name),
        ConstantDeclaration::header(
            Vec::new(),
            decoded(&Expr::sort(Level::zero())),
            kind,
            safety,
        ),
    )
}

fn constant_environment(entries: Vec<ConstantEntry>) -> ConstantEnvironment {
    match ConstantEnvironment::build(entries, EnvironmentBudget::unlimited()) {
        EnvironmentOutcome::Complete { environment, .. } => environment,
        other => panic!("test constant environment did not build: {other:?}"),
    }
}

fn definition_context(entries: Vec<ConstantEntry>) -> WhnfContext {
    WhnfContext::new(Vec::new(), Vec::new(), constant_environment(entries))
}

fn constructor(arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments
        .into_iter()
        .fold(constant("GeneratedConstructor"), Expr::app)
}

#[test]
fn generated_eager_whnf_matches_the_frozen_model() {
    const CASES: usize = 336;
    let context = WhnfContext::new(
        vec![FreeBinding::new(
            checker_name("generated_free"),
            decoded(&constant("generated_free_value")),
        )],
        projection_context(1).projection_rules().to_vec(),
        ConstantEnvironment::empty(),
    );
    for index in 0..CASES {
        let left_name = format!("left_{index}");
        let right_name = format!("right_{index}");
        let left = constant(left_name.clone());
        let right = constant(right_name.clone());
        let left_model = Frozen::Constant(left_name);
        let right_model = Frozen::Constant(right_name);
        let (input, expected) = match index % 8 {
            0 => (Expr::mdata(KVMap::new(), left), left_model),
            1 => (
                Expr::let_e(
                    primary_name("value"),
                    Expr::sort(Level::zero()),
                    left,
                    Expr::bvar(0).expect("let-bound variable packs"),
                    false,
                ),
                left_model,
            ),
            2 => (Expr::app(identity(), left), left_model),
            3 => (
                Expr::app(Expr::app(binary_function(), left), right),
                apply(left_model, right_model),
            ),
            4 => (
                Expr::app(Expr::app(identity(), left), right),
                apply(left_model, right_model),
            ),
            5 => (Expr::app(left, right), apply(left_model, right_model)),
            6 => (
                Expr::proj(
                    primary_name("GeneratedStructure"),
                    0,
                    constructor([left, right]),
                ),
                right_model,
            ),
            7 => (
                Expr::fvar(FVarId(primary_name("generated_free"))),
                Frozen::Constant("generated_free_value".to_owned()),
            ),
            _ => unreachable!("modulo eight"),
        };
        let result = complete(whnf(&decoded(&input), &context, WhnfBudget::unlimited()));
        assert_eq!(
            output_model(&result),
            expected,
            "frozen weak-head drift at generated case {index}"
        );
    }
}

#[test]
fn batched_beta_and_residual_reapplication_are_exact() {
    let left = constant("left");
    let right = constant("right");
    let tail = constant("tail");
    let expected_pair = apply(
        Frozen::Constant("left".to_owned()),
        Frozen::Constant("right".to_owned()),
    );

    let exact = complete(whnf(
        &decoded(&Expr::app(
            Expr::app(binary_function(), left.clone()),
            right.clone(),
        )),
        &WhnfContext::default(),
        WhnfBudget::unlimited(),
    ));
    assert_eq!(output_model(&exact), expected_pair);
    assert_eq!(
        exact.reductions, 1,
        "a contiguous beta batch is one weak-head reduction"
    );

    let residual = complete(whnf(
        &decoded(&Expr::app(
            Expr::app(Expr::app(binary_function(), left), right),
            tail,
        )),
        &WhnfContext::default(),
        WhnfBudget::unlimited(),
    ));
    assert_eq!(
        output_model(&residual),
        apply(expected_pair, Frozen::Constant("tail".to_owned()))
    );
    assert_eq!(
        residual.reductions, 1,
        "residual reapplication must not invent a second beta batch"
    );
}

#[test]
fn metadata_and_zeta_wrapping_do_not_change_the_weak_head() {
    let payload = constant("payload");
    let wrapped_value = Expr::mdata(KVMap::new(), payload);
    let wrapped_body = Expr::mdata(
        KVMap::new(),
        Expr::bvar(0).expect("let-bound variable packs"),
    );
    let input = Expr::mdata(
        KVMap::new(),
        Expr::let_e(
            primary_name("wrapped"),
            Expr::sort(Level::zero()),
            wrapped_value,
            wrapped_body,
            false,
        ),
    );
    let result = complete(whnf(
        &decoded(&input),
        &WhnfContext::default(),
        WhnfBudget::unlimited(),
    ));
    assert_eq!(
        output_model(&result),
        Frozen::Constant("payload".to_owned())
    );
    assert_eq!(
        result.reductions, 4,
        "outer metadata, zeta, body metadata, and value metadata are all live"
    );
}

#[test]
fn projection_parameter_offsets_are_exact() {
    let context = projection_context(2);
    let scrutinee = constructor([
        constant("parameter_0"),
        constant("parameter_1"),
        constant("field_0"),
        constant("field_1"),
    ]);
    for (index, expected) in [(0, "field_0"), (1, "field_1")] {
        let result = complete(whnf(
            &decoded(&Expr::proj(
                primary_name("GeneratedStructure"),
                index,
                scrutinee.clone(),
            )),
            &context,
            WhnfBudget::unlimited(),
        ));
        assert_eq!(
            output_model(&result),
            Frozen::Constant(expected.to_owned()),
            "projection {index} ignored the constructor parameter offset"
        );
        assert_eq!(result.reductions, 1);
    }

    let reapplied = complete(whnf(
        &decoded(&Expr::app(
            Expr::proj(primary_name("GeneratedStructure"), 0, scrutinee.clone()),
            constant("tail"),
        )),
        &context,
        WhnfBudget::unlimited(),
    ));
    assert_eq!(
        output_model(&reapplied),
        apply(
            Frozen::Constant("field_0".to_owned()),
            Frozen::Constant("tail".to_owned()),
        )
    );

    let absent = complete(whnf(
        &decoded(&Expr::proj(
            primary_name("GeneratedStructure"),
            2,
            scrutinee,
        )),
        &context,
        WhnfBudget::unlimited(),
    ));
    assert!(
        matches!(
            output_model(&absent),
            Frozen::Projection {
                structure,
                index: 2,
                ..
            } if structure == "GeneratedStructure"
        ),
        "an absent field stays stuck instead of being guessed"
    );
    assert_eq!(absent.reductions, 0);

    let overflow_context = projection_context(usize::MAX);
    assert_eq!(
        whnf(
            &decoded(&Expr::proj(
                primary_name("GeneratedStructure"),
                1,
                constructor(Vec::new()),
            )),
            &overflow_context,
            WhnfBudget::unlimited(),
        ),
        WhnfOutcome::Refused(WhnfRefusal::ProjectionIndexOverflow {
            rule: 0,
            parameter_count: usize::MAX,
            field_index: 1,
        })
    );
}

#[test]
fn stuck_constants_never_delta_unfold() {
    let constant_term = decoded(&constant("opaque"));
    let context = WhnfContext::new(
        vec![FreeBinding::new(
            checker_name("opaque"),
            decoded(&constant("wrong_delta_result")),
        )],
        Vec::new(),
        ConstantEnvironment::empty(),
    );
    let result = complete(whnf(&constant_term, &context, WhnfBudget::unlimited()));
    assert_eq!(output_model(&result), Frozen::Constant("opaque".to_owned()));
    assert_eq!(result.reductions, 0);

    let unmatched = complete(whnf(
        &decoded(&Expr::fvar(FVarId(primary_name("unmatched")))),
        &context,
        WhnfBudget::unlimited(),
    ));
    assert_eq!(
        output_model(&unmatched),
        Frozen::Free("unmatched".to_owned())
    );
    assert_eq!(unmatched.reductions, 0);
}

#[test]
fn safe_definitions_unfold_for_every_hint_while_non_safe_rows_stay_stuck() {
    let context = definition_context(vec![
        definition_entry(
            "safe_opaque",
            Vec::new(),
            decoded(&constant("opaque_target")),
            ReducibilityHint::Opaque,
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "safe_abbrev",
            Vec::new(),
            decoded(&constant("abbrev_target")),
            ReducibilityHint::Abbrev,
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "safe_regular",
            Vec::new(),
            decoded(&constant("regular_target")),
            ReducibilityHint::Regular(41),
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "unsafe_row",
            Vec::new(),
            decoded(&constant("must_not_escape")),
            ReducibilityHint::Regular(7),
            DefinitionSafety::Unsafe,
        ),
        definition_entry(
            "partial_row",
            Vec::new(),
            decoded(&constant("must_not_escape")),
            ReducibilityHint::Abbrev,
            DefinitionSafety::Partial,
        ),
        definition_entry_with_constant_safety(
            "unsafe_constant_safe_body",
            Vec::new(),
            decoded(&constant("must_not_escape")),
            ReducibilityHint::Regular(9),
            ConstantSafety::Unsafe,
            DefinitionSafety::Safe,
        ),
        header_entry("axiom", ConstantKind::Axiom, ConstantSafety::Safe),
        header_entry("theorem", ConstantKind::Theorem, ConstantSafety::Safe),
        header_entry("opaque", ConstantKind::Opaque, ConstantSafety::Safe),
        header_entry(
            "header_definition",
            ConstantKind::Definition,
            ConstantSafety::Safe,
        ),
        header_entry("inductive", ConstantKind::Inductive, ConstantSafety::Safe),
        header_entry(
            "constructor",
            ConstantKind::Constructor,
            ConstantSafety::Safe,
        ),
        header_entry("recursor", ConstantKind::Recursor, ConstantSafety::Safe),
        header_entry("quotient", ConstantKind::Quotient, ConstantSafety::Unsafe),
    ]);

    for (name, expected) in [
        ("safe_opaque", "opaque_target"),
        ("safe_abbrev", "abbrev_target"),
        ("safe_regular", "regular_target"),
    ] {
        let result = complete(whnf(
            &decoded(&constant(name)),
            &context,
            WhnfBudget::unlimited(),
        ));
        assert_eq!(output_model(&result), Frozen::Constant(expected.to_owned()));
        assert_eq!(result.reductions, 1);
    }

    for name in [
        "unsafe_row",
        "partial_row",
        "unsafe_constant_safe_body",
        "axiom",
        "theorem",
        "opaque",
        "header_definition",
        "inductive",
        "constructor",
        "recursor",
        "quotient",
        "absent_row",
    ] {
        let result = complete(whnf(
            &decoded(&constant(name)),
            &context,
            WhnfBudget::unlimited(),
        ));
        assert_eq!(output_model(&result), Frozen::Constant(name.to_owned()));
        assert_eq!(result.reductions, 0);
    }
}

#[test]
fn polymorphic_delta_instantiates_ordered_universe_parameters_exactly() {
    let u = checker_name("u");
    let v = checker_name("v");
    let value = decoded(&Expr::const_(
        primary_name("UniverseWitness"),
        vec![
            Level::param(primary_name("u")),
            Level::param(primary_name("v")),
        ],
    ));
    let context = definition_context(vec![definition_entry(
        "poly",
        vec![u, v],
        value,
        ReducibilityHint::Regular(3),
        DefinitionSafety::Safe,
    )]);
    let input = decoded(&Expr::const_(
        primary_name("poly"),
        vec![Level::one(), Level::zero()],
    ));
    let result = complete(whnf(&input, &context, WhnfBudget::unlimited()));
    let ExprNode::Constant { name, levels } = result
        .term
        .node(result.term.root())
        .expect("delta result root exists")
    else {
        panic!("polymorphic definition did not expose its constant body");
    };
    assert_eq!(model_name(name), "UniverseWitness");
    assert_eq!(levels.len(), 2);
    let LevelNode::Succ(zero) = result.term.level(levels[0]).expect("first level exists") else {
        panic!("the first universe parameter did not receive Level::one");
    };
    assert!(matches!(result.term.level(*zero), Some(LevelNode::Zero)));
    assert!(matches!(
        result.term.level(levels[1]),
        Some(LevelNode::Zero)
    ));
    assert_eq!(result.reductions, 1);

    assert!(matches!(
        whnf(
            &decoded(&constant("poly")),
            &context,
            WhnfBudget::unlimited(),
        ),
        WhnfOutcome::Refused(WhnfRefusal::DefinitionInstantiation {
            refusal: InstantiationRefusal::ArityMismatch {
                parameters: 2,
                values: 0,
            },
            ..
        })
    ));
}

#[test]
fn delta_preserves_application_order_and_continues_beta_and_projection() {
    let choose_left = Expr::lam(
        primary_name("left"),
        Expr::sort(Level::zero()),
        Expr::lam(
            primary_name("right"),
            Expr::sort(Level::zero()),
            Expr::bvar(1).expect("outer binder is in scope"),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let environment = constant_environment(vec![
        definition_entry(
            "choose_left",
            Vec::new(),
            decoded(&choose_left),
            ReducibilityHint::Regular(2),
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "packed",
            Vec::new(),
            decoded(&constructor([
                constant("parameter"),
                constant("selected_field"),
            ])),
            ReducibilityHint::Opaque,
            DefinitionSafety::Safe,
        ),
    ]);
    let context = WhnfContext::new(
        Vec::new(),
        vec![ProjectionRule::new(
            checker_name("GeneratedStructure"),
            checker_name("GeneratedConstructor"),
            1,
        )],
        environment,
    );

    let application = Expr::app(
        Expr::app(constant("choose_left"), constant("left_argument")),
        constant("right_argument"),
    );
    let application_result = complete(whnf(
        &decoded(&application),
        &context,
        WhnfBudget::unlimited(),
    ));
    assert_eq!(
        output_model(&application_result),
        Frozen::Constant("left_argument".to_owned())
    );
    assert_eq!(application_result.reductions, 2);

    let projection = Expr::proj(primary_name("GeneratedStructure"), 0, constant("packed"));
    let projection_result = complete(whnf(
        &decoded(&projection),
        &context,
        WhnfBudget::unlimited(),
    ));
    assert_eq!(
        output_model(&projection_result),
        Frozen::Constant("selected_field".to_owned())
    );
    assert_eq!(projection_result.reductions, 2);
}

#[test]
fn generated_safe_definition_delta_matches_frozen_targets() {
    const CASES: usize = 320;
    let entries = (0..CASES)
        .map(|index| {
            definition_entry(
                format!("generated_definition_{index}"),
                Vec::new(),
                decoded(&constant(format!("generated_target_{index}"))),
                match index % 3 {
                    0 => ReducibilityHint::Opaque,
                    1 => ReducibilityHint::Abbrev,
                    _ => ReducibilityHint::Regular(index as u32),
                },
                DefinitionSafety::Safe,
            )
        })
        .collect();
    let context = definition_context(entries);
    for index in 0..CASES {
        let result = complete(whnf(
            &decoded(&constant(format!("generated_definition_{index}"))),
            &context,
            WhnfBudget::unlimited(),
        ));
        assert_eq!(
            output_model(&result),
            Frozen::Constant(format!("generated_target_{index}"))
        );
        assert_eq!(result.reductions, 1);
    }
}

#[test]
fn delta_resources_cancellation_and_recursion_are_typed_and_recoverable() {
    let large_value = decoded(&Expr::app(
        constant("materialized_target"),
        constant("materialized_argument"),
    ));
    let context = definition_context(vec![
        definition_entry(
            "large",
            Vec::new(),
            large_value,
            ReducibilityHint::Regular(1),
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "loop",
            Vec::new(),
            decoded(&constant("loop")),
            ReducibilityHint::Regular(1),
            DefinitionSafety::Safe,
        ),
    ]);
    let large = decoded(&constant("large"));

    assert!(matches!(
        whnf(
            &large,
            &context,
            WhnfBudget::new(
                u64::MAX,
                u64::MAX,
                TermBudget::unlimited().with_max_arena_nodes(1),
            ),
        ),
        WhnfOutcome::Inconclusive(WhnfStop::DefinitionInstantiation {
            stop: TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: 1,
                observed: 2,
                ..
            },
            completed_reductions: 1,
            ..
        })
    ));

    let mut saw_delta_cancellation = false;
    for cancel_at in 1_u64..=64 {
        let mut polls = 0_u64;
        let interrupted = whnf_with(&large, &context, WhnfBudget::unlimited(), || {
            polls = polls.saturating_add(1);
            polls >= cancel_at
        });
        if matches!(
            interrupted,
            WhnfOutcome::Inconclusive(WhnfStop::DefinitionInstantiation {
                stop: TermStop::Cancelled { .. },
                ..
            })
        ) {
            saw_delta_cancellation = true;
            break;
        }
    }
    assert!(
        saw_delta_cancellation,
        "a cancellation poll must be observable inside definition instantiation"
    );

    let recovered = complete(whnf(&large, &context, WhnfBudget::unlimited()));
    assert_eq!(
        output_model(&recovered),
        apply(
            Frozen::Constant("materialized_target".to_owned()),
            Frozen::Constant("materialized_argument".to_owned()),
        )
    );

    assert!(matches!(
        whnf(
            &decoded(&constant("loop")),
            &context,
            WhnfBudget::new(100, 7, TermBudget::unlimited()),
        ),
        WhnfOutcome::Inconclusive(WhnfStop::Resource {
            limit: WhnfLimit::Reductions,
            allowed: 7,
            observed: 8,
            completed_reductions: 7,
            ..
        })
    ));
    assert_eq!(
        whnf(&large, &context, WhnfBudget::unlimited()),
        WhnfOutcome::Complete(recovered),
        "a recursive resource stop cannot poison the immutable environment"
    );
}

#[test]
fn duplicate_context_rows_and_free_cycles_are_refused() {
    let input = decoded(&constant("input"));
    let duplicate_free = WhnfContext::new(
        vec![
            FreeBinding::new(checker_name("x"), decoded(&constant("first"))),
            FreeBinding::new(checker_name("x"), decoded(&constant("second"))),
        ],
        Vec::new(),
        ConstantEnvironment::empty(),
    );
    assert_eq!(
        whnf(&input, &duplicate_free, WhnfBudget::unlimited()),
        WhnfOutcome::Refused(WhnfRefusal::DuplicateFreeBinding {
            first: 0,
            second: 1,
        })
    );

    let duplicate_projection = WhnfContext::new(
        Vec::new(),
        vec![
            ProjectionRule::new(checker_name("S"), checker_name("MkS"), 0),
            ProjectionRule::new(checker_name("S"), checker_name("OtherMkS"), 2),
        ],
        ConstantEnvironment::empty(),
    );
    assert_eq!(
        whnf(&input, &duplicate_projection, WhnfBudget::unlimited()),
        WhnfOutcome::Refused(WhnfRefusal::DuplicateProjectionRule {
            first: 0,
            second: 1,
        })
    );

    let cycle = WhnfContext::new(
        vec![
            FreeBinding::new(
                checker_name("x"),
                decoded(&Expr::fvar(FVarId(primary_name("y")))),
            ),
            FreeBinding::new(
                checker_name("y"),
                decoded(&Expr::fvar(FVarId(primary_name("x")))),
            ),
        ],
        Vec::new(),
        ConstantEnvironment::empty(),
    );
    let free_x = decoded(&Expr::fvar(FVarId(primary_name("x"))));
    assert_eq!(
        whnf(&free_x, &cycle, WhnfBudget::unlimited()),
        WhnfOutcome::Refused(WhnfRefusal::FreeBindingCycle { binding: 0 })
    );
}

#[test]
fn resource_and_cancellation_are_typed_nonanswers_with_exact_recovery() {
    let simple = decoded(&constant("simple"));
    assert!(matches!(
        whnf(
            &simple,
            &WhnfContext::default(),
            WhnfBudget::new(0, u64::MAX, TermBudget::unlimited()),
        ),
        WhnfOutcome::Inconclusive(WhnfStop::Resource {
            limit: WhnfLimit::Steps,
            allowed: 0,
            observed: 1,
            completed_steps: 0,
            completed_reductions: 0,
            ..
        })
    ));

    let metadata = decoded(&Expr::mdata(KVMap::new(), constant("payload")));
    assert!(matches!(
        whnf(
            &metadata,
            &WhnfContext::default(),
            WhnfBudget::new(u64::MAX, 0, TermBudget::unlimited()),
        ),
        WhnfOutcome::Inconclusive(WhnfStop::Resource {
            limit: WhnfLimit::Reductions,
            allowed: 0,
            observed: 1,
            completed_reductions: 0,
            ..
        })
    ));

    assert!(matches!(
        whnf(
            &simple,
            &WhnfContext::default(),
            WhnfBudget::new(u64::MAX, u64::MAX, TermBudget::new(0, u64::MAX),),
        ),
        WhnfOutcome::Inconclusive(WhnfStop::Materialization {
            phase: WhnfPhase::Initial,
            stop: TermStop::Resource {
                limit: TermLimit::Steps,
                allowed: 0,
                observed: 1,
                completed_steps: 0,
                ..
            },
            completed_steps: 1,
            completed_reductions: 0,
        })
    ));

    let stuck_application = decoded(&Expr::app(constant("function"), constant("argument")));
    let compact = whnf(
        &stuck_application,
        &WhnfContext::default(),
        WhnfBudget::new(
            u64::MAX,
            u64::MAX,
            TermBudget::unlimited().with_max_arena_nodes(3),
        ),
    );
    assert!(matches!(
        compact,
        WhnfOutcome::Complete(WhnfResult {
            reductions: 0,
            ref term,
            ..
        }) if term.nodes().len() == 3
    ));
    assert!(matches!(
        whnf(
            &stuck_application,
            &WhnfContext::default(),
            WhnfBudget::new(
                u64::MAX,
                u64::MAX,
                TermBudget::unlimited().with_max_arena_nodes(2),
            ),
        ),
        WhnfOutcome::Inconclusive(WhnfStop::Materialization {
            phase: WhnfPhase::Initial,
            stop: TermStop::Resource {
                limit: TermLimit::ArenaNodes,
                allowed: 2,
                observed: 3,
                ..
            },
            completed_reductions: 0,
            ..
        })
    ));

    assert!(matches!(
        whnf_with(
            &metadata,
            &WhnfContext::default(),
            WhnfBudget::unlimited(),
            || true,
        ),
        WhnfOutcome::Inconclusive(WhnfStop::Cancelled {
            polls: 1,
            completed_steps: 0,
            completed_reductions: 0,
            ..
        })
    ));

    let expected = whnf(&metadata, &WhnfContext::default(), WhnfBudget::unlimited());
    let mut polls = 0_u64;
    let interrupted = whnf_with(
        &metadata,
        &WhnfContext::default(),
        WhnfBudget::unlimited(),
        || {
            polls = polls.saturating_add(1);
            polls >= 2
        },
    );
    assert!(matches!(
        interrupted,
        WhnfOutcome::Inconclusive(WhnfStop::Materialization {
            phase: WhnfPhase::Initial,
            stop: TermStop::Cancelled { .. },
            completed_steps: 1,
            completed_reductions: 0,
        })
    ));
    assert_eq!(
        whnf(&metadata, &WhnfContext::default(), WhnfBudget::unlimited(),),
        expected,
        "a typed non-answer cannot mutate the source or poison exact recovery"
    );
}

fn deep_child() -> Result<(), String> {
    const DEPTH: usize = 50_000;
    let mut writer = CanonWriter::new();
    writer.schema(SCHEMA_EXPR);
    for _ in 0..DEPTH {
        writer.u8(11);
        writer.u64(0);
    }
    writer.u8(0);
    writer.u32(0);
    let term = match decode_expr(&writer.into_bytes(), DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(value)) => value,
        _ => return Err("deep primary-shaped metadata chain did not decode".to_owned()),
    };
    let result = match whnf(&term, &WhnfContext::default(), WhnfBudget::unlimited()) {
        WhnfOutcome::Complete(value) => value,
        _ => return Err("deep metadata reduction did not complete".to_owned()),
    };
    if result.reductions != DEPTH as u64 {
        return Err(format!(
            "deep reduction count drifted: {}",
            result.reductions
        ));
    }
    if result.term.nodes().len() != 1
        || !matches!(
            result.term.node(result.term.root()),
            Some(ExprNode::Bound { index: 0 })
        )
    {
        return Err("deep weak head was not the terminal bound variable".to_owned());
    }

    let mut writer = CanonWriter::new();
    writer.schema(SCHEMA_EXPR);
    for _ in 0..DEPTH {
        writer.u8(5);
    }
    writer.u8(0);
    writer.u32(0);
    for _ in 0..DEPTH {
        writer.u8(0);
        writer.u32(1);
    }
    let term = match decode_expr(&writer.into_bytes(), DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(value)) => value,
        _ => return Err("deep primary-shaped application spine did not decode".to_owned()),
    };
    let result = match whnf(&term, &WhnfContext::default(), WhnfBudget::unlimited()) {
        WhnfOutcome::Complete(value) => value,
        _ => return Err("deep stuck application did not complete".to_owned()),
    };
    if result.reductions != 0 {
        return Err(format!(
            "stuck application reduction count drifted: {}",
            result.reductions
        ));
    }
    if result.term.nodes().len() != DEPTH.saturating_mul(2).saturating_add(1)
        || !matches!(
            result.term.node(result.term.root()),
            Some(ExprNode::Apply { .. })
        )
    {
        return Err("deep stuck application was not rebuilt compactly".to_owned());
    }
    Ok(())
}

#[test]
fn deep_wrapper_reduction_fits_a_64k_stack() {
    const CHILD_ENV: &str = "FLN_CHECKER_WHNF_DEEP_CHILD";
    if std::env::var_os(CHILD_ENV).is_some() {
        let result = std::thread::Builder::new()
            .name("fln-checker-whnf-deep".to_owned())
            .stack_size(64 * 1024)
            .spawn(deep_child)
            .expect("spawn bounded-stack child thread")
            .join()
            .expect("bounded-stack child thread did not panic");
        result.expect("bounded-stack weak-head reduction");
        return;
    }

    let executable = std::env::current_exe().expect("current test executable");
    let output = Command::new(executable)
        .env(CHILD_ENV, "1")
        .args([
            "--exact",
            "deep_wrapper_reduction_fits_a_64k_stack",
            "--nocapture",
        ])
        .output()
        .expect("run bounded-stack child process");
    assert!(
        output.status.success(),
        "bounded-stack child failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn deep_delta_child() -> Result<(), String> {
    const DEPTH: usize = 50_000;
    let names: Vec<_> = (0..=DEPTH)
        .map(|index| format!("deep_definition_{index}"))
        .collect();
    let type_ = decoded(&Expr::sort(Level::zero()));
    let entries = (0..DEPTH)
        .map(|index| {
            ConstantEntry::new(
                checker_name(names[index].clone()),
                ConstantDeclaration::definition(
                    Vec::new(),
                    type_.clone(),
                    ConstantSafety::Safe,
                    DefinitionBody::new(
                        decoded(&constant(names[index + 1].clone())),
                        ReducibilityHint::Regular(index as u32),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            )
        })
        .collect();
    let environment = match ConstantEnvironment::build(entries, EnvironmentBudget::unlimited()) {
        EnvironmentOutcome::Complete { environment, .. } => environment,
        other => return Err(format!("deep constant environment failed: {other:?}")),
    };
    let context = WhnfContext::new(Vec::new(), Vec::new(), environment);
    let result = match whnf(
        &decoded(&constant(names[0].clone())),
        &context,
        WhnfBudget::unlimited(),
    ) {
        WhnfOutcome::Complete(result) => result,
        other => return Err(format!("deep definition chain did not complete: {other:?}")),
    };
    if result.reductions != DEPTH as u64 {
        return Err(format!(
            "deep delta reduction count drifted: {}",
            result.reductions
        ));
    }
    let Some(ExprNode::Constant { name, levels }) = result.term.node(result.term.root()) else {
        return Err("deep delta result is not a constant".to_owned());
    };
    if model_name(name) != names[DEPTH] || !levels.is_empty() {
        return Err("deep delta result is not the terminal definition name".to_owned());
    }
    Ok(())
}

#[test]
fn deep_safe_definition_chain_fits_a_64k_stack() {
    const CHILD_ENV: &str = "FLN_CHECKER_DELTA_DEEP_CHILD";
    if std::env::var_os(CHILD_ENV).is_some() {
        let result = std::thread::Builder::new()
            .name("fln-checker-delta-deep".to_owned())
            .stack_size(64 * 1024)
            .spawn(deep_delta_child)
            .expect("spawn bounded-stack delta child thread")
            .join()
            .expect("bounded-stack delta child thread did not panic");
        result.expect("bounded-stack safe-definition delta reduction");
        return;
    }

    let executable = std::env::current_exe().expect("current test executable");
    let output = Command::new(executable)
        .env(CHILD_ENV, "1")
        .args([
            "--exact",
            "deep_safe_definition_chain_fits_a_64k_stack",
            "--nocapture",
        ])
        .output()
        .expect("run bounded-stack delta child process");
    assert!(
        output.status.success(),
        "bounded-stack delta child failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn whnf_production_code_has_no_primary_semantic_path() {
    let source = include_str!("../src/whnf.rs");
    for forbidden in [
        "fln_core::",
        "TypeChecker",
        "Expr::whnf",
        "Expr::instantiate",
        "fln_kernel",
    ] {
        assert!(
            !source.contains(forbidden),
            "checker WHNF source shares forbidden semantic path `{forbidden}`"
        );
    }
}

// ---- KR-316/KR-317: recursor iota and the K corner -------------------------

fn sort(level: Level) -> WireExpr {
    decoded(&Expr::sort(level))
}

fn checker_qualified(components: &[&str]) -> WireName {
    let mut name = Name::anonymous();
    for component in components {
        name = Name::str(name, *component);
    }
    match decode_name(&name.to_canonical_bytes(), DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(value)) => value,
        other => panic!("primary-produced name did not decode: {other:?}"),
    }
}

/// The two-constructor family `Two : Type` with nullary `tt`/`ff` and its
/// eliminator: the minimal ordinary-iota shape (KR-316).
///
/// De Bruijn scopes are marked per line; `bv(i)` counts the i innermost
/// binders at that point.
fn two_family_entries() -> Vec<ConstantEntry> {
    let two = checker_name("Two");
    let tt = checker_qualified(&["Two", "tt"]);
    let ff = checker_qualified(&["Two", "ff"]);
    let rec = checker_qualified(&["Two", "rec"]);
    let v_name = checker_name("v");
    let v = Level::param(primary_name("v"));
    let two_const = || Expr::const_(primary_name("Two"), Vec::new());
    let tt_const = || Expr::const_(Name::from_components(["Two", "tt"]), Vec::new());
    let ff_const = || Expr::const_(Name::from_components(["Two", "ff"]), Vec::new());
    let bv = |index| Expr::bvar(index).expect("packs");
    // scope []: `Π (t : Two), Sort v`
    let motive_type = || {
        Expr::forall_e(
            primary_name("t"),
            two_const(),
            Expr::sort(v.clone()),
            BinderInfo::Default,
        )
    };
    // `Πi (motive : Π (t : Two), Sort v), Π (m_tt : motive tt),
    //  Π (m_ff : motive ff), Π (t : Two), motive t`
    let recursor_type = Expr::forall_e(
        primary_name("motive"),
        motive_type(),
        // scope [motive]
        Expr::forall_e(
            primary_name("m_tt"),
            Expr::app(bv(0), tt_const()),
            // scope [motive, m_tt]
            Expr::forall_e(
                primary_name("m_ff"),
                Expr::app(bv(1), ff_const()),
                // scope [motive, m_tt, m_ff]
                Expr::forall_e(
                    primary_name("t"),
                    two_const(),
                    // scope [motive, m_tt, m_ff, t]
                    Expr::app(bv(3), bv(0)),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Implicit,
    );
    // Rule telescopes `λ motive. λ m_tt. λ m_ff. <selected minor>`: at the
    // body the scope is [motive, m_tt, m_ff], so m_tt = bv(1), m_ff = bv(0).
    let rule_rhs = |selected_tt: bool| {
        Expr::lam(
            primary_name("motive"),
            motive_type(),
            // scope [motive]
            Expr::lam(
                primary_name("m_tt"),
                Expr::app(bv(0), tt_const()),
                // scope [motive, m_tt]
                Expr::lam(
                    primary_name("m_ff"),
                    Expr::app(bv(1), ff_const()),
                    // scope [motive, m_tt, m_ff]
                    bv(if selected_tt { 1 } else { 0 }),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        )
    };
    vec![
        ConstantEntry::new(
            two.clone(),
            ConstantDeclaration::inductive(
                Vec::new(),
                sort(Level::one()),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    0,
                    0,
                    vec![two.clone()],
                    vec![tt.clone(), ff.clone()],
                    0,
                    false,
                    false,
                ),
            ),
        ),
        ConstantEntry::new(
            tt.clone(),
            ConstantDeclaration::constructor(
                Vec::new(),
                decoded(&two_const()),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(two.clone(), 0, 0, 0),
            ),
        ),
        ConstantEntry::new(
            ff.clone(),
            ConstantDeclaration::constructor(
                Vec::new(),
                decoded(&two_const()),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(two.clone(), 1, 0, 0),
            ),
        ),
        ConstantEntry::new(
            rec,
            ConstantDeclaration::recursor(
                vec![v_name],
                decoded(&recursor_type),
                ConstantSafety::Safe,
                RecursorDeclaration::new(
                    vec![two],
                    0,
                    0,
                    1,
                    2,
                    vec![
                        RecursorRule::new(tt, 0, decoded(&rule_rhs(true))),
                        RecursorRule::new(ff, 0, decoded(&rule_rhs(false))),
                    ],
                    false,
                ),
            ),
        ),
    ]
}

/// The Prop-valued one-nullary-constructor family `EqS` (the `Eq` shape) with
/// its K-flagged eliminator: `EqS.rec` with a STUCK major of a same-endpoints
/// type must still reduce — the `to_cnstr_when_K` corner (KR-317).
fn eqs_family_entries() -> Vec<ConstantEntry> {
    let eqs = checker_name("EqS");
    let refl = checker_qualified(&["EqS", "refl"]);
    let rec = checker_qualified(&["EqS", "rec"]);
    let v_name = checker_name("v");
    let v = Level::param(primary_name("v"));
    let eqs_const = || Expr::const_(primary_name("EqS"), Vec::new());
    let refl_const = || Expr::const_(Name::from_components(["EqS", "refl"]), Vec::new());
    let bv = |index| Expr::bvar(index).expect("packs");
    // scope []: `Π (α : Type), Π (a : α), Π (b : α), Prop`
    let family_type = Expr::forall_e(
        primary_name("α"),
        Expr::sort(Level::one()),
        // scope [α]
        Expr::forall_e(
            primary_name("a"),
            bv(0),
            // scope [α, a]
            Expr::forall_e(
                primary_name("b"),
                bv(1),
                Expr::sort(Level::zero()),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    // scope []: `Πi (α : Type), Π (a : α), EqS α a a`
    let refl_type = Expr::forall_e(
        primary_name("α"),
        Expr::sort(Level::one()),
        // scope [α]
        Expr::forall_e(
            primary_name("a"),
            bv(0),
            // scope [α, a]
            Expr::app(Expr::app(Expr::app(eqs_const(), bv(1)), bv(0)), bv(0)),
            BinderInfo::Default,
        ),
        BinderInfo::Implicit,
    );
    // scope [α, a]: `Π (b : α), (EqS α a b) → Sort v`
    let motive_type = || {
        Expr::forall_e(
            primary_name("b"),
            bv(1),
            // scope [α, a, b]: EqS α a b is EqS applied to bv(2), bv(1), bv(0)
            Expr::forall_e(
                primary_name("_h"),
                Expr::app(Expr::app(Expr::app(eqs_const(), bv(2)), bv(1)), bv(0)),
                Expr::sort(v.clone()),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        )
    };
    // scope [α, a, motive]: `motive a (refl α a)`
    let minor_type = || {
        Expr::app(
            Expr::app(bv(0), bv(1)),
            Expr::app(Expr::app(refl_const(), bv(2)), bv(1)),
        )
    };
    // `Πi α. Πi a. Πi motive. Π (minor : motive a (refl α a)).
    //  Πi (b : α). Π (h : EqS α a b). motive b`
    let recursor_type = Expr::forall_e(
        primary_name("α"),
        Expr::sort(Level::one()),
        // scope [α]
        Expr::forall_e(
            primary_name("a"),
            bv(0),
            // scope [α, a]
            Expr::forall_e(
                primary_name("motive"),
                motive_type(),
                // scope [α, a, motive]
                Expr::forall_e(
                    primary_name("minor"),
                    minor_type(),
                    // scope [α, a, motive, minor]
                    Expr::forall_e(
                        primary_name("b"),
                        bv(3),
                        // scope [α, a, motive, minor, b]
                        Expr::forall_e(
                            primary_name("h"),
                            Expr::app(Expr::app(Expr::app(eqs_const(), bv(4)), bv(3)), bv(0)),
                            // scope [α, a, motive, minor, b, h]
                            Expr::app(bv(4), bv(1)),
                            BinderInfo::Default,
                        ),
                        BinderInfo::Implicit,
                    ),
                    BinderInfo::Default,
                ),
                BinderInfo::Implicit,
            ),
            BinderInfo::Implicit,
        ),
        BinderInfo::Implicit,
    );
    // `λ α. λ a. λ motive. λ minor. minor`; the body is bv(0) at scope
    // [α, a, motive, minor].
    let rule_rhs = Expr::lam(
        primary_name("α"),
        Expr::sort(Level::one()),
        // scope [α]
        Expr::lam(
            primary_name("a"),
            bv(0),
            // scope [α, a]
            Expr::lam(
                primary_name("motive"),
                motive_type(),
                // scope [α, a, motive]
                Expr::lam(
                    primary_name("minor"),
                    minor_type(),
                    bv(0),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    vec![
        ConstantEntry::new(
            eqs.clone(),
            ConstantDeclaration::inductive(
                Vec::new(),
                decoded(&family_type),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    2,
                    1,
                    vec![eqs.clone()],
                    vec![refl.clone()],
                    0,
                    false,
                    false,
                ),
            ),
        ),
        ConstantEntry::new(
            refl.clone(),
            ConstantDeclaration::constructor(
                Vec::new(),
                decoded(&refl_type),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(eqs.clone(), 0, 2, 0),
            ),
        ),
        ConstantEntry::new(
            rec,
            ConstantDeclaration::recursor(
                vec![v_name],
                decoded(&recursor_type),
                ConstantSafety::Safe,
                RecursorDeclaration::new(
                    vec![eqs],
                    2,
                    1,
                    1,
                    1,
                    vec![RecursorRule::new(refl, 0, decoded(&rule_rhs))],
                    true,
                ),
            ),
        ),
    ]
}

fn root_constant_name(term: &WireExpr) -> Option<&WireName> {
    match term.node(term.root()) {
        Some(ExprNode::Constant { name, .. }) => Some(name),
        _ => None,
    }
}

#[test]
fn recursor_iota_fires_on_a_constructor_major() {
    let context = definition_context(two_family_entries());
    let motive = constant("MotiveStub");
    let minor_tt = constant("MinorTt");
    let minor_ff = constant("MinorFf");
    let tt = Expr::const_(Name::from_components(["Two", "tt"]), Vec::new());
    let application = Expr::app(
        Expr::app(
            Expr::app(
                Expr::app(
                    Expr::const_(
                        Name::from_components(["Two", "rec"]),
                        vec![Level::param(primary_name("v"))],
                    ),
                    motive,
                ),
                minor_tt.clone(),
            ),
            minor_ff,
        ),
        tt,
    );
    let outcome = whnf(&decoded(&application), &context, WhnfBudget::unlimited());
    let WhnfOutcome::Complete(result) = outcome else {
        panic!("iota on a constructor major must complete: {outcome:?}");
    };
    let expected = decoded(&minor_tt);
    assert_eq!(
        root_constant_name(&result.term),
        root_constant_name(&expected),
        "Two.rec … tt must reduce to the tt minor"
    );
    assert!(
        result.reductions > 0,
        "the iota fire is a counted reduction"
    );
}

#[test]
fn recursor_iota_stays_stuck_on_a_variable_major() {
    let context = definition_context(two_family_entries());
    let application = Expr::app(
        Expr::app(
            Expr::app(
                Expr::app(
                    Expr::const_(
                        Name::from_components(["Two", "rec"]),
                        vec![Level::param(primary_name("v"))],
                    ),
                    constant("MotiveStub"),
                ),
                constant("MinorTt"),
            ),
            constant("MinorFf"),
        ),
        Expr::fvar(FVarId(primary_name("stuck"))),
    );
    let outcome = whnf(&decoded(&application), &context, WhnfBudget::unlimited());
    let WhnfOutcome::Complete(result) = outcome else {
        panic!("a stuck major must still complete with the term unchanged: {outcome:?}");
    };
    assert_eq!(result.reductions, 0, "no rule fires on a variable major");
    assert!(
        matches!(
            result.term.node(result.term.root()),
            Some(ExprNode::Apply { .. })
        ),
        "the stuck application is returned unreduced"
    );
}

#[test]
fn defeq_unfolds_only_the_demanded_recursor_major_with_global_reduction_budget() {
    let tt = Expr::const_(Name::from_components(["Two", "tt"]), Vec::new());
    let mut entries = two_family_entries();
    for (name, value, safety) in [
        ("alias1", tt.clone(), DefinitionSafety::Safe),
        ("alias2", constant("alias1"), DefinitionSafety::Safe),
        ("unsafe_major", tt, DefinitionSafety::Unsafe),
        ("MinorFf", constant("unused_body"), DefinitionSafety::Safe),
    ] {
        entries.push(definition_entry(
            name,
            Vec::new(),
            decoded(&value),
            ReducibilityHint::Regular(1),
            safety,
        ));
    }
    let context = definition_context(entries);
    let application = |major| {
        decoded(&Expr::app(
            Expr::app(
                Expr::app(
                    Expr::app(
                        Expr::const_(
                            Name::from_components(["Two", "rec"]),
                            vec![Level::param(primary_name("v"))],
                        ),
                        constant("MotiveStub"),
                    ),
                    constant("MinorTt"),
                ),
                constant("MinorFf"),
            ),
            major,
        ))
    };
    let expected = decoded(&constant("MinorTt"));
    let aliases = application(constant("alias2"));
    let mut limited = DefEqBudget::unlimited();
    limited.whnf.max_reductions = 1;
    assert!(matches!(
        def_eq(&aliases, &expected, &context, limited),
        DefEqOutcome::Inconclusive(DefEqStop::Whnf {
            stop: WhnfStop::Resource {
                limit: WhnfLimit::Reductions,
                ..
            },
            ..
        })
    ));
    let recovered = def_eq(&aliases, &expected, &context, DefEqBudget::unlimited());
    let DefEqOutcome::Equal(progress) = recovered else {
        panic!("recursor conversion must recover through both aliases: {recovered:?}");
    };
    assert_eq!(progress.delta_unfolds, 2, "the unused minor stays folded");
    for major in [constant("unknown_major"), constant("unsafe_major")] {
        let outcome = def_eq(
            &application(major),
            &expected,
            &context,
            DefEqBudget::unlimited(),
        );
        assert!(
            matches!(outcome, DefEqOutcome::Deferred { .. }),
            "an unavailable major cannot select a constructor rule: {outcome:?}"
        );
    }
}

/// fln-4o0g: a recursor whose major is a THEOREM application iota-reduces, as at
/// the pin, where `is_delta` admits `has_value()` = `is_theorem() ||
/// is_definition()` and `inductive_reduce_rec` takes the major's full `whnf`.
/// On Mathlib, `And.rec` into `Rat` over `Rat.instEncodable._proof_1` stayed
/// stuck here and `Rat.instEncodable._proof_3` deferred. An opaque with the same
/// value stays folded (`allow_opaque` is false at `is_delta`), and neither one is
/// a lazy-delta candidate.
#[test]
fn a_theorem_major_unfolds_so_iota_fires_while_an_opaque_major_stays_stuck() {
    let tt = || Expr::const_(Name::from_components(["Two", "tt"]), Vec::new());
    let two = || decoded(&Expr::const_(primary_name("Two"), Vec::new()));
    let mut entries = two_family_entries();
    entries.push(ConstantEntry::new(
        checker_name("tt_theorem"),
        ConstantDeclaration::theorem(Vec::new(), two(), decoded(&tt()), Vec::new()),
    ));
    entries.push(ConstantEntry::new(
        checker_name("tt_opaque"),
        ConstantDeclaration::opaque(
            Vec::new(),
            two(),
            ConstantSafety::Safe,
            decoded(&tt()),
            Vec::new(),
        ),
    ));
    let context = definition_context(entries);
    let theorem = context
        .constants()
        .find(&checker_name("tt_theorem"))
        .expect("the theorem is addressable");
    assert!(
        theorem.delta_body_in(DefinitionSafety::Safe).is_none(),
        "a theorem never takes a lazy-delta height"
    );
    let application = |major| {
        decoded(&Expr::app(
            Expr::app(
                Expr::app(
                    Expr::app(
                        Expr::const_(
                            Name::from_components(["Two", "rec"]),
                            vec![Level::param(primary_name("v"))],
                        ),
                        constant("MotiveStub"),
                    ),
                    constant("MinorTt"),
                ),
                constant("MinorFf"),
            ),
            major,
        ))
    };
    let expected = decoded(&constant("MinorTt"));

    let reduced = complete(whnf(
        &application(constant("tt_theorem")),
        &context,
        WhnfBudget::unlimited(),
    ));
    assert_eq!(
        root_constant_name(&reduced.term),
        root_constant_name(&expected),
        "Two.rec … tt_theorem must unfold the theorem and fire the tt rule"
    );
    let converted = def_eq(
        &application(constant("tt_theorem")),
        &expected,
        &context,
        DefEqBudget::unlimited(),
    );
    assert!(
        matches!(converted, DefEqOutcome::Equal(_)),
        "conversion over a theorem major must decide: {converted:?}"
    );

    let folded = complete(whnf(
        &application(constant("tt_opaque")),
        &context,
        WhnfBudget::unlimited(),
    ));
    assert_eq!(folded.reductions, 0, "no rule fires on an opaque major");
    let deferred = def_eq(
        &application(constant("tt_opaque")),
        &expected,
        &context,
        DefEqBudget::unlimited(),
    );
    assert!(
        matches!(deferred, DefEqOutcome::Deferred { .. }),
        "an opaque major cannot select a constructor rule: {deferred:?}"
    );
}

#[test]
fn k_corner_reduces_a_stuck_same_endpoints_major() {
    let context = definition_context(eqs_family_entries());
    let alpha = constant("EqsAlpha");
    let point = constant("EqsPoint");
    let motive = constant("EqsMotive");
    let minor = constant("EqsMinor");
    // The major's endpoints COINCIDE (`point` for both `a` and `b`), so the
    // stuck variable proof converts to the nullary constructor and iota fires.
    let application = Expr::app(
        Expr::app(
            Expr::app(
                Expr::app(
                    Expr::app(
                        Expr::app(
                            Expr::const_(
                                Name::from_components(["EqS", "rec"]),
                                vec![Level::param(primary_name("v"))],
                            ),
                            alpha.clone(),
                        ),
                        point.clone(),
                    ),
                    motive,
                ),
                minor.clone(),
            ),
            point,
        ),
        Expr::fvar(FVarId(primary_name("h"))),
    );
    let outcome = whnf(&decoded(&application), &context, WhnfBudget::unlimited());
    let WhnfOutcome::Complete(result) = outcome else {
        panic!("the K corner must complete: {outcome:?}");
    };
    let expected = decoded(&minor);
    assert_eq!(
        root_constant_name(&result.term),
        root_constant_name(&expected),
        "EqS.rec with a stuck same-endpoints major must reduce to the minor"
    );
}

#[test]
fn k_corner_stays_stuck_when_endpoints_differ() {
    let context = definition_context(eqs_family_entries());
    let alpha = constant("EqsAlpha");
    let point_a = constant("EqsPointA");
    let point_b = constant("EqsPointB");
    // a ≠ b: the gate must NOT fire (the pin's `is_def_eq` fails there too),
    // so the whole application stays stuck.
    let application = Expr::app(
        Expr::app(
            Expr::app(
                Expr::app(
                    Expr::app(
                        Expr::app(
                            Expr::const_(
                                Name::from_components(["EqS", "rec"]),
                                vec![Level::param(primary_name("v"))],
                            ),
                            alpha,
                        ),
                        point_a,
                    ),
                    constant("EqsMotive"),
                ),
                constant("EqsMinor"),
            ),
            point_b,
        ),
        Expr::fvar(FVarId(primary_name("h"))),
    );
    let outcome = whnf(&decoded(&application), &context, WhnfBudget::unlimited());
    let WhnfOutcome::Complete(result) = outcome else {
        panic!("a K-corner miss must still complete stuck: {outcome:?}");
    };
    assert!(
        matches!(
            result.term.node(result.term.root()),
            Some(ExprNode::Apply { .. })
        ),
        "the application is returned unreduced when the endpoints differ"
    );
}

// An independently assembled, ordinary Nat telescope. Tests of this layer use
// checker-owned metadata; source_matching also exercises actual dual admission.
fn nat_literal_family_entries() -> Vec<ConstantEntry> {
    use fln_core::expr::{Literal, NatLit};
    let n = FVarId(primary_name("n"));
    let m = FVarId(primary_name("m"));
    let z = FVarId(primary_name("z"));
    let s = FVarId(primary_name("s"));
    let ih = FVarId(primary_name("ih"));
    let nat = constant("Nat");
    let zero = Expr::const_(Name::from_components(["Nat", "zero"]), vec![]);
    let succ = |value| {
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "succ"]), vec![]),
            value,
        )
    };
    let close = |variables: &[(FVarId, Expr)], mut body: Expr, lambda: bool| {
        for (id, ty) in variables.iter().rev() {
            body = body.abstract_fvar(id, 0).unwrap();
            body = if lambda {
                Expr::lam(id.0.clone(), ty.clone(), body, BinderInfo::Default)
            } else {
                Expr::forall_e(id.0.clone(), ty.clone(), body, BinderInfo::Default)
            };
        }
        body
    };
    let motive = close(
        &[(n.clone(), nat.clone())],
        Expr::sort(Level::param(primary_name("u"))),
        false,
    );
    let zero_case = Expr::app(Expr::fvar(m.clone()), zero.clone());
    let succ_case = close(
        &[
            (n.clone(), nat.clone()),
            (ih, Expr::app(Expr::fvar(m.clone()), Expr::fvar(n.clone()))),
        ],
        Expr::app(Expr::fvar(m.clone()), succ(Expr::fvar(n.clone()))),
        false,
    );
    let prefix = vec![
        (m.clone(), motive),
        (z.clone(), zero_case),
        (s.clone(), succ_case),
    ];
    let mut all = prefix.clone();
    all.push((n.clone(), nat.clone()));
    let rec_type = close(
        &all,
        Expr::app(Expr::fvar(m.clone()), Expr::fvar(n.clone())),
        false,
    );
    let rec_call = [
        Expr::fvar(m),
        Expr::fvar(z.clone()),
        Expr::fvar(s.clone()),
        Expr::fvar(n.clone()),
    ]
    .into_iter()
    .fold(
        Expr::const_(
            Name::from_components(["Nat", "rec"]),
            vec![Level::param(primary_name("u"))],
        ),
        Expr::app,
    );
    let succ_rhs = close(
        &all,
        Expr::app(Expr::app(Expr::fvar(s), Expr::fvar(n)), rec_call),
        true,
    );
    let zero_rhs = close(&prefix, Expr::fvar(z), true);
    let nat_name = checker_name("Nat");
    let zero_name = checker_qualified(&["Nat", "zero"]);
    let succ_name = checker_qualified(&["Nat", "succ"]);
    vec![
        ConstantEntry::new(
            nat_name.clone(),
            ConstantDeclaration::inductive(
                vec![],
                decoded(&Expr::sort(Level::one())),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    0,
                    0,
                    vec![nat_name.clone()],
                    vec![zero_name.clone(), succ_name.clone()],
                    0,
                    true,
                    false,
                ),
            ),
        ),
        ConstantEntry::new(
            zero_name.clone(),
            ConstantDeclaration::constructor(
                vec![],
                decoded(&nat),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(nat_name.clone(), 0, 0, 0),
            ),
        ),
        ConstantEntry::new(
            succ_name.clone(),
            ConstantDeclaration::constructor(
                vec![],
                decoded(&Expr::forall_e(
                    Name::anonymous(),
                    nat.clone(),
                    nat,
                    BinderInfo::Default,
                )),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(nat_name.clone(), 1, 0, 1),
            ),
        ),
        ConstantEntry::new(
            checker_qualified(&["Nat", "rec"]),
            ConstantDeclaration::recursor(
                vec![checker_name("u")],
                decoded(&rec_type),
                ConstantSafety::Safe,
                RecursorDeclaration::new(
                    vec![nat_name],
                    0,
                    0,
                    1,
                    2,
                    vec![
                        RecursorRule::new(zero_name, 0, decoded(&zero_rhs)),
                        RecursorRule::new(succ_name, 1, decoded(&succ_rhs)),
                    ],
                    false,
                ),
            ),
        ),
        definition_entry(
            "five",
            vec![],
            decoded(&Expr::lit(Literal::Nat(NatLit::from_u64(5)))),
            ReducibilityHint::Abbrev,
            DefinitionSafety::Safe,
        ),
    ]
}
fn nat_predecessor_application(major: Expr) -> Expr {
    use fln_core::expr::{Literal, NatLit};
    let nat = constant("Nat");
    let motive = Expr::lam(
        Name::anonymous(),
        nat.clone(),
        nat.clone(),
        BinderInfo::Default,
    );
    let step = Expr::lam(
        primary_name("n"),
        nat.clone(),
        Expr::lam(
            primary_name("ih"),
            nat,
            Expr::bvar(1).unwrap(),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    [
        motive,
        Expr::lit(Literal::Nat(NatLit::from_u64(0))),
        step,
        major,
    ]
    .into_iter()
    .fold(
        Expr::const_(Name::from_components(["Nat", "rec"]), vec![Level::one()]),
        Expr::app,
    )
}

#[test]
fn nat_recursor_literal_major_is_compact_and_handles_multi_limb_borrow() {
    use fln_core::expr::{Literal, NatLit};
    let context = definition_context(nat_literal_family_entries());
    for (input, expected) in [
        (vec![], vec![]),
        (vec![1], vec![]),
        (vec![5], vec![4]),
        (vec![0, 1], vec![u64::MAX]),
        (vec![0, 0, 1], vec![u64::MAX, u64::MAX]),
        (vec![0, 3], vec![u64::MAX, 2]),
        (vec![u64::MAX], vec![u64::MAX - 1]),
    ] {
        let term =
            nat_predecessor_application(Expr::lit(Literal::Nat(NatLit::from_limbs_le(input))));
        let result = complete(whnf(&decoded(&term), &context, WhnfBudget::unlimited()));
        assert_eq!(
            result.term.node(result.term.root()),
            Some(&ExprNode::NatLiteral {
                limbs_le: expected.into()
            })
        );
        assert!(
            result.term.nodes().len() < 5,
            "must not construct unary numeral trees"
        );
        assert!(
            result.steps < 100,
            "magnitude must not drive reduction steps"
        );
    }
    let result = complete(whnf(
        &decoded(&nat_predecessor_application(constant("five"))),
        &context,
        WhnfBudget::unlimited(),
    ));
    assert_eq!(
        result.term.node(result.term.root()),
        Some(&ExprNode::NatLiteral {
            limbs_le: fln_checker::wire::SmallLimbs::one(4)
        })
    );
}

#[test]
fn nat_literal_recursor_does_not_borrow_another_familys_constructor_rules() {
    use fln_core::expr::{Literal, NatLit};
    let application = [
        constant("Motive"),
        constant("Left"),
        constant("Right"),
        Expr::lit(Literal::Nat(NatLit::from_u64(0))),
    ]
    .into_iter()
    .fold(
        Expr::const_(Name::from_components(["Two", "rec"]), vec![Level::one()]),
        Expr::app,
    );
    let result = complete(whnf(
        &decoded(&application),
        &definition_context(two_family_entries()),
        WhnfBudget::unlimited(),
    ));
    assert_eq!(result.reductions, 0);
    let mut entries = nat_literal_family_entries();
    entries.retain(|e| e.name() != &checker_qualified(&["Nat", "succ"]));
    let major = Expr::lit(Literal::Nat(NatLit::from_u64(5)));
    let result = complete(whnf(
        &decoded(&nat_predecessor_application(major)),
        &definition_context(entries),
        WhnfBudget::unlimited(),
    ));
    assert_eq!(
        result.reductions, 0,
        "no reduction from a missing constructor declaration"
    );
}

#[test]
fn nat_literal_recursor_work_exhaustion_and_cancellation_are_nonanswers() {
    use fln_core::expr::{Literal, NatLit};
    let term = decoded(&nat_predecessor_application(Expr::lit(Literal::Nat(
        NatLit::from_limbs_le(vec![0, 0, 1]),
    ))));
    let context = definition_context(nat_literal_family_entries());
    assert!(matches!(
        whnf(
            &term,
            &context,
            WhnfBudget::new(u64::MAX, 0, TermBudget::unlimited())
        ),
        WhnfOutcome::Inconclusive(_)
    ));
    assert!(matches!(
        whnf(
            &term,
            &context,
            WhnfBudget::new(0, u64::MAX, TermBudget::unlimited())
        ),
        WhnfOutcome::Inconclusive(_)
    ));
    assert!(matches!(
        whnf_with(&term, &context, WhnfBudget::unlimited(), || true),
        WhnfOutcome::Inconclusive(_)
    ));
}

fn two_eliminate(major: Expr, yes: Expr, no: Expr) -> Expr {
    [constant("MotiveStub"), yes, no, major].into_iter().fold(
        Expr::const_(Name::from_components(["Two", "rec"]), vec![Level::one()]),
        Expr::app,
    )
}

#[test]
fn defeq_normalizes_saturated_recursor_spines_before_application_congruence() {
    let tt = Expr::const_(Name::from_components(["Two", "tt"]), Vec::new());
    let yes = Expr::app(constant("Result"), constant("payload"));
    let call = two_eliminate(tt.clone(), yes.clone(), constant("other"));
    let context = definition_context(two_family_entries());
    let left = decoded(&Expr::app(constant("Wrap"), call));
    let right = decoded(&Expr::app(constant("Wrap"), yes));
    assert!(matches!(
        def_eq(&left, &right, &context, DefEqBudget::unlimited()),
        DefEqOutcome::Equal(_)
    ));

    // Extra arguments apply to the selected minor's function result, not to
    // the recursor head or the inactive minor. The complete spine is needed.
    let minor = Expr::lam(
        primary_name("x"),
        constant("Domain"),
        Expr::app(constant("Result"), Expr::bvar(0).unwrap()),
        BinderInfo::Default,
    );
    let left = decoded(&Expr::app(
        two_eliminate(tt, minor, constant("unused")),
        constant("payload"),
    ));
    let right = decoded(&Expr::app(constant("Result"), constant("payload")));
    assert!(matches!(
        def_eq(&left, &right, &context, DefEqBudget::unlimited()),
        DefEqOutcome::Equal(_)
    ));
}

/// A stuck recursor application is returned with the major it had, as the
/// pin's `whnf_core` returns `e` when `reduce_recursor` fails, and the work
/// spent normalizing that major is not reported as progress. `alias` unfolds
/// to `opaque_major`, on which no rule fires. Keeping the normalized major
/// instead grew `Int32.toBitVec_div`'s terms from 179 nodes to 74,901 in one
/// whnf; reporting the discarded work as progress would make a caller resubmit
/// the unchanged term forever.
#[test]
fn a_stuck_recursor_keeps_its_major_and_reports_no_progress() {
    let mut entries = two_family_entries();
    entries.push(definition_entry(
        "alias",
        Vec::new(),
        decoded(&constant("opaque_major")),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    ));
    let context = definition_context(entries);
    let input = decoded(&two_eliminate(
        constant("alias"),
        constant("yes"),
        constant("no"),
    ));
    let first = complete(whnf(&input, &context, WhnfBudget::unlimited()));
    assert_eq!(
        output_model(&first),
        frozen(&input, input.root()),
        "the stuck application keeps `alias` as its major"
    );
    assert_eq!(
        (first.reductions, first.delta_reductions),
        (0, 0),
        "a major normalized and discarded is not progress"
    );
    let second = complete(whnf(&first.term, &context, WhnfBudget::unlimited()));
    assert_eq!(
        second.reductions, 0,
        "a stable major must not report phantom progress"
    );
}

#[test]
fn stuck_recursor_inputs_can_still_be_compared_by_congruence() {
    let mut entries = two_family_entries();
    entries.push(definition_entry(
        "alias",
        Vec::new(),
        decoded(&constant("opaque_major")),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    ));
    let context = definition_context(entries);
    let beta = Expr::app(
        Expr::lam(
            primary_name("x"),
            constant("Domain"),
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        ),
        constant("yes"),
    );
    let left = decoded(&two_eliminate(constant("alias"), beta, constant("no")));
    let right = decoded(&two_eliminate(
        constant("opaque_major"),
        constant("yes"),
        constant("no"),
    ));
    let mut budget = DefEqBudget::unlimited();
    budget.max_materialized_arena_nodes = 10_000;
    budget.max_slow_comparisons = 1_000;
    assert!(matches!(
        def_eq(&left, &right, &context, budget),
        DefEqOutcome::Equal(_)
    ));
    assert!(
        !matches!(
            def_eq(&left, &decoded(&constant("yes")), &context, budget),
            DefEqOutcome::Equal(_)
        ),
        "an unknown major cannot select the first constructor"
    );
}

fn k_application(alpha: Expr, left: Expr, right: Expr) -> Expr {
    [
        alpha,
        left,
        constant("KTestMotive"),
        constant("KTestMinor"),
        right,
        Expr::fvar(FVarId(primary_name("KTestEvidence"))),
    ]
    .into_iter()
    .fold(
        Expr::const_(Name::from_components(["EqS", "rec"]), vec![Level::one()]),
        Expr::app,
    )
}

#[test]
fn k_gate_preserves_external_locals_while_consuming_its_telescope() {
    let context = definition_context(eqs_family_entries());
    for left in 0..6 {
        for right in 0..6 {
            let application = k_application(
                Expr::bvar(6).unwrap(),
                Expr::bvar(left).unwrap(),
                Expr::bvar(right).unwrap(),
            );
            let WhnfOutcome::Complete(result) =
                whnf(&decoded(&application), &context, WhnfBudget::unlimited())
            else {
                panic!("K gate must complete for open endpoint pair {left}, {right}");
            };
            assert_eq!(
                root_constant_name(&result.term) == Some(&checker_name("KTestMinor")),
                left == right,
                "outer endpoint pair {left}, {right} was captured"
            );
        }
    }
}

#[test]
fn k_gate_compares_computed_endpoints_without_capturing_nested_binders() {
    let context = definition_context(eqs_family_entries());
    let identity = Expr::lam(
        primary_name("x"),
        constant("A"),
        Expr::bvar(0).unwrap(),
        BinderInfo::Default,
    );
    let applied = |x| Expr::app(identity.clone(), x);
    let function = Expr::lam(
        primary_name("z"),
        constant("B"),
        Expr::bvar(2).unwrap(),
        BinderInfo::Default,
    );
    for point in [Expr::bvar(0).unwrap(), Expr::bvar(3).unwrap(), function] {
        let call = k_application(constant("A"), applied(point.clone()), point);
        let WhnfOutcome::Complete(result) =
            whnf(&decoded(&call), &context, WhnfBudget::unlimited())
        else {
            panic!("definitionally equal endpoints must finish");
        };
        assert_eq!(
            root_constant_name(&result.term),
            Some(&checker_name("KTestMinor"))
        );
    }
    let left = applied(Expr::bvar(0).unwrap());
    let right = applied(Expr::bvar(1).unwrap());
    let WhnfOutcome::Complete(result) = whnf(
        &decoded(&k_application(constant("A"), left, right)),
        &context,
        WhnfBudget::unlimited(),
    ) else {
        panic!("distinct endpoints must remain a completed stuck expression");
    };
    assert!(matches!(
        result.term.node(result.term.root()),
        Some(ExprNode::Apply { .. })
    ));
}

#[test]
fn k_gate_shares_a_telescope_argument_used_by_both_endpoints() {
    let context = definition_context(eqs_family_entries());
    let endpoint = (0..96).fold(constant("point"), |arg, _| Expr::app(constant("f"), arg));
    let bound = Expr::bvar(0).unwrap();
    let call = decoded(&Expr::let_e(
        primary_name("shared"),
        constant("A"),
        endpoint,
        k_application(constant("A"), bound.clone(), bound),
        false,
    ));
    // The input contains one endpoint and the recursor application. Its own
    // arena size plus the small EqS telescope suffices for every intermediate.
    let nodes = call.nodes().len() as u64 + 24;
    let budget = WhnfBudget::new(
        u64::MAX,
        u64::MAX,
        TermBudget::unlimited().with_max_arena_nodes(nodes),
    );
    let result = complete(whnf(&call, &context, budget));
    assert_eq!(
        root_constant_name(&result.term),
        Some(&checker_name("KTestMinor")),
    );
}

#[test]
fn k_gate_does_not_unfold_unsafe_or_partial_endpoint_definitions() {
    for safety in [DefinitionSafety::Unsafe, DefinitionSafety::Partial] {
        let mut entries = eqs_family_entries();
        entries.push(definition_entry(
            "restricted_endpoint",
            Vec::new(),
            decoded(&constant("point")),
            ReducibilityHint::Regular(1),
            safety,
        ));
        let context = definition_context(entries);
        let call = decoded(&k_application(
            constant("A"),
            constant("restricted_endpoint"),
            constant("point"),
        ));
        let WhnfOutcome::Complete(result) = whnf(&call, &context, WhnfBudget::unlimited()) else {
            panic!("restricted endpoint must remain stuck");
        };
        assert!(matches!(
            result.term.node(result.term.root()),
            Some(ExprNode::Apply { .. })
        ));
    }
}

#[test]
fn k_gate_conversion_resource_stops_are_recoverable_nonanswers() {
    let context = definition_context(eqs_family_entries());
    let point = Expr::bvar(0).unwrap();
    let identity = Expr::lam(
        primary_name("x"),
        constant("A"),
        Expr::bvar(0).unwrap(),
        BinderInfo::Default,
    );
    let call = decoded(&k_application(
        constant("A"),
        Expr::app(identity, point.clone()),
        point,
    ));
    let mut small = WhnfBudget::unlimited();
    small.max_reductions = 0;
    assert!(matches!(
        whnf(&call, &context, small),
        WhnfOutcome::Inconclusive(_)
    ));
    assert!(matches!(
        whnf_with(&call, &context, WhnfBudget::unlimited(), || true),
        WhnfOutcome::Inconclusive(_)
    ));
    let WhnfOutcome::Complete(result) = whnf(&call, &context, WhnfBudget::unlimited()) else {
        panic!("fresh budget must recover");
    };
    assert_eq!(
        root_constant_name(&result.term),
        Some(&checker_name("KTestMinor"))
    );
}

#[test]
fn failed_k_gate_work_does_not_resubmit_an_unchanged_conversion_pair() {
    let context = definition_context(eqs_family_entries());
    let identity = Expr::lam(
        primary_name("x"),
        constant("A"),
        Expr::bvar(0).unwrap(),
        BinderInfo::Default,
    );
    let call = decoded(&k_application(
        constant("A"),
        Expr::app(identity, Expr::fvar(FVarId(primary_name("pointA")))),
        Expr::fvar(FVarId(primary_name("pointB"))),
    ));
    let mut budget = DefEqBudget::unlimited();
    budget.max_normalizations = 8;
    let outcome = def_eq(&call, &decoded(&constant("KTestMinor")), &context, budget);
    let DefEqOutcome::Deferred { progress, .. } = outcome else {
        panic!(
            "an unchanged stuck cast must defer without exhausting the normalization budget: {outcome:?}"
        );
    };
    assert!(
        progress.whnf_reductions > 0,
        "the failed gate still accounts for its work"
    );
    assert!(progress.normalizations < 8);
}

#[test]
fn k_gate_compares_compact_literals_without_unary_expansion() {
    use fln_core::expr::{Literal, NatLit};
    let context = definition_context(eqs_family_entries());
    let values = [
        NatLit::from_u64(0),
        NatLit::from_u64(7),
        NatLit::from_u64(u64::MAX),
        NatLit::from_limbs_le(vec![0, 0, 1]),
    ];
    for (i, left) in values.iter().enumerate() {
        for (j, right) in values.iter().enumerate() {
            let call = decoded(&k_application(
                constant("Nat"),
                Expr::lit(Literal::Nat(left.clone())),
                Expr::lit(Literal::Nat(right.clone())),
            ));
            let WhnfOutcome::Complete(result) = whnf(&call, &context, WhnfBudget::unlimited())
            else {
                panic!("compact K gate pair {i}, {j} must terminate");
            };
            assert_eq!(
                root_constant_name(&result.term) == Some(&checker_name("KTestMinor")),
                i == j
            );
            assert!(
                result.steps < 2000,
                "literal size, not value, bounds this comparison"
            );
        }
    }
}

#[test]
fn literal_k_gate_preserves_cancellation_and_resource_boundaries() {
    use fln_core::expr::{Literal, NatLit};
    let context = definition_context(eqs_family_entries());
    let point = Expr::lit(Literal::Nat(NatLit::from_u64(9)));
    let call = decoded(&k_application(constant("Nat"), point.clone(), point));
    let mut small = WhnfBudget::unlimited();
    small.max_steps = 1;
    assert!(matches!(
        whnf(&call, &context, small),
        WhnfOutcome::Inconclusive(_)
    ));
    assert!(matches!(
        whnf_with(&call, &context, WhnfBudget::unlimited(), || true),
        WhnfOutcome::Inconclusive(_)
    ));
    let WhnfOutcome::Complete(result) = whnf(&call, &context, WhnfBudget::unlimited()) else {
        panic!("fresh budget must recover");
    };
    assert_eq!(
        root_constant_name(&result.term),
        Some(&checker_name("KTestMinor"))
    );
}

#[test]
fn k_gate_compares_literal_and_explicit_nat_layers_symmetrically() {
    use fln_core::expr::{Literal, NatLit};
    let mut entries = eqs_family_entries();
    entries.extend(nat_literal_family_entries());
    let context = definition_context(entries);
    let values: [Vec<u64>; 5] = [vec![], vec![1], vec![7], vec![0, 1], vec![0, 0, 1]];
    for (i, value) in values.iter().enumerate() {
        let explicit = if value.is_empty() {
            Expr::const_(Name::from_components(["Nat", "zero"]), vec![])
        } else {
            let mut limbs = value.clone();
            let mut borrow = true;
            for limb in &mut limbs {
                let (v, b) = limb.overflowing_sub(u64::from(borrow));
                *limb = v;
                borrow = b;
            }
            if limbs.last() == Some(&0) {
                limbs.pop();
            }
            Expr::app(
                Expr::const_(Name::from_components(["Nat", "succ"]), vec![]),
                Expr::lit(Literal::Nat(NatLit::from_limbs_le(limbs))),
            )
        };
        for (j, other) in values.iter().enumerate() {
            let other = Expr::lit(Literal::Nat(NatLit::from_limbs_le(other.clone())));
            for (left, right) in [(other.clone(), explicit.clone()), (explicit.clone(), other)] {
                let input = decoded(&k_application(constant("Nat"), left, right));
                let result = complete(whnf(&input, &context, WhnfBudget::unlimited()));
                assert_eq!(
                    root_constant_name(&result.term) == Some(&checker_name("KTestMinor")),
                    i == j
                );
                assert!(
                    result.steps < 4000,
                    "work must follow limb width, not numeral magnitude"
                );
            }
        }
    }
}

#[test]
fn literal_constructor_k_gate_does_not_borrow_foreign_or_partial_constructors() {
    use fln_core::expr::{Literal, NatLit};
    let mut entries = eqs_family_entries();
    entries.extend(nat_literal_family_entries());
    let context = definition_context(entries);
    let zero = Expr::lit(Literal::Nat(NatLit::from_u64(0)));
    let one = Expr::lit(Literal::Nat(NatLit::from_u64(1)));
    for constructor in [
        Expr::const_(Name::from_components(["Nat", "succ"]), vec![]),
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "zero"]), vec![]),
            zero.clone(),
        ),
        Expr::app(
            Expr::const_(Name::from_components(["Other", "succ"]), vec![]),
            zero.clone(),
        ),
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "succ"]), vec![Level::one()]),
            zero.clone(),
        ),
    ] {
        let input = decoded(&k_application(constant("Nat"), one.clone(), constructor));
        let result = complete(whnf(&input, &context, WhnfBudget::unlimited()));
        assert_ne!(
            root_constant_name(&result.term),
            Some(&checker_name("KTestMinor"))
        );
    }
    let input = decoded(&k_application(
        constant("Nat"),
        one,
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "succ"]), vec![]),
            zero,
        ),
    ));
    assert!(matches!(
        whnf_with(&input, &context, WhnfBudget::unlimited(), || true),
        WhnfOutcome::Inconclusive(_)
    ));
    let mut limited = WhnfBudget::unlimited();
    limited.max_steps = 2;
    assert!(matches!(
        whnf(&input, &context, limited),
        WhnfOutcome::Inconclusive(_)
    ));
    let recovered = complete(whnf(&input, &context, WhnfBudget::unlimited()));
    assert_eq!(
        root_constant_name(&recovered.term),
        Some(&checker_name("KTestMinor"))
    );
}

fn natural_operation(name: &str, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments.into_iter().fold(
        Expr::const_(Name::from_components(["Nat", name]), vec![]),
        Expr::app,
    )
}
fn numeric_literal(n: u64) -> Expr {
    Expr::lit(fln_core::expr::Literal::Nat(
        fln_core::expr::NatLit::from_u64(n),
    ))
}
#[test]
fn recursors_demand_checker_owned_natural_computation() {
    let context = definition_context(nat_literal_family_entries());
    for (major, expected) in [
        (
            natural_operation("add", [numeric_literal(5), numeric_literal(7)]),
            11,
        ),
        (
            natural_operation(
                "mul",
                [
                    natural_operation("add", [numeric_literal(1), numeric_literal(2)]),
                    numeric_literal(4),
                ],
            ),
            11,
        ),
        (
            natural_operation("sub", [numeric_literal(5), numeric_literal(9)]),
            0,
        ),
    ] {
        let term = decoded(&nat_predecessor_application(major));
        let result = complete(whnf(&term, &context, WhnfBudget::unlimited()));
        assert_eq!(result.term, decoded(&numeric_literal(expected)));
        assert!(result.reductions > 0);
    }
}
#[test]
fn open_arithmetic_demands_do_not_turn_spent_work_into_false_progress() {
    let context = definition_context(nat_literal_family_entries());
    let term = decoded(&nat_predecessor_application(natural_operation(
        "add",
        [
            Expr::fvar(FVarId(primary_name("unknown"))),
            numeric_literal(7),
        ],
    )));
    let result = complete(whnf(&term, &context, WhnfBudget::unlimited()));
    assert!(result.has_auxiliary_work);
    assert_eq!(
        frozen(&result.term, result.term.root()),
        frozen(&term, term.root())
    );
    let outcome = def_eq(
        &term,
        &decoded(&numeric_literal(7)),
        &context,
        DefEqBudget::new(
            fln_checker::defeq::QuickDefEqBudget::unlimited(),
            10_000,
            1_000,
            1_000_000,
            10_000_000,
            WhnfBudget::unlimited(),
        ),
    );
    assert!(
        matches!(outcome, DefEqOutcome::Deferred { .. }),
        "{outcome:?}"
    );
}
/// With one side a definition and the other a projection application, the
/// checker reduces the projection side first, as the pin's
/// `try_unfold_proj_app` does. When that reduction spends work but rebuilds the
/// same term it is no progress: the pin compares the result with its input, and
/// the definition side unfolds. Here the projected structure is the stuck cast
/// of `failed_k_gate_work_does_not_resubmit_an_unchanged_conversion_pair`,
/// whose K gate fails after spending reductions; `Finset.choose_eq_iff`
/// resubmitted such a pair, over a stuck `Eq.rec`, for 24.9M comparisons. Both
/// sides of the rule, within the sibling test's eight normalizations.
#[test]
fn a_projection_side_rebuilt_unchanged_lets_the_definition_side_unfold() {
    let identity = Expr::lam(
        primary_name("x"),
        constant("A"),
        Expr::bvar(0).unwrap(),
        BinderInfo::Default,
    );
    // `(EqS.rec A (id a) KTestMotive KTestMinor b evidence).0`
    let stuck = |a: Expr, b: Expr, evidence: Expr| {
        let cast = [
            constant("A"),
            Expr::app(identity.clone(), a),
            constant("KTestMotive"),
            constant("KTestMinor"),
            b,
            evidence,
        ]
        .into_iter()
        .fold(
            Expr::const_(Name::from_components(["EqS", "rec"]), vec![Level::one()]),
            Expr::app,
        );
        Expr::proj(primary_name("GeneratedStructure"), 0, cast)
    };
    let body = stuck(
        Expr::bvar(2).unwrap(),
        Expr::bvar(1).unwrap(),
        Expr::bvar(0).unwrap(),
    );
    let unfolds_to_stuck = ["a", "b", "evidence"]
        .iter()
        .rev()
        .fold(body, |body, name| {
            Expr::lam(
                primary_name(*name),
                constant("A"),
                body,
                BinderInfo::Default,
            )
        });
    let mut entries = eqs_family_entries();
    entries.push(definition_entry(
        "wrapStuck",
        Vec::new(),
        decoded(&unfolds_to_stuck),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    ));
    let context = WhnfContext::new(
        Vec::new(),
        vec![ProjectionRule::new(
            checker_name("GeneratedStructure"),
            checker_name("GeneratedConstructor"),
            0,
        )],
        constant_environment(entries),
    );
    let free = |name: &str| Expr::fvar(FVarId(primary_name(name)));
    let (a, b, evidence) = (free("pointA"), free("pointB"), free("KTestEvidence"));
    let wrapped = [a.clone(), b.clone(), evidence.clone()]
        .into_iter()
        .fold(constant("wrapStuck"), Expr::app);
    let projected = stuck(a, b, evidence);
    let mut budget = DefEqBudget::unlimited();
    budget.max_normalizations = 8;
    for (left, right) in [(wrapped.clone(), projected.clone()), (projected, wrapped)] {
        let outcome = def_eq(&decoded(&left), &decoded(&right), &context, budget);
        assert!(matches!(outcome, DefEqOutcome::Equal(_)), "{outcome:?}");
    }
}
/// An open discriminant is not evaluated as a literal. The pin's `reduce_nat`
/// would try it, so this is a deliberate departure (see
/// `NatReductionScope::DemandedMajor`). The major `wrap (tower x)` normalizes
/// to `Nat.succ (tower x)`, a constructor
/// application iota fires on, so the predecessor is `tower x` either way.
/// Normalizing `tower x` first, in the hope of a literal, walks all of `tower`
/// for nothing, and the open discriminants of
/// `assemble₃_eq_some_iff_utf8EncodeChar_eq` nest that walk until it takes
/// minutes.
#[test]
fn an_open_demanded_major_is_not_normalized_for_a_literal() {
    const DEPTH: usize = 200;
    let succ = |value| {
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "succ"]), vec![]),
            value,
        )
    };
    let lambda = |body| {
        Expr::lam(
            primary_name("n"),
            constant("Nat"),
            body,
            BinderInfo::Default,
        )
    };
    let tower = (0..DEPTH).fold(Expr::bvar(0).unwrap(), |inner, _| succ(inner));
    let mut entries = nat_literal_family_entries();
    for (name, body) in [("tower", tower), ("wrap", succ(Expr::bvar(0).unwrap()))] {
        entries.push(definition_entry(
            name,
            vec![],
            decoded(&lambda(body)),
            ReducibilityHint::Regular(1),
            DefinitionSafety::Safe,
        ));
    }
    let context = definition_context(entries);
    let tower_x = Expr::app(constant("tower"), Expr::fvar(FVarId(primary_name("x"))));
    let alone = complete(whnf(&decoded(&tower_x), &context, WhnfBudget::unlimited()));
    let major = Expr::app(constant("wrap"), tower_x);
    let term = decoded(&nat_predecessor_application(major));
    let result = complete(whnf(&term, &context, WhnfBudget::unlimited()));
    assert_eq!(
        frozen(&result.term, result.term.root()),
        frozen(&alone.term, alone.term.root())
    );
    assert!(
        result.steps < alone.steps + 64,
        "the predecessor of `wrap (tower x)` took {} steps against {} for `tower x` \
         alone: the open discriminant was normalized for a literal",
        result.steps,
        alone.steps
    );
}

/// The other side of `an_open_nat_operation_whose_operands_normalize_to_literals_computes`:
/// an operand with a variable that is genuinely free is not normalized in the
/// hope of a literal. `Nat.add (tower x) 3` for a free `x` would walk all 200
/// layers of `tower` for nothing, and inside real proofs such walks nest.
#[test]
fn a_nat_operation_on_a_genuinely_free_operand_is_not_normalized() {
    const DEPTH: usize = 200;
    let succ = |value| {
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "succ"]), vec![]),
            value,
        )
    };
    let tower = (0..DEPTH).fold(Expr::bvar(0).unwrap(), |inner, _| succ(inner));
    let mut entries = nat_literal_family_entries();
    entries.push(definition_entry(
        "tower",
        vec![],
        decoded(&Expr::lam(
            primary_name("n"),
            constant("Nat"),
            tower,
            BinderInfo::Default,
        )),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    ));
    let context = definition_context(entries);
    let tower_x = Expr::app(constant("tower"), Expr::fvar(FVarId(primary_name("x"))));
    let term = decoded(&Expr::app(
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "add"]), Vec::new()),
            tower_x,
        ),
        numeric_literal(3),
    ));
    let result = complete(whnf(&term, &context, WhnfBudget::unlimited()));
    assert!(
        result.steps < DEPTH as u64,
        "a free operand must not be walked for a literal ({} steps)",
        result.steps
    );
}

/// KR-313 at the head of a term being whnf'd offers an open `Nat.add` to
/// literal arithmetic, as the pin's `whnf` offers every form to `reduce_nat`.
/// `x` is let-bound to `5`, so `Nat.add x 3` normalizes both operands to
/// literals and computes `8`. Refusing it because it names a free variable left
/// the application to its definition's unary recursion; that is how
/// `Char.ofOrdinal._proof_3` ran out of 100,000,000 steps.
#[test]
fn an_open_nat_operation_whose_operands_normalize_to_literals_computes() {
    let context = WhnfContext::new(
        vec![FreeBinding::new(
            checker_name("x"),
            decoded(&numeric_literal(5)),
        )],
        Vec::new(),
        constant_environment(Vec::new()),
    );
    let term = decoded(&Expr::app(
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "add"]), Vec::new()),
            Expr::fvar(FVarId(primary_name("x"))),
        ),
        numeric_literal(3),
    ));
    let result = complete(whnf(&term, &context, WhnfBudget::unlimited()));
    assert_eq!(
        result.term.node(result.term.root()),
        Some(&ExprNode::NatLiteral {
            limbs_le: fln_checker::wire::SmallLimbs::one(8)
        }),
        "an open Nat.add whose operands normalize to literals computes"
    );
}
/// `Nat.succ` is offered on the same terms: its let-bound operand normalizes
/// to a literal, so the whole application is the next literal, as the pin's
/// `whnf` produces it.
#[test]
fn a_successor_of_a_let_bound_literal_whnfs_to_a_literal() {
    let context = WhnfContext::new(
        vec![FreeBinding::new(
            checker_name("x"),
            decoded(&numeric_literal(5)),
        )],
        Vec::new(),
        constant_environment(Vec::new()),
    );
    let term = decoded(&Expr::app(
        Expr::const_(Name::from_components(["Nat", "succ"]), Vec::new()),
        Expr::fvar(FVarId(primary_name("x"))),
    ));
    let result = complete(whnf(&term, &context, WhnfBudget::unlimited()));
    assert_eq!(
        result.term.node(result.term.root()),
        Some(&ExprNode::NatLiteral {
            limbs_le: fln_checker::wire::SmallLimbs::one(6)
        }),
    );
}
/// Iota normalizes the major with the pin's full `whnf`, which reduces a Nat
/// operation over let-bound literals: the predecessor of `x + 3`, `x := 5`,
/// is 7.
#[test]
fn a_recursor_major_over_let_bound_literals_reduces_for_iota() {
    let context = WhnfContext::new(
        vec![FreeBinding::new(
            checker_name("x"),
            decoded(&numeric_literal(5)),
        )],
        Vec::new(),
        constant_environment(nat_literal_family_entries()),
    );
    let major = natural_operation(
        "add",
        [Expr::fvar(FVarId(primary_name("x"))), numeric_literal(3)],
    );
    let term = decoded(&nat_predecessor_application(major));
    let result = complete(whnf(&term, &context, WhnfBudget::unlimited()));
    assert_eq!(
        result.term.node(result.term.root()),
        Some(&ExprNode::NatLiteral {
            limbs_le: fln_checker::wire::SmallLimbs::one(7)
        }),
    );
}
#[test]
fn demanded_arithmetic_does_not_bypass_a_foreign_recursor_family() {
    let major = natural_operation("beq", [numeric_literal(7), numeric_literal(7)]);
    let term = decoded(&two_eliminate(
        major,
        numeric_literal(1),
        numeric_literal(2),
    ));
    let result = complete(whnf(
        &term,
        &definition_context(two_family_entries()),
        WhnfBudget::unlimited(),
    ));
    assert!(matches!(
        result.term.node(result.term.root()),
        Some(ExprNode::Apply { .. })
    ));
    assert_ne!(result.term, decoded(&numeric_literal(1)));
    assert_ne!(result.term, decoded(&numeric_literal(2)));
}
#[test]
fn demanded_arithmetic_cancellation_and_budgets_are_recoverable_nonanswers() {
    let context = definition_context(nat_literal_family_entries());
    let term = decoded(&nat_predecessor_application(natural_operation(
        "add",
        [numeric_literal(3), numeric_literal(4)],
    )));
    let complete_result = complete(whnf(&term, &context, WhnfBudget::unlimited()));
    for steps in [0, 20, complete_result.steps.saturating_sub(1)] {
        assert!(matches!(
            whnf(
                &term,
                &context,
                WhnfBudget::new(steps, u64::MAX, TermBudget::unlimited())
            ),
            WhnfOutcome::Inconclusive(_)
        ));
    }
    for cancel_after in [0, 10, 40] {
        let mut count = 0;
        assert!(matches!(
            whnf_with(&term, &context, WhnfBudget::unlimited(), || {
                count += 1;
                count > cancel_after
            }),
            WhnfOutcome::Inconclusive(_)
        ));
    }
    assert_eq!(
        complete(whnf(&term, &context, WhnfBudget::unlimited())).term,
        decoded(&numeric_literal(6))
    );
}
#[test]
fn nested_arithmetic_in_a_demanded_major_uses_heap_frames() {
    std::thread::Builder::new()
        .stack_size(128 * 1024)
        .spawn(|| {
            let mut major = numeric_literal(1);
            for _ in 0..500 {
                major = natural_operation("add", [major, numeric_literal(1)]);
            }
            let result = complete(whnf(
                &decoded(&nat_predecessor_application(major)),
                &definition_context(nat_literal_family_entries()),
                WhnfBudget::unlimited(),
            ));
            assert_eq!(result.term, decoded(&numeric_literal(500)));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn nat_reduction_in_eager_whnf_reduces_ble_and_arithmetic_without_unfolding() {
    let context = definition_context(nat_literal_family_entries());
    let term = decoded(&natural_operation(
        "ble",
        [numeric_literal(55296), numeric_literal(4294967296)],
    ));
    let result = complete(whnf(&term, &context, WhnfBudget::unlimited()));
    assert_eq!(
        result.term.node(result.term.root()),
        Some(&ExprNode::Constant {
            name: checker_qualified(&["Bool", "true"]),
            levels: fln_checker::wire::SmallLevels::new(),
        })
    );
    assert!(
        result.steps < 100,
        "must reduce in O(1) steps without unfolding recursion: took {}",
        result.steps
    );

    let add_term = decoded(&natural_operation(
        "add",
        [numeric_literal(100), numeric_literal(200)],
    ));
    let add_result = complete(whnf(&add_term, &context, WhnfBudget::unlimited()));
    assert_eq!(add_result.term, decoded(&numeric_literal(300)));
    assert!(
        add_result.steps < 100,
        "must reduce addition in O(1) steps: took {}",
        add_result.steps
    );
}

/// `link_0 := link_1`, ..., `link_{n-1} := chain_end`: n delta steps to a stuck
/// constant.
fn delta_chain_context(length: usize) -> WhnfContext {
    definition_context(
        (0..length)
            .map(|index| {
                let next = if index + 1 == length {
                    "chain_end".to_owned()
                } else {
                    format!("link_{}", index + 1)
                };
                definition_entry(
                    format!("link_{index}"),
                    Vec::new(),
                    decoded(&constant(next)),
                    ReducibilityHint::Regular(1),
                    DefinitionSafety::Safe,
                )
            })
            .collect(),
    )
}

fn polled_whnf(term: &WireExpr, context: &WhnfContext, budget: WhnfBudget) -> (WhnfOutcome, u64) {
    let mut polls = 0_u64;
    let outcome = whnf_with(term, context, budget, || {
        polls += 1;
        false
    });
    (outcome, polls)
}

#[test]
fn a_repeated_reduction_is_answered_from_the_context_memo_with_its_charges() {
    let term = decoded(&constant("link_0"));
    let context = delta_chain_context(40);
    let (first, first_polls) = polled_whnf(&term, &context, WhnfBudget::unlimited());
    let first = complete(first);
    assert_eq!(
        output_model(&first),
        Frozen::Constant("chain_end".to_owned())
    );
    assert_eq!(first.delta_reductions, 40);

    // The same answer, charges included, so no caller can tell the difference...
    let (second, second_polls) = polled_whnf(&term, &context, WhnfBudget::unlimited());
    assert_eq!(complete(second), first);
    // ...but without repeating the forty unfoldings.
    assert!(
        second_polls * 10 < first_polls,
        "a repeat polled {second_polls} times against {first_polls} the first time"
    );

    // The memo belongs to the context: a fresh one recomputes.
    let (fresh, fresh_polls) =
        polled_whnf(&term, &delta_chain_context(40), WhnfBudget::unlimited());
    assert_eq!(complete(fresh), first);
    assert_eq!(fresh_polls, first_polls);
}

#[test]
fn a_remembered_reduction_is_replayed_only_under_a_budget_that_completes_it() {
    let term = decoded(&constant("link_0"));
    let context = delta_chain_context(40);
    let full = complete(whnf(&term, &context, WhnfBudget::unlimited()));
    let with_steps = |steps| WhnfBudget {
        max_steps: steps,
        ..WhnfBudget::unlimited()
    };
    let with_reductions = |reductions| WhnfBudget {
        max_reductions: reductions,
        ..WhnfBudget::unlimited()
    };
    for (label, budget, completes) in [
        ("exact steps", with_steps(full.steps), true),
        ("one step short", with_steps(full.steps - 1), false),
        ("exact reductions", with_reductions(full.reductions), true),
        (
            "one reduction short",
            with_reductions(full.reductions - 1),
            false,
        ),
    ] {
        // The context that remembers the result answers exactly as a context that
        // must recompute it: complete where that completes, the same typed stop
        // where it stops.
        let remembered = whnf(&term, &context, budget);
        let recomputed = whnf(&term, &delta_chain_context(40), budget);
        assert_eq!(remembered, recomputed, "{label}");
        assert_eq!(
            matches!(recomputed, WhnfOutcome::Complete(_)),
            completes,
            "{label}: {recomputed:?}"
        );
    }
}

#[test]
fn a_remembered_reduction_is_not_replayed_under_another_materialization_budget() {
    // `wide := f a b c`: the input is one node, the unfolded value seven.
    let value = Expr::app(
        Expr::app(Expr::app(constant("f"), constant("a")), constant("b")),
        constant("c"),
    );
    let wide_context = || {
        definition_context(vec![definition_entry(
            "wide",
            Vec::new(),
            decoded(&value),
            ReducibilityHint::Regular(1),
            DefinitionSafety::Safe,
        )])
    };
    let term = decoded(&constant("wide"));
    let context = wide_context();
    complete(whnf(&term, &context, WhnfBudget::unlimited()));
    // Room to copy the input, not the unfolded value.
    let narrow = WhnfBudget {
        materialization: TermBudget {
            max_arena_nodes: 3,
            ..TermBudget::unlimited()
        },
        ..WhnfBudget::unlimited()
    };
    let remembered = whnf(&term, &context, narrow);
    let recomputed = whnf(&term, &wide_context(), narrow);
    assert!(
        matches!(recomputed, WhnfOutcome::Inconclusive(_)),
        "the narrow budget must stop a recomputation: {recomputed:?}"
    );
    assert_eq!(remembered, recomputed);
}

/// `Box1 (α : Type) | mk (a : α)` with its recursor in the pin's form, the
/// structure `Box1` registered for projections, and the axioms the terms use.
fn box1_context() -> WhnfContext {
    let alpha = FVarId(primary_name("box1_alpha"));
    let motive = FVarId(primary_name("box1_motive"));
    let minor = FVarId(primary_name("box1_minor"));
    let a = FVarId(primary_name("box1_a"));
    let major = FVarId(primary_name("box1_major"));
    let close = |ids: &[(&FVarId, Expr)], mut body: Expr, lambda: bool| {
        for (id, ty) in ids.iter().rev() {
            body = body.abstract_fvar(id, 0).expect("abstract");
            body = if lambda {
                Expr::lam(primary_name("x"), ty.clone(), body, BinderInfo::Default)
            } else {
                Expr::forall_e(primary_name("x"), ty.clone(), body, BinderInfo::Default)
            };
        }
        body
    };
    let ty0 = Expr::sort(Level::one());
    let box1 = |arg: Expr| Expr::app(constant("Box1"), arg);
    let mk = |alpha: Expr, a: Expr| {
        Expr::app(
            Expr::app(
                Expr::const_(Name::from_components(["Box1", "mk"]), vec![]),
                alpha,
            ),
            a,
        )
    };
    let u = Level::param(primary_name("u"));
    let motive_type = close(
        &[(&major, box1(Expr::fvar(alpha.clone())))],
        Expr::sort(u),
        false,
    );
    let minor_type = close(
        &[(&a, Expr::fvar(alpha.clone()))],
        Expr::app(
            Expr::fvar(motive.clone()),
            mk(Expr::fvar(alpha.clone()), Expr::fvar(a.clone())),
        ),
        false,
    );
    let rec_type = close(
        &[
            (&alpha, ty0.clone()),
            (&motive, motive_type.clone()),
            (&minor, minor_type.clone()),
            (&major, box1(Expr::fvar(alpha.clone()))),
        ],
        Expr::app(Expr::fvar(motive.clone()), Expr::fvar(major.clone())),
        false,
    );
    let rule = close(
        &[
            (&alpha, ty0.clone()),
            (&motive, motive_type),
            (&minor, minor_type),
            (&a, Expr::fvar(alpha.clone())),
        ],
        Expr::app(Expr::fvar(minor.clone()), Expr::fvar(a.clone())),
        true,
    );
    let entries = vec![
        header_entry("A", ConstantKind::Axiom, ConstantSafety::Safe),
        header_entry("f", ConstantKind::Axiom, ConstantSafety::Safe),
        header_entry("M", ConstantKind::Axiom, ConstantSafety::Safe),
        ConstantEntry::new(
            checker_name("Box1"),
            ConstantDeclaration::inductive(
                vec![],
                decoded(&close(&[(&alpha, ty0.clone())], ty0.clone(), false)),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    1,
                    0,
                    vec![checker_name("Box1")],
                    vec![checker_qualified(&["Box1", "mk"])],
                    0,
                    false,
                    false,
                ),
            ),
        ),
        ConstantEntry::new(
            checker_qualified(&["Box1", "mk"]),
            ConstantDeclaration::constructor(
                vec![],
                decoded(&close(
                    &[(&alpha, ty0.clone()), (&a, Expr::fvar(alpha.clone()))],
                    box1(Expr::fvar(alpha.clone())),
                    false,
                )),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(checker_name("Box1"), 0, 1, 1),
            ),
        ),
        ConstantEntry::new(
            checker_qualified(&["Box1", "rec"]),
            ConstantDeclaration::recursor(
                vec![checker_name("u")],
                decoded(&rec_type),
                ConstantSafety::Safe,
                RecursorDeclaration::new(
                    vec![checker_name("Box1")],
                    1,
                    0,
                    1,
                    1,
                    vec![RecursorRule::new(
                        checker_qualified(&["Box1", "mk"]),
                        1,
                        decoded(&rule),
                    )],
                    false,
                ),
            ),
        ),
    ];
    WhnfContext::new(
        Vec::new(),
        vec![ProjectionRule::new(
            checker_name("Box1"),
            checker_qualified(&["Box1", "mk"]),
            1,
        )],
        constant_environment(entries),
    )
}

/// `fun (a : A) => f (f (… (f a)))`, `depth` applications deep.
fn wide_minor(depth: usize) -> Expr {
    let mut body = Expr::bvar(0).expect("packs");
    for _ in 0..depth {
        body = Expr::app(constant("f"), body);
    }
    Expr::lam(primary_name("a"), constant("A"), body, BinderInfo::Default)
}

fn polls(term: &Expr, context: &WhnfContext) -> u64 {
    let mut polls = 0_u64;
    let outcome = whnf_with(&decoded(term), context, WhnfBudget::unlimited(), || {
        polls += 1;
        false
    });
    complete(outcome);
    polls
}

/// A structure recursor with a stuck major rebuilds the major from projections,
/// and needs the major's type, which mentions only the parameters. The motive
/// and minor premise are substituted into that type only to renumber it. A
/// large minor is copied once as part of the input and once by its own beta
/// step, so it must cost less than twice that step. Measured: 1.75 times with
/// the premises it does not mention left uncopied, 2.25 times without.
#[test]
fn a_structure_major_does_not_copy_the_premises_its_type_does_not_mention() {
    let context = box1_context();
    let major = Expr::fvar(FVarId(primary_name("stuck_major")));
    let recursor = |minor: Expr| {
        let head = Expr::const_(Name::from_components(["Box1", "rec"]), vec![Level::one()]);
        [constant("A"), constant("M"), minor, major.clone()]
            .into_iter()
            .fold(head, Expr::app)
    };
    let beta = |minor: Expr| Expr::app(minor, Expr::proj(primary_name("Box1"), 0, major.clone()));
    let (small, large) = (wide_minor(1), wide_minor(4000));
    let recursor_extra =
        polls(&recursor(large.clone()), &context) - polls(&recursor(small.clone()), &context);
    let beta_extra = polls(&beta(large), &context) - polls(&beta(small), &context);
    assert!(
        beta_extra > 1000,
        "the large minor must be large enough to measure ({beta_extra} polls)"
    );
    assert!(
        recursor_extra < beta_extra * 2,
        "the recursor spent {recursor_extra} polls on a large minor, its beta step {beta_extra}"
    );
}

/// `P (fun z => kid z)` against `P (fun z => z)`, `kid` a regular definition of
/// the identity, and optionally `P (fun z => other)`.
fn k_endpoints_under_a_binder() -> (WhnfContext, Expr, Expr, Expr) {
    let mut entries = eqs_family_entries();
    entries.push(definition_entry(
        "kid",
        Vec::new(),
        decoded(&Expr::lam(
            primary_name("x"),
            constant("A"),
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        )),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    ));
    let under = |body: Expr| {
        Expr::app(
            constant("P"),
            Expr::lam(primary_name("z"), constant("A"), body, BinderInfo::Default),
        )
    };
    (
        definition_context(entries),
        under(Expr::app(constant("kid"), Expr::bvar(0).unwrap())),
        under(Expr::bvar(0).unwrap()),
        under(constant("other")),
    )
}

/// The KR-317 gate falls back to the checker's conversion when its structural
/// comparison cannot tell, as the pin gates K on full `is_def_eq`. These
/// endpoints are equal only by unfolding `kid` under a binder, which the
/// structural comparison deliberately does not do. Without the fallback, the
/// cast stays stuck and a caller normalizes its proof instead: that is how
/// `blastExtractAndExtend.go._unary.eq_def` (Operations.Cpop) spent its whole
/// budget on a cast along `w * (idx + 1) = w * idx + w`. Distinct endpoints
/// still leave the cast stuck.
#[test]
fn k_gate_falls_back_to_conversion_when_the_structural_comparison_cannot_tell() {
    let (context, unfolding, identity, other) = k_endpoints_under_a_binder();
    let WhnfOutcome::Complete(result) = whnf(
        &decoded(&k_application(constant("A"), unfolding.clone(), identity)),
        &context,
        WhnfBudget::unlimited(),
    ) else {
        panic!("the K gate must complete");
    };
    assert_eq!(
        root_constant_name(&result.term),
        Some(&checker_name("KTestMinor")),
        "endpoints equal by conversion must pass the K gate"
    );
    let WhnfOutcome::Complete(result) = whnf(
        &decoded(&k_application(constant("A"), unfolding, other)),
        &context,
        WhnfBudget::unlimited(),
    ) else {
        panic!("distinct endpoints must remain a completed stuck expression");
    };
    assert!(
        matches!(
            result.term.node(result.term.root()),
            Some(ExprNode::Apply { .. })
        ),
        "distinct endpoints must leave the cast stuck"
    );
}

/// The KR-317 gate's conversion outcome is remembered for the context: a second
/// cast whose gate compares the same two types reads it instead of converting
/// again. The casts differ only in their evidence, so neither is the other's
/// whole-term memo entry. Both use the same conversion and materialization
/// budgets. The hit saves actual work (callback polls) while replaying the
/// conversion's step and reduction charges. In Cpop, 240 misses were 32 pairs.
#[test]
fn a_k_gate_conversion_is_not_repeated_for_the_same_pair() {
    let (context, unfolding, identity, _) = k_endpoints_under_a_binder();
    let cast = |evidence: &str| {
        [
            constant("A"),
            unfolding.clone(),
            constant("KTestMotive"),
            constant("KTestMinor"),
            identity.clone(),
            Expr::fvar(FVarId(primary_name(evidence))),
        ]
        .into_iter()
        .fold(
            Expr::const_(Name::from_components(["EqS", "rec"]), vec![Level::one()]),
            Expr::app,
        )
    };
    let mut work = Vec::new();
    for evidence in ["firstEvidence", "secondEvidence"] {
        let (outcome, polls) =
            polled_whnf(&decoded(&cast(evidence)), &context, WhnfBudget::unlimited());
        let WhnfOutcome::Complete(result) = outcome else {
            panic!("the K gate must complete");
        };
        assert_eq!(
            root_constant_name(&result.term),
            Some(&checker_name("KTestMinor"))
        );
        work.push((result.steps, result.reductions, polls));
    }
    assert_eq!(
        (work[1].0, work[1].1),
        (work[0].0, work[0].1),
        "a cached gate preserves charged work"
    );
    assert!(
        work[1].2 < work[0].2,
        "the second cast repeated the gate's conversion: {work:?}"
    );
}

fn nat(value: u64) -> Expr {
    use fln_core::expr::{Literal, NatLit};
    Expr::lit(Literal::Nat(NatLit::from_u64(value)))
}

fn nat_operation(operation: &str, left: Expr, right: Expr) -> Expr {
    Expr::app(
        Expr::app(
            Expr::const_(Name::from_components(["Nat", operation]), vec![]),
            left,
        ),
        right,
    )
}

fn nat_lambda(name: &str, body: Expr) -> Expr {
    Expr::lam(
        primary_name(name),
        constant("Nat"),
        body,
        BinderInfo::Default,
    )
}

/// `step0 b := step1 b`, ..., `step{depth-1} b := b`: `step0 x` unfolds `depth`
/// definitions to reach `x`.
fn unfolding_chain(depth: usize) -> Vec<ConstantEntry> {
    (0..depth)
        .map(|index| {
            let body = if index + 1 == depth {
                Expr::bvar(0).unwrap()
            } else {
                Expr::app(
                    constant(format!("step{}", index + 1)),
                    Expr::bvar(0).unwrap(),
                )
            };
            definition_entry(
                format!("step{index}"),
                vec![],
                decoded(&nat_lambda("b", body)),
                ReducibilityHint::Regular(1),
                DefinitionSafety::Safe,
            )
        })
        .collect()
}

fn natural(result: &WhnfResult) -> Option<u64> {
    match result.term.node(result.term.root()) {
        Some(ExprNode::NatLiteral { limbs_le }) => match limbs_le.as_slice() {
            [] => Some(0),
            [value] => Some(*value),
            _ => None,
        },
        _ => None,
    }
}

/// `(fun x => x + x) (step0 5)`: both operands are the one argument, whose
/// evaluation unfolds the whole chain. Evaluated once and shared, as the pin
/// shares it through its whnf cache, the chain unfolds once.
#[test]
fn a_bound_argument_is_evaluated_once_for_all_its_occurrences() {
    const DEPTH: usize = 60;
    let context = definition_context(unfolding_chain(DEPTH));
    let doubled = nat_lambda(
        "x",
        nat_operation("add", Expr::bvar(0).unwrap(), Expr::bvar(0).unwrap()),
    );
    let term = Expr::app(doubled, Expr::app(constant("step0"), nat(5)));
    let result = complete(whnf(&decoded(&term), &context, WhnfBudget::unlimited()));
    assert_eq!(natural(&result), Some(10));
    assert!(
        result.delta_reductions < DEPTH as u64 + 8,
        "{} delta reductions: the shared argument was evaluated for each occurrence",
        result.delta_reductions
    );
}

/// `twice x := use x + use x` with `use b := (step0 b).succ`. The two calls of
/// `use` are different terms; inside each, `step0 b` is the same node of the
/// same unfolded body with the same `b`, so its evaluation is shared across
/// the calls, as the pin's whnf cache finds it structurally.
#[test]
fn equal_subterms_of_separate_unfoldings_share_one_evaluation() {
    const DEPTH: usize = 60;
    let mut entries = unfolding_chain(DEPTH);
    let succ = |value| {
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "succ"]), vec![]),
            value,
        )
    };
    entries.push(definition_entry(
        "use",
        vec![],
        decoded(&nat_lambda(
            "b",
            succ(Expr::app(constant("step0"), Expr::bvar(0).unwrap())),
        )),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    ));
    let call = |argument| Expr::app(constant("use"), argument);
    entries.push(definition_entry(
        "twice",
        vec![],
        decoded(&nat_lambda(
            "x",
            nat_operation(
                "add",
                call(Expr::bvar(0).unwrap()),
                call(Expr::bvar(0).unwrap()),
            ),
        )),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    ));
    let context = definition_context(entries);
    let term = Expr::app(constant("twice"), nat(5));
    let result = complete(whnf(&decoded(&term), &context, WhnfBudget::unlimited()));
    assert_eq!(natural(&result), Some(12));
    assert!(
        result.delta_reductions < DEPTH as u64 + 12,
        "{} delta reductions: the second call evaluated `step0 b` again",
        result.delta_reductions
    );
}

/// The same body node under different arguments denotes different terms, and
/// is never shared: `use 2 + use 3` is `3 + 4`.
#[test]
fn one_body_under_different_arguments_is_not_shared() {
    let mut entries = unfolding_chain(3);
    let succ = |value| {
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "succ"]), vec![]),
            value,
        )
    };
    entries.push(definition_entry(
        "use",
        vec![],
        decoded(&nat_lambda(
            "b",
            succ(Expr::app(constant("step0"), Expr::bvar(0).unwrap())),
        )),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    ));
    let context = definition_context(entries);
    let call = |value| Expr::app(constant("use"), nat(value));
    let term = nat_operation("add", call(2), call(3));
    let result = complete(whnf(&decoded(&term), &context, WhnfBudget::unlimited()));
    assert_eq!(natural(&result), Some(7));
}

/// A loose variable of the input that a beta step binds under a new binder is
/// lifted over it: `(fun x => fun y => x) #0` is `fun y => #1`.
#[test]
fn a_bound_value_with_a_loose_variable_is_lifted_under_binders() {
    let constant_function = Expr::lam(
        primary_name("x"),
        constant("A"),
        Expr::lam(
            primary_name("y"),
            constant("A"),
            Expr::bvar(1).unwrap(),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let term = Expr::app(constant_function, Expr::bvar(0).unwrap());
    let result = complete(whnf(
        &decoded(&term),
        &WhnfContext::default(),
        WhnfBudget::unlimited(),
    ));
    let expected = decoded(&Expr::lam(
        primary_name("y"),
        constant("A"),
        Expr::bvar(1).unwrap(),
        BinderInfo::Default,
    ));
    assert_eq!(
        frozen(&result.term, result.term.root()),
        frozen(&expected, expected.root())
    );
}

/// One run instantiates one definition at two universe levels, and each use
/// sees its own: instantiations are shared per universe values
/// (`Reducer::instantiated`), never per definition alone. The major
/// `poly.{1,0} Two.ff Prop` unfolds `poly` at `u := 1`; the selected minor
/// `poly.{0,1}` then unfolds it at `u := 0`.
#[test]
fn one_definition_instantiated_at_two_levels_in_one_run_keeps_each_level() {
    let two = || constant("Two");
    let with_level = |level: Level| {
        Expr::lam(
            primary_name("x"),
            two(),
            Expr::lam(
                primary_name("y"),
                Expr::sort(level),
                Expr::bvar(1).unwrap(),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        )
    };
    let mut entries = two_family_entries();
    entries.push(definition_entry(
        "poly",
        vec![checker_name("u"), checker_name("v")],
        decoded(&with_level(Level::param(primary_name("u")))),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    ));
    let context = definition_context(entries);
    let poly = |u: Level, v: Level| Expr::const_(primary_name("poly"), vec![u, v]);
    let ff = Expr::const_(Name::from_components(["Two", "ff"]), vec![]);
    let major = Expr::app(
        Expr::app(poly(Level::one(), Level::zero()), ff),
        Expr::sort(Level::zero()),
    );
    let minor = poly(Level::zero(), Level::one());
    let term = two_eliminate(major, minor.clone(), minor);
    let result = complete(whnf(&decoded(&term), &context, WhnfBudget::unlimited()));
    let term = &result.term;
    let Some(ExprNode::Lambda { body, .. }) = term.node(term.root()) else {
        panic!("the selected minor did not reduce to its lambda: {term:?}");
    };
    let Some(ExprNode::Lambda { binder_type, .. }) = term.node(*body) else {
        panic!("the minor's second binder is missing: {term:?}");
    };
    let Some(ExprNode::Sort { level }) = term.node(*binder_type) else {
        panic!("the second binder's type is not a sort: {term:?}");
    };
    assert!(
        matches!(term.level(*level), Some(LevelNode::Zero)),
        "the minor `poly.{{0,1}}` was read with the major's `u := 1`: {:?}",
        term.level(*level)
    );
}

/// An operation whose operand is not a natural declines once and then takes
/// the unfolding path, as the pin's `whnf` does when `reduce_nat` returns
/// none; it is never offered the same arguments again. With no definition of
/// `Nat.add` to unfold, `Nat.add Opaque 1` is stuck, at once.
#[test]
fn a_declined_operation_is_not_offered_again() {
    let context = definition_context(vec![header_entry(
        "Opaque",
        ConstantKind::Axiom,
        ConstantSafety::Safe,
    )]);
    let term = nat_operation("add", constant("Opaque"), nat(1));
    let budget = WhnfBudget::new(200, 200, TermBudget::unlimited());
    let result = complete(whnf(&decoded(&term), &context, budget));
    assert_eq!(
        frozen(&result.term, result.term.root()),
        frozen(&decoded(&term), decoded(&term).root())
    );
}

/// A shared function position is reduced within its application, never on its
/// own, and its shared evaluation never records an application's result:
/// `(fun f => f 7 2 + f 9 4) Nat.mod` offers `Nat.mod 7 2` and `Nat.mod 9 4` to
/// the arithmetic before any unfolding, as at the pin. Here `Nat.mod` is defined
/// to return 999, so evaluating the function position alone, which unfolds it,
/// is visible; and recording `f 7 2` as `f` would answer the second use wrongly.
#[test]
fn a_shared_function_position_is_reduced_within_its_application() {
    let context = definition_context(vec![ConstantEntry::new(
        checker_qualified(&["Nat", "mod"]),
        ConstantDeclaration::definition(
            vec![],
            decoded(&Expr::sort(Level::zero())),
            ConstantSafety::Safe,
            DefinitionBody::new(
                decoded(&nat_lambda("a", nat_lambda("b", nat(999)))),
                ReducibilityHint::Regular(1),
                DefinitionSafety::Safe,
                Vec::new(),
            ),
        ),
    )]);
    let call = |left, right| Expr::app(Expr::app(Expr::bvar(0).unwrap(), nat(left)), nat(right));
    let apply = Expr::lam(
        primary_name("f"),
        constant("F"),
        nat_operation("add", call(7, 2), call(9, 4)),
        BinderInfo::Default,
    );
    let modulo = Expr::const_(Name::from_components(["Nat", "mod"]), vec![]);
    let term = Expr::app(apply, modulo);
    let result = complete(whnf(&decoded(&term), &context, WhnfBudget::unlimited()));
    assert_eq!(natural(&result), Some(2));
}

/// The KR-317 gate normalizes each side of its structural comparison with
/// bounded work (`K_GATE_NORMALIZATION_WORK`): running out is a gate miss that
/// falls through to the gate's lazy conversion, never a stop of the reduction
/// that asked. `loop x` never reaches a weak head normal form, and
/// `(fun y => y) (loop x)` is conversion-equal to it after one beta step, as
/// the pin's `is_def_eq` sees; so the gate passes and the recursor fires.
#[test]
fn a_k_gate_side_that_runs_away_falls_through_to_the_conversion() {
    let mut entries = eqs_family_entries();
    entries.push(definition_entry(
        "loop",
        vec![],
        decoded(&Expr::lam(
            primary_name("x"),
            constant("A"),
            Expr::app(constant("loop"), Expr::bvar(0).unwrap()),
            BinderInfo::Default,
        )),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    ));
    let context = definition_context(entries);
    let spin = Expr::app(constant("loop"), Expr::fvar(FVarId(primary_name("pointX"))));
    let identity = Expr::lam(
        primary_name("y"),
        constant("A"),
        Expr::bvar(0).unwrap(),
        BinderInfo::Default,
    );
    let call = decoded(&k_application(
        constant("A"),
        spin.clone(),
        Expr::app(identity, spin),
    ));
    let budget = WhnfBudget::new(20_000_000, 20_000_000, TermBudget::unlimited());
    let result = complete(whnf(&call, &context, budget));
    assert_eq!(
        root_constant_name(&result.term),
        Some(&checker_name("KTestMinor"))
    );
}

/// A weak head normal form that changes nothing is its input, not a copy rebuilt
/// from it (bead `fln-checker-associator-time-y8wc`). A stuck application is copied
/// once, on the way in. Rebuilding its spine and copying that out again, as every
/// such result once was, trebled the work: on `TensorProduct.rightComm_def` three
/// quarters of all weak head normalizations changed nothing.
#[test]
fn a_weak_head_normal_form_that_changes_nothing_is_not_rebuilt() {
    const DEPTH: usize = 4_000;
    let free = |label: &str| Expr::fvar(FVarId(primary_name(label)));
    let tower = (0..DEPTH).fold(free("x"), |inner, _| Expr::app(free("g"), inner));
    let stuck = decoded(&Expr::app(Expr::app(free("f"), tower.clone()), tower));
    let (outcome, polls) = polled_whnf(&stuck, &WhnfContext::default(), WhnfBudget::unlimited());
    let result = complete(outcome);
    let nodes = u64::try_from(stuck.nodes().len()).expect("small");
    assert_eq!(result.term.nodes().len(), stuck.nodes().len());
    assert_eq!(result.reductions, 0);
    // Measured on 16,005 nodes: one copy polls twice per node, 32,018 in all;
    // rebuilding as well polled 96,038. The bound sits between the two.
    assert!(
        polls < 4 * nodes,
        "{polls} polls for a {nodes}-node term that did not change: it was rebuilt"
    );
    // The rebuild's steps are still charged, so callers' budgets see no change:
    // 8 with or without the rebuild.
    assert_eq!(result.steps, 8);
}

/// The same for a projection of a stuck structure: the projection node is reused,
/// not rebuilt around a rebuilt structure (bead `fln-checker-associator-time-y8wc`).
#[test]
fn a_projection_of_a_stuck_structure_is_not_rebuilt() {
    const DEPTH: usize = 4_000;
    let free = |label: &str| Expr::fvar(FVarId(primary_name(label)));
    let tower = (0..DEPTH).fold(free("x"), |inner, _| Expr::app(free("g"), inner));
    let structure = Expr::app(free("f"), tower);
    let stuck = decoded(&Expr::proj(
        primary_name("GeneratedStructure"),
        0,
        structure,
    ));
    let (outcome, polls) = polled_whnf(&stuck, &projection_context(2), WhnfBudget::unlimited());
    let result = complete(outcome);
    let nodes = u64::try_from(stuck.nodes().len()).expect("small");
    assert_eq!(result.term.nodes().len(), stuck.nodes().len());
    assert_eq!(result.reductions, 0);
    // Measured on 8,004 nodes: 24,021 polls; rebuilding the projection and its
    // structure, then copying it out, polled 72,044.
    assert!(
        polls < 6 * nodes,
        "{polls} polls for a {nodes}-node projection that did not change: it was rebuilt"
    );
    // Steps as the rebuild charged them: 8,013 either way.
    assert_eq!(result.steps, 8_013);
}

fn dotted_name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |name, part| Name::str(name, *part))
}

/// `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`, registered with their kinds and
/// universe arities. WHNF's quotient rule (KR-955) reads nothing else of them, so
/// their types are placeholders.
fn quotient_context() -> WhnfContext {
    let entry = |suffix: Option<&str>, kind: QuotientKind, arity: usize| {
        let name = dotted_name(&[&["Quot"][..], suffix.as_slice()].concat());
        let name = match decode_name(&name.to_canonical_bytes(), DecodeBudget::unlimited()) {
            DecodeOutcome::Complete(Ok(value)) => value,
            other => panic!("primary-produced name did not decode: {other:?}"),
        };
        let levels = ["u", "v"][..arity]
            .iter()
            .map(|u| checker_name(*u))
            .collect();
        ConstantEntry::new(
            name,
            ConstantDeclaration::quotient(levels, decoded(&Expr::sort(Level::zero())), kind),
        )
    };
    definition_context(vec![
        entry(None, QuotientKind::Type, 1),
        entry(Some("mk"), QuotientKind::Constructor, 1),
        entry(Some("lift"), QuotientKind::Lift, 2),
        entry(Some("ind"), QuotientKind::Induction, 1),
    ])
}

fn quotient_free(label: &str) -> Expr {
    Expr::fvar(FVarId(primary_name(label)))
}

/// `@Quot.lift.{u, v} α r β f h major`.
fn quot_lift(major: Expr) -> Expr {
    let levels = vec![
        Level::param(primary_name("u")),
        Level::param(primary_name("v")),
    ];
    let head = Expr::const_(dotted_name(&["Quot", "lift"]), levels);
    let applied = ["α", "r", "β", "f", "h"]
        .into_iter()
        .fold(head, |function, label| {
            Expr::app(function, quotient_free(label))
        });
    Expr::app(applied, major)
}

/// `@Quot.mk.{u} α r value`.
fn quot_mk(value: Expr) -> Expr {
    let head = Expr::const_(
        dotted_name(&["Quot", "mk"]),
        vec![Level::param(primary_name("u"))],
    );
    let applied = Expr::app(Expr::app(head, quotient_free("α")), quotient_free("r"));
    Expr::app(applied, value)
}

/// A stuck quotient eliminator whose major did not change is the input: neither
/// the major nor the application around it is rebuilt (bead
/// `fln-checker-associator-time-y8wc`, comment 3156). Rebuilt, each stuck
/// `Quot.lift` over a free tensor was copied twice, 224.7 s of the checker's
/// time on `LinearMap.rTensor_tensor`.
#[test]
fn a_stuck_quotient_eliminator_with_an_unchanged_major_is_not_rebuilt() {
    const DEPTH: usize = 4_000;
    let tower = (0..DEPTH).fold(quotient_free("x"), |inner, _| {
        Expr::app(quotient_free("g"), inner)
    });
    let stuck = decoded(&quot_lift(tower));
    let (outcome, polls) = polled_whnf(&stuck, &quotient_context(), WhnfBudget::unlimited());
    let result = complete(outcome);
    let nodes = u64::try_from(stuck.nodes().len()).expect("small");
    assert_eq!(
        result.term, stuck,
        "nothing reduces, so the result is the input"
    );
    assert_eq!(result.reductions, 0);
    assert!(
        polls < 6 * nodes,
        "{polls} polls for a {nodes}-node quotient eliminator that did not change: it was \
         rebuilt"
    );
    // Measured on 8,013 nodes: 24,054 polls; rebuilding the major and then the
    // whole application polled 72,116. Steps as the rebuild charged them, so no
    // caller's budget sees a change: 8,024 either way.
    assert_eq!(result.steps, 8_024);
}

/// The controls: a major that changed still goes through the rebuild, so a
/// `Quot.mk` it exposes still fires the quotient rule, and progress inside a
/// major that stays stuck is still kept.
#[test]
fn a_quotient_eliminator_whose_major_changed_still_reduces_or_keeps_its_progress() {
    let identity = Expr::lam(
        primary_name("y"),
        quotient_free("α"),
        Expr::bvar(0).expect("packs"),
        BinderInfo::Default,
    );
    let applied_f = |argument: Expr| Expr::app(quotient_free("f"), argument);

    // A literal `Quot.mk` major reduces, as it always did.
    let direct = decoded(&quot_lift(quot_mk(quotient_free("a"))));
    let result = complete(whnf(&direct, &quotient_context(), WhnfBudget::unlimited()));
    assert_eq!(result.term, decoded(&applied_f(quotient_free("a"))));

    // A major that only beta-reduces to `Quot.mk` changed, and still reduces.
    let hidden = decoded(&quot_lift(Expr::app(
        identity.clone(),
        quot_mk(quotient_free("a")),
    )));
    let result = complete(whnf(&hidden, &quotient_context(), WhnfBudget::unlimited()));
    assert_eq!(result.term, decoded(&applied_f(quotient_free("a"))));

    // A major that changed but stays stuck keeps its reduced form.
    let progressed = decoded(&quot_lift(Expr::app(identity, quotient_free("q"))));
    let result = complete(whnf(
        &progressed,
        &quotient_context(),
        WhnfBudget::unlimited(),
    ));
    assert_eq!(result.term, decoded(&quot_lift(quotient_free("q"))));
}

/// Conversion hands a term it produced back to WHNF as the module's own copy,
/// so normalizing it again skips the input copy (bead
/// `fln-checker-associator-time-y8wc`, comment 3170). `(fun y => y) (k tower)`
/// against `tower`, with `k := fun t => t`: the first pass beta-reduces the
/// left side to `k tower`, and the next normalizes that result again, once
/// without delta and once to unfold `k`, before the sides compare equal.
#[test]
fn conversion_normalizes_its_own_results_without_copying_them_again() {
    const DEPTH: usize = 2_000;
    let free = |label: &str| Expr::fvar(FVarId(primary_name(label)));
    let tower = (0..DEPTH).fold(free("x"), |inner, _| Expr::app(free("g"), inner));
    let lambda = |name: &str| {
        Expr::lam(
            primary_name(name),
            free("A"),
            Expr::bvar(0).expect("packs"),
            BinderInfo::Default,
        )
    };
    let context = definition_context(vec![definition_entry(
        "k",
        Vec::new(),
        decoded(&lambda("t")),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    )]);
    let left = decoded(&Expr::app(
        lambda("y"),
        Expr::app(constant("k"), tower.clone()),
    ));
    let right = decoded(&tower);
    let mut polls = 0_u64;
    let outcome = def_eq_with(&left, &right, &context, DefEqBudget::unlimited(), || {
        polls += 1;
        false
    });
    assert!(matches!(outcome, DefEqOutcome::Equal(_)), "{outcome:?}");
    // Measured: 72,119 polls; copying the retained result again before each of
    // its two normalizations polled 88,131.
    assert!(
        polls < 80_000,
        "{polls} polls: conversion copied a result it had already copied"
    );
}
