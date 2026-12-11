//! Hand-built recursor fixtures; neither source nor primary inductive generator.
#![forbid(unsafe_code)]
use super::*;
#[path = "../support/safety.rs"]
mod safety;
use fln_checker::admit::{InductiveRejection, InductiveVerdict};
use fln_core::expr::FVarId;
#[derive(Clone)]
struct B {
    id: FVarId,
    ty: Expr,
}
impl B {
    fn new(label: &str, ty: Expr) -> Self {
        Self {
            id: FVarId(primary_name(label)),
            ty,
        }
    }
    fn e(&self) -> Expr {
        Expr::fvar(self.id.clone())
    }
}
fn close(bs: &[B], mut body: Expr, lambda: bool) -> Expr {
    for b in bs.iter().rev() {
        body = body.abstract_fvar(&b.id, 0).unwrap();
        body = if lambda {
            Expr::lam(b.id.0.clone(), b.ty.clone(), body, BinderInfo::Default)
        } else {
            Expr::forall_e(b.id.0.clone(), b.ty.clone(), body, BinderInfo::Default)
        };
    }
    body
}
fn app(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}
fn constant(name: &str, levels: Vec<Level>) -> Expr {
    Expr::const_(Name::from_components(name.split('.')), levels)
}
#[derive(Clone, Copy)]
enum Mutation {
    None,
    SwapChildrenArguments,
    MissingLambda,
    FalseReflexive,
    FalseRecursive,
    WrongMinor,
    WrongUniverse,
    Negative,
    NegativeOnly,
}
#[derive(Clone, Copy, Debug)]
enum FieldForm {
    Direct,
    ReducedDirect,
    Written,
    ReducedCodomain,
    ReducedTelescope,
    ReducedInnerTelescope,
}
fn beta_type(type_: Expr) -> Expr {
    Expr::app(
        Expr::lam(
            primary_name("type_alias"),
            Expr::sort(Level::one()),
            Expr::bvar(0).unwrap(),
            BinderInfo::Default,
        ),
        type_,
    )
}
fn fixture(mutation: Mutation) -> Vec<ConstantEntry> {
    fixture_with_field(mutation, FieldForm::Written)
}
fn fixture_with_field(mutation: Mutation, form: FieldForm) -> Vec<ConstantEntry> {
    let a = B::new("A", Expr::sort(Level::one()));
    let family = app(constant("Higher", vec![]), [a.e()]);
    let leaf_value = B::new("value", a.e());
    let first = B::new(
        "x",
        if matches!(mutation, Mutation::Negative | Mutation::NegativeOnly) {
            family.clone()
        } else {
            a.e()
        },
    );
    let second = B::new("y", a.e());
    let seed = B::new("seed", a.e());
    let child_result = if matches!(mutation, Mutation::NegativeOnly) {
        a.e()
    } else {
        family.clone()
    };
    let arguments = if matches!(form, FieldForm::Direct | FieldForm::ReducedDirect) {
        Vec::new()
    } else {
        vec![first.clone(), second.clone()]
    };
    // Only the written constructor field changes. The argument locals and the
    // independently written induction hypothesis/recursive call stay the same.
    let child_type = match form {
        FieldForm::Direct => child_result,
        FieldForm::ReducedDirect => beta_type(child_result),
        FieldForm::Written => close(&arguments, child_result, false),
        FieldForm::ReducedCodomain => close(&arguments, beta_type(child_result), false),
        FieldForm::ReducedTelescope => beta_type(close(&arguments, child_result, false)),
        FieldForm::ReducedInnerTelescope => close(
            std::slice::from_ref(&first),
            beta_type(close(std::slice::from_ref(&second), child_result, false)),
            false,
        ),
    };
    let children = B::new("children", child_type);
    let major = B::new("major", family.clone());
    let motive = B::new(
        "motive",
        close(
            std::slice::from_ref(&major),
            Expr::sort(Level::param(primary_name("u"))),
            false,
        ),
    );
    let leaf = app(constant("Higher.leaf", vec![]), [a.e(), leaf_value.e()]);
    let fork = app(
        constant("Higher.fork", vec![]),
        [a.e(), seed.e(), children.e()],
    );
    let child = app(children.e(), arguments.iter().map(B::e));
    let ih = B::new(
        "ih",
        close(&arguments, app(motive.e(), [child.clone()]), false),
    );
    let m0 = B::new(
        "leaf",
        close(
            std::slice::from_ref(&leaf_value),
            app(motive.e(), [leaf]),
            false,
        ),
    );
    let m1 = B::new(
        "fork",
        close(
            &if matches!(mutation, Mutation::NegativeOnly) {
                vec![seed.clone(), children.clone()]
            } else {
                vec![seed.clone(), children.clone(), ih.clone()]
            },
            app(motive.e(), [fork]),
            false,
        ),
    );
    let binders = [a.clone(), motive.clone(), m0.clone(), m1.clone()];
    let mut sig = binders.to_vec();
    sig.push(major.clone());
    let rec_type = close(&sig, app(motive.e(), [major.e()]), false);
    let mut leaf_binders = binders.to_vec();
    leaf_binders.push(leaf_value.clone());
    let mut fork_binders = binders.to_vec();
    fork_binders.extend([seed.clone(), children.clone()]);
    let mut child_arguments: Vec<_> = arguments.iter().map(B::e).collect();
    if matches!(mutation, Mutation::SwapChildrenArguments) {
        child_arguments.reverse();
    }
    let child_call = app(children.e(), child_arguments);
    let recursive = app(
        constant(
            "Higher.rec",
            vec![if matches!(mutation, Mutation::WrongUniverse) {
                Level::one()
            } else {
                Level::param(primary_name("u"))
            }],
        ),
        [a.e(), motive.e(), m0.e(), m1.e(), child_call],
    );
    let ih_value = if matches!(mutation, Mutation::MissingLambda) {
        recursive
    } else {
        close(&arguments, recursive, true)
    };
    let rhs = if matches!(mutation, Mutation::WrongMinor) {
        app(m0.e(), [seed.e()])
    } else if matches!(mutation, Mutation::NegativeOnly) {
        app(m1.e(), [seed.e(), children.e()])
    } else {
        app(m1.e(), [seed.e(), children.e(), ih_value])
    };
    vec![
        ConstantEntry::new(
            checker_name("Higher"),
            ConstantDeclaration::inductive(
                vec![],
                decoded(&close(
                    std::slice::from_ref(&a),
                    Expr::sort(Level::one()),
                    false,
                )),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    1,
                    0,
                    vec![checker_name("Higher")],
                    vec![
                        checker_qualified(&["Higher", "leaf"]),
                        checker_qualified(&["Higher", "fork"]),
                    ],
                    0,
                    !matches!(mutation, Mutation::FalseRecursive),
                    // Lean computes this metadata from the written field;
                    // induction hypotheses use its reduced telescope instead.
                    !matches!(
                        form,
                        FieldForm::Direct | FieldForm::ReducedDirect | FieldForm::ReducedTelescope
                    ) ^ matches!(mutation, Mutation::FalseReflexive),
                ),
            ),
        ),
        ConstantEntry::new(
            checker_qualified(&["Higher", "leaf"]),
            ConstantDeclaration::constructor(
                vec![],
                decoded(&close(
                    &[a.clone(), leaf_value.clone()],
                    family.clone(),
                    false,
                )),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(checker_name("Higher"), 0, 1, 1),
            ),
        ),
        ConstantEntry::new(
            checker_qualified(&["Higher", "fork"]),
            ConstantDeclaration::constructor(
                vec![],
                decoded(&close(&[a, seed, children], family, false)),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(checker_name("Higher"), 1, 1, 2),
            ),
        ),
        ConstantEntry::new(
            checker_qualified(&["Higher", "rec"]),
            ConstantDeclaration::recursor(
                vec![checker_name("u")],
                decoded(&rec_type),
                ConstantSafety::Safe,
                RecursorDeclaration::new(
                    vec![checker_name("Higher")],
                    1,
                    0,
                    1,
                    2,
                    vec![
                        RecursorRule::new(
                            checker_qualified(&["Higher", "leaf"]),
                            1,
                            decoded(&close(&leaf_binders, app(m0.e(), [leaf_value.e()]), true)),
                        ),
                        RecursorRule::new(
                            checker_qualified(&["Higher", "fork"]),
                            2,
                            decoded(&close(&fork_binders, rhs, true)),
                        ),
                    ],
                    false,
                ),
            ),
        ),
    ]
}
fn verdict(mutation: Mutation) -> InductiveVerdict {
    admit_inductive(
        &ConstantEnvironment::empty(),
        &fixture(mutation),
        AdmissionBudget::unlimited(),
        EnvironmentBudget::unlimited(),
    )
}
#[test]
fn function_child_recursor_is_reconstructed_from_its_constructor() {
    let result = verdict(Mutation::None);
    assert!(result.is_admitted(), "{result:?}");
}
#[test]
fn reduced_recursive_fields_keep_the_original_constructor_and_recursor_types() {
    for form in [
        FieldForm::Direct,
        FieldForm::ReducedDirect,
        FieldForm::Written,
        FieldForm::ReducedCodomain,
        FieldForm::ReducedTelescope,
        FieldForm::ReducedInnerTelescope,
    ] {
        let result = admit_inductive(
            &ConstantEnvironment::empty(),
            &fixture_with_field(Mutation::None, form),
            AdmissionBudget::unlimited(),
            EnvironmentBudget::unlimited(),
        );
        assert!(result.is_admitted(), "{form:?}: {result:?}");
    }
}
#[test]
fn reduction_cannot_hide_negative_recursive_function_domains() {
    for mutation in [Mutation::Negative, Mutation::NegativeOnly] {
        for form in [
            FieldForm::ReducedTelescope,
            FieldForm::ReducedInnerTelescope,
        ] {
            let result = admit_inductive(
                &ConstantEnvironment::empty(),
                &fixture_with_field(mutation, form),
                AdmissionBudget::unlimited(),
                EnvironmentBudget::unlimited(),
            );
            assert!(
                matches!(
                    result,
                    InductiveVerdict::Rejected(InductiveRejection::ConstructorShape { .. })
                ),
                "{form:?}: {result:?}"
            );
        }
    }
}
#[test]
fn reduced_recursive_fields_still_reject_forged_recursion_and_recursor_rules() {
    for mutation in [
        Mutation::FalseRecursive,
        Mutation::FalseReflexive,
        Mutation::SwapChildrenArguments,
        Mutation::MissingLambda,
        Mutation::WrongMinor,
        Mutation::WrongUniverse,
    ] {
        let result = admit_inductive(
            &ConstantEnvironment::empty(),
            &fixture_with_field(mutation, FieldForm::ReducedTelescope),
            AdmissionBudget::unlimited(),
            EnvironmentBudget::unlimited(),
        );
        assert!(
            matches!(result, InductiveVerdict::Rejected(_)),
            "{result:?}"
        );
    }
}
#[test]
fn reduced_recursive_fields_stop_without_publication_and_recover() {
    let entries = fixture_with_field(Mutation::None, FieldForm::ReducedInnerTelescope);
    let environment = ConstantEnvironment::empty();
    let mut polls = 0usize;
    let complete = admit_inductive_with(
        &environment,
        &entries,
        AdmissionBudget::unlimited(),
        EnvironmentBudget::unlimited(),
        || {
            polls += 1;
            false
        },
    );
    assert!(complete.is_admitted(), "{complete:?}");
    for cut in [1, polls / 2, polls - 1] {
        let mut seen = 0usize;
        let stopped = admit_inductive_with(
            &environment,
            &entries,
            AdmissionBudget::unlimited(),
            EnvironmentBudget::unlimited(),
            || {
                seen += 1;
                seen >= cut
            },
        );
        assert!(
            matches!(stopped, InductiveVerdict::Inconclusive(_)),
            "{stopped:?}"
        );
        assert!(environment.find(entries[0].name()).is_none());
    }
    let mut budget = AdmissionBudget::unlimited();
    budget.inference.whnf.max_reductions = 0;
    let stopped = admit_inductive(
        &environment,
        &entries,
        budget,
        EnvironmentBudget::unlimited(),
    );
    assert!(
        matches!(stopped, InductiveVerdict::Inconclusive(_)),
        "{stopped:?}"
    );
    let recovered = admit_inductive(
        &environment,
        &entries,
        AdmissionBudget::unlimited(),
        EnvironmentBudget::unlimited(),
    );
    assert!(recovered.is_admitted(), "{recovered:?}");
}
#[test]
fn well_typed_but_wrong_recursive_arguments_are_rejected() {
    for mutation in [
        Mutation::SwapChildrenArguments,
        Mutation::WrongMinor,
        Mutation::WrongUniverse,
    ] {
        let result = verdict(mutation);
        assert!(
            matches!(
                result,
                InductiveVerdict::Rejected(InductiveRejection::RecursorShape { .. })
            ),
            "{result:?}"
        );
    }
}
#[test]
fn missing_function_binders_cannot_publish_a_recursor() {
    let result = verdict(Mutation::MissingLambda);
    assert!(!result.is_admitted(), "{result:?}");
}
#[test]
fn recursivity_flags_are_derived_not_trusted() {
    for mutation in [Mutation::FalseReflexive, Mutation::FalseRecursive] {
        let result = verdict(mutation);
        assert!(
            matches!(
                result,
                InductiveVerdict::Rejected(InductiveRejection::ConstructorShape { .. })
            ),
            "{result:?}"
        );
    }
}
#[test]
fn negative_function_domains_are_rejected_even_with_plausible_recursor_metadata() {
    let result = verdict(Mutation::Negative);
    assert!(
        matches!(
            result,
            InductiveVerdict::Rejected(InductiveRejection::ConstructorShape { .. })
        ),
        "{result:?}"
    );
}
#[test]
fn higher_order_admission_resource_and_cancellation_stops_are_recoverable() {
    let rows = fixture(Mutation::None);
    let env = ConstantEnvironment::empty();
    let before = env.clone();
    let stopped = admit_inductive_with(
        &env,
        &rows,
        AdmissionBudget::unlimited(),
        EnvironmentBudget::unlimited(),
        || true,
    );
    assert!(
        matches!(stopped, InductiveVerdict::Inconclusive(_)),
        "{stopped:?}"
    );
    let mut budget = AdmissionBudget::unlimited();
    budget.conversion.quick.max_comparisons = 1;
    let stopped = admit_inductive(&env, &rows, budget, EnvironmentBudget::unlimited());
    assert!(
        matches!(stopped, InductiveVerdict::Inconclusive(_)),
        "{stopped:?}"
    );
    assert_eq!(env, before);
    assert!(verdict(Mutation::None).is_admitted());
}

#[test]
fn unsafe_parameterized_functions_keep_checked_recursors_without_positivity() {
    for mutation in [Mutation::None, Mutation::Negative, Mutation::NegativeOnly] {
        let result = admit_inductive(
            &ConstantEnvironment::empty(),
            &safety::unsafe_rows(&fixture(mutation)),
            AdmissionBudget::unlimited(),
            EnvironmentBudget::unlimited(),
        );
        assert!(result.is_admitted(), "{result:?}");
    }
    // A negative-only field has no IH, but both KR-607 occurrence flags are true.
    // Both kinds of negative occurrence must still fail the SAFE judgment.
    for mutation in [Mutation::Negative, Mutation::NegativeOnly] {
        assert!(matches!(
            verdict(mutation),
            InductiveVerdict::Rejected(InductiveRejection::ConstructorShape { .. })
        ));
    }
}

#[test]
fn unsafe_parameterized_family_cannot_forge_its_safety_flags_or_computation_rules() {
    for mutation in [
        Mutation::FalseRecursive,
        Mutation::FalseReflexive,
        Mutation::WrongMinor,
        Mutation::WrongUniverse,
        Mutation::SwapChildrenArguments,
        Mutation::MissingLambda,
    ] {
        let result = admit_inductive(
            &ConstantEnvironment::empty(),
            &safety::unsafe_rows(&fixture(mutation)),
            AdmissionBudget::unlimited(),
            EnvironmentBudget::unlimited(),
        );
        assert!(
            matches!(result, InductiveVerdict::Rejected(_)),
            "{result:?}"
        );
    }
    let original = safety::unsafe_rows(&fixture(Mutation::Negative));
    for i in 1..original.len() {
        let mut rows = original.clone();
        rows[i] = safety::retag(&rows[i], ConstantSafety::Safe);
        let result = admit_inductive(
            &ConstantEnvironment::empty(),
            &rows,
            AdmissionBudget::unlimited(),
            EnvironmentBudget::unlimited(),
        );
        assert!(
            matches!(result, InductiveVerdict::Rejected(_)),
            "row {i}: {result:?}"
        );
    }
}

#[test]
fn unsafe_parameterized_family_retains_safe_reference_quarantine() {
    use fln_checker::infer::{
        InferenceContext, InferenceMode, InferenceOutcome, InferenceRefusal, infer,
    };
    let rows = safety::unsafe_rows(&fixture(Mutation::NegativeOnly));
    assert!(
        admit_inductive(
            &ConstantEnvironment::empty(),
            &rows,
            AdmissionBudget::unlimited(),
            EnvironmentBudget::unlimited()
        )
        .is_admitted()
    );
    let env = environment_of(rows.clone());
    let context = InferenceContext::empty(env);
    for row in &rows {
        let term = if row.name() == &checker_qualified(&["Higher", "rec"]) {
            decoded(&constant("Higher.rec", vec![Level::one()]))
        } else if row.name() == &checker_name("Higher") {
            decoded(&constant("Higher", vec![]))
        } else if row.name() == &checker_qualified(&["Higher", "leaf"]) {
            decoded(&constant("Higher.leaf", vec![]))
        } else {
            decoded(&constant("Higher.fork", vec![]))
        };
        let result = infer(
            &term,
            &context,
            InferenceMode::Checking {
                declaration_safety: DefinitionSafety::Safe,
            },
            InferenceBudget::unlimited(),
        );
        assert!(
            matches!(
                result,
                InferenceOutcome::Refused {
                    refusal: InferenceRefusal::UnsafeConstant { .. },
                    ..
                }
            ),
            "safe reference: {result:?}"
        );
        assert!(matches!(
            infer(
                &term,
                &context,
                InferenceMode::Checking {
                    declaration_safety: DefinitionSafety::Unsafe,
                },
                InferenceBudget::unlimited()
            ),
            InferenceOutcome::Complete(_)
        ));
    }
}
