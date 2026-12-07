#![forbid(unsafe_code)]

use std::process::Command;

use fln_checker::defeq::{
    DefEqBudget, DefEqLimit, DefEqMismatch, DefEqOutcome, DefEqSide, DefEqStop, ExpressionClass,
    QuickDefEqBudget, QuickDefEqDeferred, QuickDefEqLimit, QuickDefEqMismatch, QuickDefEqOutcome,
    QuickDefEqResult, QuickDefEqStop, def_eq, def_eq_with, quick_def_eq, quick_def_eq_with,
};
use fln_checker::environment::{
    ConstantDeclaration, ConstantEntry, ConstantEnvironment, ConstantSafety,
    ConstructorDeclaration, DefinitionBody, DefinitionSafety, EnvironmentBudget,
    EnvironmentOutcome, InductiveDeclaration, ReducibilityHint,
};
use fln_checker::term::TermBudget;
use fln_checker::whnf::{
    FreeBinding, ProjectionRule, WhnfBudget, WhnfContext, WhnfLimit, WhnfRefusal, WhnfStop,
};
use fln_checker::wire::{
    DecodeBudget, DecodeOutcome, WireExpr, WireName, decode_expr, decode_name,
};
use fln_core::expr::{BinderInfo, Expr, FVarId, Literal, MVarId, NatLit};
use fln_core::level::{LMVarId, Level};
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_hash::canon::{CanonWriter, Canonical, SCHEMA_EXPR};

fn name(component: impl Into<String>) -> Name {
    Name::str(Name::anonymous(), component)
}

fn constant(component: impl Into<String>) -> Expr {
    Expr::const_(name(component), Vec::new())
}

fn qualified(namespace: &str, leaf: &str) -> Name {
    Name::str(Name::str(Name::anonymous(), namespace), leaf)
}

fn nat_zero() -> Expr {
    Expr::const_(qualified("Nat", "zero"), Vec::new())
}

fn nat_succ(value: Expr) -> Expr {
    Expr::app(Expr::const_(qualified("Nat", "succ"), Vec::new()), value)
}

fn nat_literal(value: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(value)))
}

fn nat_limbs(limbs_le: Vec<u64>) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_limbs_le(limbs_le)))
}

fn decoded(expression: &Expr) -> WireExpr {
    match decode_expr(&expression.to_canonical_bytes(), DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(value)) => value,
        other => panic!("primary-produced expression did not decode: {other:?}"),
    }
}

fn checker_name(component: impl Into<String>) -> WireName {
    let value = name(component);
    match decode_name(&value.to_canonical_bytes(), DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(value)) => value,
        other => panic!("primary-produced name did not decode: {other:?}"),
    }
}

fn identity() -> Expr {
    Expr::lam(
        Name::anonymous(),
        Expr::sort(Level::zero()),
        Expr::bvar(0).expect("identity bound variable"),
        BinderInfo::Default,
    )
}

fn eta(function: Expr) -> Expr {
    Expr::lam(
        name("eta"),
        Expr::sort(Level::zero()),
        Expr::app(function, Expr::bvar(0).expect("eta argument")),
        BinderInfo::Default,
    )
}

fn eta_all_wire_variants() -> Expr {
    let binder = name("eta_all_variants");
    let type_ = Expr::sort(Level::param(name("eta_type_level")));
    let locals = Expr::app(
        Expr::app(
            Expr::bvar(0).expect("nested bound variable"),
            Expr::fvar(FVarId(name("eta_free"))),
        ),
        Expr::mvar(MVarId(name("eta_meta"))),
    );
    let constants = Expr::app(
        Expr::const_(
            name("EtaConstant"),
            vec![
                Level::param(name("eta_constant_level")),
                Level::mvar(LMVarId(name("eta_level_meta"))),
            ],
        ),
        Expr::lit(Literal::Nat(NatLit::from_limbs_le(vec![3, 5]))),
    );
    let body = Expr::app(
        Expr::app(constants, locals),
        Expr::lit(Literal::Str("eta-string".to_owned())),
    );
    let lambda = Expr::lam(
        binder.clone(),
        type_.clone(),
        body,
        BinderInfo::StrictImplicit,
    );
    let forall = Expr::forall_e(
        binder.clone(),
        type_.clone(),
        lambda,
        BinderInfo::InstImplicit,
    );
    let let_expression = Expr::let_e(binder.clone(), type_, nat_literal(1), forall, true);
    Expr::app(
        constant("EtaOpaqueHolder"),
        Expr::mdata(
            KVMap::new(),
            Expr::proj(name("EtaStructure"), 7, let_expression),
        ),
    )
}

fn slow_equal(
    left: &WireExpr,
    right: &WireExpr,
    context: &WhnfContext,
) -> fln_checker::defeq::DefEqProgress {
    match def_eq(left, right, context, DefEqBudget::unlimited()) {
        DefEqOutcome::Equal(progress) => progress,
        other => panic!("expected pure definitional equality, got {other:?}"),
    }
}

fn definition_entry(
    definition_name: impl Into<String>,
    value: WireExpr,
    hint: ReducibilityHint,
    safety: DefinitionSafety,
) -> ConstantEntry {
    ConstantEntry::new(
        checker_name(definition_name),
        ConstantDeclaration::definition(
            Vec::new(),
            decoded(&Expr::sort(Level::zero())),
            if safety == DefinitionSafety::Unsafe {
                ConstantSafety::Unsafe
            } else {
                ConstantSafety::Safe
            },
            DefinitionBody::new(value, hint, safety, Vec::new()),
        ),
    )
}

fn definition_context(entries: Vec<ConstantEntry>) -> WhnfContext {
    projection_context(entries, Vec::new())
}

fn projection_context(
    entries: Vec<ConstantEntry>,
    projections: Vec<ProjectionRule>,
) -> WhnfContext {
    let environment = match ConstantEnvironment::build(entries, EnvironmentBudget::unlimited()) {
        EnvironmentOutcome::Complete { environment, .. } => environment,
        other => panic!("constant environment did not build: {other:?}"),
    };
    WhnfContext::new(Vec::new(), projections, environment)
}

fn equal(left: &WireExpr, right: &WireExpr) -> QuickDefEqResult {
    match quick_def_eq(left, right, QuickDefEqBudget::unlimited()) {
        QuickDefEqOutcome::Equal(result) => result,
        other => panic!("expected quick equality, got {other:?}"),
    }
}

fn parameter(component: &str) -> Level {
    Level::param(name(component))
}

#[test]
fn generated_quick_congruence_is_alpha_and_metadata_insensitive() {
    const CASES: usize = 384;
    for index in 0..CASES {
        let universe = parameter(&format!("u{}", index % 7));
        let equivalent = Level::max(universe.clone(), Level::zero()).expect("shallow level");
        let left_constant = Expr::const_(name(format!("C{}", index % 13)), vec![universe]);
        let right_constant = Expr::const_(name(format!("C{}", index % 13)), vec![equivalent]);
        let left_body = Expr::app(
            Expr::bvar(0).expect("generated bound variable"),
            left_constant,
        );
        let right_body = Expr::mdata(
            KVMap::new(),
            Expr::app(
                Expr::bvar(0).expect("generated bound variable"),
                right_constant,
            ),
        );
        let left = Expr::lam(
            name(format!("left_{index}")),
            Expr::sort(Level::zero()),
            left_body,
            BinderInfo::Default,
        );
        let right = Expr::lam(
            name(format!("right_{index}")),
            Expr::sort(Level::zero()),
            right_body,
            BinderInfo::Implicit,
        );
        let result = equal(&decoded(&left), &decoded(&right));
        assert!(
            result.comparisons >= 5,
            "generated case {index} skipped a live congruence edge"
        );
    }
}

#[test]
fn rigid_sort_and_literal_mismatches_are_exact_non_equal_answers() {
    let universe = parameter("u");
    let collapsed = Level::imax(Level::one(), universe.clone()).expect("shallow level");
    assert_eq!(
        equal(
            &decoded(&Expr::sort(collapsed)),
            &decoded(&Expr::sort(universe)),
        )
        .comparisons,
        1,
        "KR-303 must use one-pass universe equivalence, not raw level shape"
    );

    let sort_zero = decoded(&Expr::sort(Level::zero()));
    let sort_one = decoded(&Expr::sort(Level::one()));
    assert!(matches!(
        quick_def_eq(&sort_zero, &sort_one, QuickDefEqBudget::unlimited()),
        QuickDefEqOutcome::NotEqual {
            mismatch: QuickDefEqMismatch::SortLevels { .. },
            completed_comparisons: 1,
        }
    ));

    let one = decoded(&Expr::lit(Literal::Nat(NatLit::from_u64(1))));
    let two = decoded(&Expr::lit(Literal::Nat(NatLit::from_u64(2))));
    assert!(matches!(
        quick_def_eq(&one, &two, QuickDefEqBudget::unlimited()),
        QuickDefEqOutcome::NotEqual {
            mismatch: QuickDefEqMismatch::NatLiterals { .. },
            completed_comparisons: 1,
        }
    ));

    let left = decoded(&Expr::lit(Literal::Str("left".to_owned())));
    let right = decoded(&Expr::lit(Literal::Str("right".to_owned())));
    assert!(matches!(
        quick_def_eq(&left, &right, QuickDefEqBudget::unlimited()),
        QuickDefEqOutcome::NotEqual {
            mismatch: QuickDefEqMismatch::StringLiterals { .. },
            completed_comparisons: 1,
        }
    ));
}

#[test]
fn string_expansion_retains_uncertainty_from_an_enclosing_function() {
    let empty = Expr::app(
        Expr::const_(qualified("String", "ofList"), Vec::new()),
        Expr::app(
            Expr::const_(qualified("List", "nil"), vec![Level::zero()]),
            constant("Char"),
        ),
    );
    let context = WhnfContext::default();
    for value in ["", "a"] {
        let literal = Expr::lit(Literal::Str(value.to_owned()));
        for (left, right) in [(&literal, &empty), (&empty, &literal)] {
            let direct = def_eq(
                &decoded(left),
                &decoded(right),
                &context,
                DefEqBudget::unlimited(),
            );
            assert!(
                if value.is_empty() {
                    matches!(direct, DefEqOutcome::Equal(_))
                } else {
                    matches!(direct, DefEqOutcome::NotEqual { .. })
                },
                "direct string comparison: {direct:?}"
            );
            let enclosed = def_eq(
                &decoded(&Expr::app(constant("f"), left.clone())),
                &decoded(&Expr::app(constant("f"), right.clone())),
                &context,
                DefEqBudget::unlimited(),
            );
            assert!(
                if value.is_empty() {
                    matches!(enclosed, DefEqOutcome::Equal(_))
                } else {
                    matches!(enclosed, DefEqOutcome::Deferred { .. })
                },
                "an unknown function may erase a differing string: {enclosed:?}"
            );
        }
    }
}

#[test]
fn string_expansion_cannot_refute_proof_fields_exposed_by_delta() {
    let of_nat_name = qualified("Char", "ofNat");
    let of_nat_wire_name =
        match decode_name(&of_nat_name.to_canonical_bytes(), DecodeBudget::unlimited()) {
            DecodeOutcome::Complete(Ok(value)) => value,
            other => panic!("qualified Char name did not decode: {other:?}"),
        };
    let char_mk = Expr::const_(qualified("Char", "mk"), Vec::new());
    let uint32_of_nat = Expr::const_(qualified("UInt32", "ofNat"), Vec::new());
    let body = Expr::lam(
        name("n"),
        constant("Nat"),
        Expr::app(
            Expr::app(
                char_mk.clone(),
                Expr::app(
                    uint32_of_nat.clone(),
                    Expr::bvar(0).expect("character value"),
                ),
            ),
            Expr::app(
                constant("canonicalValid"),
                Expr::bvar(0).expect("proof index"),
            ),
        ),
        BinderInfo::Default,
    );
    // This isolates the pin's Char.ofNat -> Char.mk value/proof boundary.
    // Char.mk's validity field is a proof; distinct proof heads are not a
    // String mismatch. The pin accepts an opaque alternative validity proof.
    let context = definition_context(vec![ConstantEntry::new(
        of_nat_wire_name,
        ConstantDeclaration::definition(
            Vec::new(),
            decoded(&Expr::forall_e(
                name("n"),
                constant("Nat"),
                constant("Char"),
                BinderInfo::Default,
            )),
            ConstantSafety::Safe,
            DefinitionBody::new(
                decoded(&body),
                ReducibilityHint::Regular(1),
                DefinitionSafety::Safe,
                Vec::new(),
            ),
        ),
    )]);
    let literal = decoded(&Expr::lit(Literal::Str("a".to_owned())));
    for proof in ["canonicalValid", "alternativeValid"] {
        let character = Expr::app(
            Expr::app(
                char_mk.clone(),
                Expr::app(uint32_of_nat.clone(), nat_literal(97)),
            ),
            Expr::app(constant(proof), nat_literal(97)),
        );
        let chars = Expr::app(
            Expr::app(
                Expr::app(
                    Expr::const_(qualified("List", "cons"), vec![Level::zero()]),
                    constant("Char"),
                ),
                character,
            ),
            Expr::app(
                Expr::const_(qualified("List", "nil"), vec![Level::zero()]),
                constant("Char"),
            ),
        );
        let explicit = decoded(&Expr::app(
            Expr::const_(qualified("String", "ofList"), Vec::new()),
            chars,
        ));
        for (left, right) in [(&literal, &explicit), (&explicit, &literal)] {
            let outcome = def_eq(left, right, &context, DefEqBudget::unlimited());
            assert!(
                if proof == "canonicalValid" {
                    matches!(outcome, DefEqOutcome::Equal(_))
                } else {
                    matches!(outcome, DefEqOutcome::Deferred { .. })
                },
                "the character proof field needs typed conversion: {outcome:?}"
            );
        }
    }
}

#[test]
fn a_mismatch_below_the_root_defers_instead_of_rejecting() {
    // Untyped conversion cannot see types, so a literal mismatch it reaches by
    // congruence says nothing about the terms enclosing it: `g 0` and `g 1`
    // are one proof whenever `g` returns proofs. Only the root pair, two
    // literals compared directly, is decisive.
    let context = WhnfContext::default();
    let applied = |value| decoded(&Expr::app(constant("g"), nat_literal(value)));
    assert!(matches!(
        def_eq(&applied(0), &applied(1), &context, DefEqBudget::unlimited()),
        DefEqOutcome::Deferred { .. }
    ));
    assert!(matches!(
        def_eq(
            &decoded(&nat_literal(0)),
            &decoded(&nat_literal(1)),
            &context,
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::NotEqual {
            mismatch: DefEqMismatch::NatLiterals { .. },
            ..
        }
    ));
}

#[test]
fn sort_and_forall_clash_only_at_a_decisive_comparison() {
    let context = WhnfContext::default();
    // Both Prop and (Prop → Prop) inhabit Type. Their heads cannot reduce
    // to one another, but a function of Type need not distinguish them.
    let sort = Expr::sort(Level::zero());
    let forall = Expr::forall_e(name("p"), sort.clone(), sort.clone(), BinderInfo::Default);
    let compare =
        |a: &Expr, b: &Expr| def_eq(&decoded(a), &decoded(b), &context, DefEqBudget::unlimited());
    for (a, b) in [(&sort, &forall), (&forall, &sort)] {
        assert!(matches!(
            compare(a, b),
            DefEqOutcome::NotEqual {
                mismatch: DefEqMismatch::SortForall { .. },
                ..
            }
        ));
        let apply = |f: Expr, x: &Expr| Expr::app(f, x.clone());
        assert!(matches!(
            compare(&apply(constant("f"), a), &apply(constant("f"), b)),
            DefEqOutcome::Deferred { .. }
        ));
        let erase = Expr::lam(
            name("T"),
            Expr::sort(Level::one()),
            nat_literal(7),
            BinderInfo::Default,
        );
        assert!(matches!(
            compare(&apply(erase.clone(), a), &apply(erase, b)),
            DefEqOutcome::Equal(_)
        ));
    }
}

#[test]
fn sort_clashes_only_with_a_saturated_rigid_inductive() {
    let sort = Expr::sort(Level::zero());
    let type_ = Expr::sort(Level::one());
    let family_type = Expr::forall_e(name("p"), sort.clone(), type_.clone(), BinderInfo::Default);
    let entry = |label: &str, ty: &Expr, parameters, indices| {
        let id = checker_name(label);
        ConstantEntry::new(
            id.clone(),
            ConstantDeclaration::inductive(
                Vec::new(),
                decoded(ty),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    parameters,
                    indices,
                    vec![id],
                    Vec::new(),
                    0,
                    false,
                    false,
                ),
            ),
        )
    };
    let context = definition_context(vec![
        entry("Ground", &type_, 0, 0),
        entry("Family", &family_type, 1, 0),
        entry("Indexed", &family_type, 0, 1),
        definition_entry(
            "SortAlias",
            decoded(&sort),
            ReducibilityHint::Abbrev,
            DefinitionSafety::Safe,
        ),
    ]);
    let compare = |left: &Expr, right: &Expr| {
        def_eq(
            &decoded(left),
            &decoded(right),
            &context,
            DefEqBudget::unlimited(),
        )
    };
    let prop = constant("P");
    let applied = |f: &str| Expr::app(constant(f), prop.clone());
    for family in [constant("Ground"), applied("Family"), applied("Indexed")] {
        for (a, b) in [(&family, &sort), (&sort, &family)] {
            assert!(matches!(
                compare(a, b),
                DefEqOutcome::NotEqual {
                    mismatch: DefEqMismatch::SortInductive { .. },
                    ..
                }
            ));
            assert!(matches!(
                compare(
                    &Expr::app(constant("f"), a.clone()),
                    &Expr::app(constant("f"), b.clone())
                ),
                DefEqOutcome::Deferred { .. }
            ));
            let erase = Expr::lam(
                name("T"),
                type_.clone(),
                nat_literal(7),
                BinderInfo::Default,
            );
            assert!(matches!(
                compare(
                    &Expr::app(erase.clone(), a.clone()),
                    &Expr::app(erase, b.clone())
                ),
                DefEqOutcome::Equal(_)
            ));
        }
    }
    for candidate in [
        constant("Family"),
        applied("Missing"),
        Expr::app(applied("Family"), prop),
        constant("Missing"),
    ] {
        assert!(matches!(
            compare(&candidate, &sort),
            DefEqOutcome::Deferred { .. }
        ));
    }
    assert!(matches!(
        compare(&constant("SortAlias"), &sort),
        DefEqOutcome::Equal(_)
    ));
}

#[test]
fn inductive_types_and_function_types_have_distinct_rigid_heads() {
    let type_ = Expr::sort(Level::one());
    let arrow = Expr::forall_e(
        name("x"),
        constant("Nat"),
        constant("Nat"),
        BinderInfo::Default,
    );
    let family_type = Expr::forall_e(
        name("n"),
        constant("Nat"),
        type_.clone(),
        BinderInfo::Default,
    );
    let entry = |label: &str, ty: &Expr, indices| {
        let id = checker_name(label);
        ConstantEntry::new(
            id.clone(),
            ConstantDeclaration::inductive(
                Vec::new(),
                decoded(ty),
                ConstantSafety::Safe,
                InductiveDeclaration::new(0, indices, vec![id], Vec::new(), 0, false, false),
            ),
        )
    };
    let context = definition_context(vec![
        entry("Nat", &type_, 0),
        entry("Family", &family_type, 1),
        definition_entry(
            "TypeAlias",
            decoded(&constant("Nat")),
            ReducibilityHint::Abbrev,
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "FunctionAlias",
            decoded(&arrow),
            ReducibilityHint::Abbrev,
            DefinitionSafety::Safe,
        ),
    ]);
    let applied = Expr::app(constant("Family"), nat_literal(0));
    let compare =
        |a: &Expr, b: &Expr| def_eq(&decoded(a), &decoded(b), &context, DefEqBudget::unlimited());
    let wrap = |body| Expr::forall_e(name("n"), constant("Nat"), body, BinderInfo::Default);
    for family in [constant("Nat"), applied.clone(), constant("TypeAlias")] {
        for (a, b) in [(&family, &arrow), (&arrow, &family)] {
            for (left, right) in [(a.clone(), b.clone()), (wrap(a.clone()), wrap(b.clone()))] {
                assert!(matches!(
                    compare(&left, &right),
                    DefEqOutcome::NotEqual {
                        mismatch: DefEqMismatch::ForallInductive { .. },
                        ..
                    }
                ));
            }
            assert!(matches!(
                compare(
                    &Expr::app(constant("f"), a.clone()),
                    &Expr::app(constant("f"), b.clone())
                ),
                DefEqOutcome::Deferred { .. }
            ));
            let erase = Expr::lam(
                name("ignored"),
                type_.clone(),
                nat_literal(7),
                BinderInfo::Default,
            );
            assert!(matches!(
                compare(
                    &Expr::app(erase.clone(), a.clone()),
                    &Expr::app(erase, b.clone())
                ),
                DefEqOutcome::Equal(_)
            ));
        }
    }
    for candidate in [
        constant("Family"),
        constant("Missing"),
        Expr::const_(name("Nat"), vec![Level::zero()]),
        Expr::app(constant("Nat"), nat_literal(0)),
        Expr::app(applied, nat_literal(1)),
    ] {
        for (a, b) in [(&candidate, &arrow), (&arrow, &candidate)] {
            assert!(matches!(compare(a, b), DefEqOutcome::Deferred { .. }));
        }
    }
    assert!(matches!(
        compare(&constant("FunctionAlias"), &arrow),
        DefEqOutcome::Equal(_)
    ));
    assert!(matches!(
        def_eq_with(
            &decoded(&constant("Nat")),
            &decoded(&arrow),
            &context,
            DefEqBudget::unlimited(),
            || true
        ),
        DefEqOutcome::Inconclusive(_)
    ));
}

#[test]
fn pi_and_inductive_type_injectivity_preserve_nested_mismatches() {
    let prop = Expr::sort(Level::zero());
    let type_ = Expr::sort(Level::one());
    let pi = |domain, body| Expr::forall_e(name("x"), domain, body, BinderInfo::Default);
    let family = checker_name("Indexed");
    let context = definition_context(vec![ConstantEntry::new(
        family.clone(),
        ConstantDeclaration::inductive(
            Vec::new(),
            decoded(&pi(constant("Nat"), pi(constant("Nat"), type_.clone()))),
            ConstantSafety::Safe,
            InductiveDeclaration::new(0, 2, vec![family], Vec::new(), 0, false, false),
        ),
    )]);
    let indexed = |first, second| Expr::app(Expr::app(constant("Indexed"), first), second);
    let zero = nat_literal(0);
    let one = nat_literal(1);
    let bound = Expr::bvar(0).unwrap();
    let pairs = [
        (
            pi(prop.clone(), prop.clone()),
            pi(type_.clone(), prop.clone()),
        ),
        (
            pi(prop.clone(), prop.clone()),
            pi(prop.clone(), type_.clone()),
        ),
        (
            indexed(zero.clone(), zero.clone()),
            indexed(one.clone(), zero.clone()),
        ),
        (
            indexed(zero.clone(), zero.clone()),
            indexed(zero.clone(), one.clone()),
        ),
        (
            pi(constant("Nat"), indexed(zero.clone(), bound.clone())),
            pi(constant("Nat"), indexed(one.clone(), bound)),
        ),
        (
            Expr::app(constant("Indexed"), zero.clone()),
            Expr::app(constant("Indexed"), one.clone()),
        ),
    ];
    let compare =
        |a: &Expr, b: &Expr| def_eq(&decoded(a), &decoded(b), &context, DefEqBudget::unlimited());
    for (left, right) in pairs {
        for (a, b) in [(&left, &right), (&right, &left)] {
            assert!(matches!(compare(a, b), DefEqOutcome::NotEqual { .. }));
            // A rigid child cannot restore injectivity lost at its parent.
            assert!(matches!(
                compare(
                    &Expr::app(constant("unknown"), a.clone()),
                    &Expr::app(constant("unknown"), b.clone()),
                ),
                DefEqOutcome::Deferred { .. }
            ));
            let erase = Expr::lam(
                name("ignored"),
                type_.clone(),
                zero.clone(),
                BinderInfo::Default,
            );
            assert!(matches!(
                compare(
                    &Expr::app(erase.clone(), a.clone()),
                    &Expr::app(erase, b.clone())
                ),
                DefEqOutcome::Equal(_)
            ));
        }
    }
    // Arity is part of the rigidity evidence. Overapplication and an unknown
    // universe instantiation cannot borrow the family's injectivity.
    for (left, right) in [
        (
            Expr::app(indexed(zero.clone(), zero.clone()), zero.clone()),
            Expr::app(indexed(zero.clone(), zero.clone()), one.clone()),
        ),
        (
            Expr::app(
                Expr::const_(name("Indexed"), vec![Level::one()]),
                zero.clone(),
            ),
            Expr::app(
                Expr::const_(name("Indexed"), vec![Level::one()]),
                one.clone(),
            ),
        ),
    ] {
        assert!(matches!(
            compare(&left, &right),
            DefEqOutcome::Deferred { .. }
        ));
    }
    assert!(matches!(
        def_eq(
            &decoded(&indexed(zero.clone(), zero)),
            &decoded(&indexed(one.clone(), one)),
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::Deferred { .. }
    ));
}

#[test]
fn injective_type_refutation_retains_resource_and_cancellation_boundaries() {
    let left = decoded(&Expr::forall_e(
        name("p"),
        Expr::sort(Level::zero()),
        Expr::sort(Level::zero()),
        BinderInfo::Default,
    ));
    let right = decoded(&Expr::forall_e(
        name("p"),
        Expr::sort(Level::zero()),
        Expr::sort(Level::one()),
        BinderInfo::Default,
    ));
    let context = WhnfContext::default();
    let DefEqOutcome::NotEqual { progress, .. } =
        def_eq(&left, &right, &context, DefEqBudget::unlimited())
    else {
        panic!("Pi codomains have distinct universes");
    };
    let mut budget = DefEqBudget::unlimited();
    budget.max_slow_comparisons = progress.slow_comparisons - 1;
    assert!(matches!(
        def_eq(&left, &right, &context, budget),
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::SlowComparisons,
            ..
        })
    ));
    assert!(matches!(
        def_eq_with(&left, &right, &context, DefEqBudget::unlimited(), || true),
        DefEqOutcome::Inconclusive(_)
    ));
    assert!(matches!(
        def_eq(&left, &right, &context, DefEqBudget::unlimited()),
        DefEqOutcome::NotEqual { .. }
    ));
}

#[test]
fn distinct_inductive_types_refute_only_registered_complete_heads() {
    let type_ = Expr::sort(Level::one());
    let family_type = Expr::forall_e(
        name("n"),
        constant("Nat"),
        type_.clone(),
        BinderInfo::Default,
    );
    let entry = |label: &str, ty: &Expr, indices| {
        let id = checker_name(label);
        ConstantEntry::new(
            id.clone(),
            ConstantDeclaration::inductive(
                Vec::new(),
                decoded(ty),
                ConstantSafety::Safe,
                InductiveDeclaration::new(0, indices, vec![id], Vec::new(), 0, false, false),
            ),
        )
    };
    let context = definition_context(vec![
        entry("Nat", &type_, 0),
        entry("Bool", &type_, 0),
        entry("Family", &family_type, 1),
        entry("Other", &family_type, 1),
        definition_entry(
            "Alias",
            decoded(&constant("Nat")),
            ReducibilityHint::Abbrev,
            DefinitionSafety::Safe,
        ),
    ]);
    let compare =
        |a: &Expr, b: &Expr| def_eq(&decoded(a), &decoded(b), &context, DefEqBudget::unlimited());
    let applied = |label| Expr::app(constant(label), nat_literal(0));
    let wrap = |a| Expr::forall_e(name("x"), constant("Nat"), a, BinderInfo::Default);
    for (left, right) in [
        (constant("Nat"), constant("Bool")),
        (constant("Alias"), constant("Bool")),
        (applied("Family"), applied("Other")),
        (wrap(applied("Family")), wrap(applied("Other"))),
        (
            Expr::app(
                Expr::mdata(KVMap::new(), constant("Family")),
                nat_literal(0),
            ),
            applied("Other"),
        ),
    ] {
        for (a, b) in [(&left, &right), (&right, &left)] {
            assert!(matches!(
                compare(a, b),
                DefEqOutcome::NotEqual {
                    mismatch: DefEqMismatch::InductiveHeads { .. },
                    ..
                }
            ));
            assert!(matches!(
                compare(
                    &Expr::app(constant("f"), a.clone()),
                    &Expr::app(constant("f"), b.clone())
                ),
                DefEqOutcome::Deferred { .. }
            ));
            let erase = Expr::lam(
                name("ignored"),
                type_.clone(),
                nat_literal(7),
                BinderInfo::Default,
            );
            assert!(matches!(
                compare(
                    &Expr::app(erase.clone(), a.clone()),
                    &Expr::app(erase, b.clone())
                ),
                DefEqOutcome::Equal(_)
            ));
        }
    }
    for (left, right) in [
        (constant("Family"), constant("Other")),
        (constant("Unknown"), constant("Nat")),
        (
            Expr::const_(name("Nat"), vec![Level::zero()]),
            constant("Bool"),
        ),
        (applied("Nat"), applied("Bool")),
        (
            Expr::app(applied("Family"), nat_literal(0)),
            Expr::app(applied("Other"), nat_literal(0)),
        ),
    ] {
        assert!(matches!(
            compare(&left, &right),
            DefEqOutcome::Deferred { .. }
        ));
    }
    assert!(matches!(
        compare(&constant("Alias"), &constant("Nat")),
        DefEqOutcome::Equal(_)
    ));
}

#[test]
fn slow_or_environment_sensitive_cases_defer_instead_of_rejecting() {
    let left = decoded(&Expr::const_(name("C"), vec![Level::zero()]));
    let right = decoded(&Expr::const_(name("C"), vec![Level::one()]));
    assert!(matches!(
        quick_def_eq(&left, &right, QuickDefEqBudget::unlimited()),
        QuickDefEqOutcome::Deferred {
            need: QuickDefEqDeferred {
                left_class: ExpressionClass::Constant,
                right_class: ExpressionClass::Constant,
                ..
            },
            ..
        }
    ));

    let beta = decoded(&Expr::app(
        Expr::lam(
            Name::anonymous(),
            Expr::sort(Level::zero()),
            Expr::bvar(0).expect("identity body"),
            BinderInfo::Default,
        ),
        constant("payload"),
    ));
    let payload = decoded(&constant("payload"));
    assert!(matches!(
        quick_def_eq(&beta, &payload, QuickDefEqBudget::unlimited()),
        QuickDefEqOutcome::Deferred {
            need: QuickDefEqDeferred {
                left_class: ExpressionClass::Apply,
                right_class: ExpressionClass::Constant,
                ..
            },
            ..
        }
    ));
}

#[test]
fn pure_conversion_preserves_pending_siblings_across_beta_reduction() {
    let function = constant("function");
    let argument = constant("argument");
    let left = decoded(&Expr::app(
        Expr::app(identity(), function.clone()),
        Expr::app(identity(), argument.clone()),
    ));
    let right = decoded(&Expr::app(function, argument));
    let progress = slow_equal(&left, &right, &WhnfContext::default());
    assert_eq!(progress.quick_comparisons, 2);
    // Nine pair comparisons plus seven query-local redex-classifier visits.
    assert_eq!(progress.slow_comparisons, 16);
    assert_eq!(progress.normalizations, 4);
    assert_eq!(progress.whnf_reductions, 2);
    // Since be66b472 a lambda-headed spine normalizes BEFORE congruence, so
    // the partially reduced spine `function (identity argument)` materializes
    // whole (8 nodes) plus the 1-node beta reduction of `identity argument` (9
    // nodes total); the already-core right side skips copying entirely.
    assert_eq!(progress.materialized_arena_nodes, 9);
}

#[test]
fn pure_conversion_closes_zeta_free_binding_and_registered_projection() {
    let payload = constant("payload");
    let zeta = Expr::let_e(
        name("x"),
        Expr::sort(Level::zero()),
        Expr::mdata(KVMap::new(), payload.clone()),
        Expr::mdata(KVMap::new(), Expr::bvar(0).expect("let-bound variable")),
        false,
    );
    assert!(
        slow_equal(&decoded(&zeta), &decoded(&payload), &WhnfContext::default(),).whnf_reductions
            >= 1
    );

    let free_name = name("bound_free");
    let free = decoded(&Expr::fvar(FVarId(free_name)));
    let free_value = decoded(&constant("free_value"));
    let free_context = WhnfContext::new(
        vec![FreeBinding::new(
            checker_name("bound_free"),
            free_value.clone(),
        )],
        Vec::new(),
        ConstantEnvironment::empty(),
    );
    let free_progress = slow_equal(&free, &free_value, &free_context);
    assert_eq!(free_progress.whnf_reductions, 1);

    let constructor = Expr::app(
        Expr::app(constant("MkS"), constant("parameter")),
        constant("field"),
    );
    let projection = decoded(&Expr::proj(name("S"), 0, constructor));
    let field = decoded(&constant("field"));
    let projection_context = WhnfContext::new(
        Vec::new(),
        vec![ProjectionRule::new(
            checker_name("S"),
            checker_name("MkS"),
            1,
        )],
        ConstantEnvironment::empty(),
    );
    let projection_progress = slow_equal(&projection, &field, &projection_context);
    assert_eq!(projection_progress.whnf_reductions, 1);
}

#[test]
fn generated_pure_reductions_match_their_frozen_targets() {
    const CASES: usize = 320;
    for index in 0..CASES {
        let payload = constant(format!("payload_{index}"));
        let (left, context) = match index % 4 {
            0 => (
                Expr::app(identity(), payload.clone()),
                WhnfContext::default(),
            ),
            1 => (
                Expr::let_e(
                    name(format!("x_{index}")),
                    Expr::sort(Level::zero()),
                    payload.clone(),
                    Expr::bvar(0).expect("generated let-bound variable"),
                    false,
                ),
                WhnfContext::default(),
            ),
            2 => {
                let free_component = format!("free_{index}");
                (
                    Expr::fvar(FVarId(name(free_component.clone()))),
                    WhnfContext::new(
                        vec![FreeBinding::new(
                            checker_name(free_component),
                            decoded(&payload),
                        )],
                        Vec::new(),
                        ConstantEnvironment::empty(),
                    ),
                )
            }
            3 => (
                Expr::proj(
                    name("GeneratedStructure"),
                    0,
                    Expr::app(
                        Expr::app(
                            constant("GeneratedConstructor"),
                            constant(format!("parameter_{index}")),
                        ),
                        payload.clone(),
                    ),
                ),
                WhnfContext::new(
                    Vec::new(),
                    vec![ProjectionRule::new(
                        checker_name("GeneratedStructure"),
                        checker_name("GeneratedConstructor"),
                        1,
                    )],
                    ConstantEnvironment::empty(),
                ),
            ),
            _ => unreachable!("modulo four"),
        };
        let progress = slow_equal(&decoded(&left), &decoded(&payload), &context);
        assert!(
            progress.whnf_reductions >= 1,
            "generated case {index} reached its target without exercising reduction"
        );
    }
}

#[test]
fn stable_environment_sensitive_pairs_remain_deferred_after_pure_whnf() {
    let left = decoded(&Expr::const_(name("C"), vec![Level::zero()]));
    let right = decoded(&Expr::const_(name("C"), vec![Level::one()]));
    assert!(matches!(
        def_eq(
            &left,
            &right,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::Deferred {
            need: fln_checker::defeq::DefEqDeferred {
                left_class: ExpressionClass::Constant,
                right_class: ExpressionClass::Constant,
                ..
            },
            progress: fln_checker::defeq::DefEqProgress {
                normalizations: 2,
                whnf_reductions: 0,
                ..
            },
        }
    ));

    let projection = decoded(&Expr::proj(
        name("UnknownStructure"),
        0,
        constant("scrutinee"),
    ));
    let field = decoded(&constant("field"));
    assert!(matches!(
        def_eq(
            &projection,
            &field,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::Deferred {
            need: fln_checker::defeq::DefEqDeferred {
                left_class: ExpressionClass::Projection,
                right_class: ExpressionClass::Constant,
                ..
            },
            ..
        }
    ));
}

#[test]
fn eager_safe_definition_delta_is_visible_to_slow_conversion() {
    let entries = vec![
        definition_entry(
            "safe_alias",
            decoded(&constant("target")),
            ReducibilityHint::Opaque,
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "unsafe_alias",
            decoded(&constant("target")),
            ReducibilityHint::Abbrev,
            DefinitionSafety::Unsafe,
        ),
    ];
    let environment = match ConstantEnvironment::build(entries, EnvironmentBudget::unlimited()) {
        EnvironmentOutcome::Complete { environment, .. } => environment,
        other => panic!("constant environment did not build: {other:?}"),
    };
    let context = WhnfContext::new(Vec::new(), Vec::new(), environment);

    let progress = slow_equal(
        &decoded(&constant("safe_alias")),
        &decoded(&constant("target")),
        &context,
    );
    assert_eq!(progress.whnf_reductions, 1);
    assert!(progress.normalizations >= 1);

    assert!(matches!(
        def_eq(
            &decoded(&constant("unsafe_alias")),
            &decoded(&constant("target")),
            &context,
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::Deferred {
            need: fln_checker::defeq::DefEqDeferred {
                left_class: ExpressionClass::Constant,
                right_class: ExpressionClass::Constant,
                ..
            },
            progress: fln_checker::defeq::DefEqProgress {
                whnf_reductions: 0,
                ..
            },
        }
    ));
}

#[test]
fn lazy_delta_orders_by_height_and_unfolds_both_sides_only_on_a_tie() {
    let context = definition_context(vec![
        definition_entry(
            "short",
            decoded(&constant("terminal")),
            ReducibilityHint::Regular(1),
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "tall",
            decoded(&constant("short")),
            ReducibilityHint::Regular(10),
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "equal_left",
            decoded(&constant("terminal")),
            ReducibilityHint::Regular(4),
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "equal_right",
            decoded(&constant("terminal")),
            ReducibilityHint::Regular(4),
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "opaque",
            decoded(&constant("terminal")),
            ReducibilityHint::Opaque,
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "regular_to_opaque",
            decoded(&constant("opaque")),
            ReducibilityHint::Regular(9),
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "abbrev_to_short",
            decoded(&constant("short")),
            ReducibilityHint::Abbrev,
            DefinitionSafety::Safe,
        ),
    ]);

    for (left, right) in [
        ("tall", "short"),
        ("regular_to_opaque", "opaque"),
        ("abbrev_to_short", "short"),
    ] {
        let progress = slow_equal(
            &decoded(&constant(left)),
            &decoded(&constant(right)),
            &context,
        );
        assert_eq!(
            progress.delta_unfolds, 1,
            "the greater-height side must close {left} against {right} in one delta step"
        );
    }

    let tied = slow_equal(
        &decoded(&constant("equal_left")),
        &decoded(&constant("equal_right")),
        &context,
    );
    assert_eq!(
        tied.delta_unfolds, 2,
        "equal heights must unfold both safe definition heads"
    );
}

/// The pin's lazy delta step reduces a projection application before it
/// unfolds a constant on the other side (vendored `type_checker.cpp:903-928`).
/// `S.0 inst payload` against `step payload`, with `inst := MkS step`: the
/// projection reduces to `step payload` and the pair closes on the one unfold
/// of `inst`. `step` stands for `Nat.add`, whose unfolding walks its
/// structural recursion (`Char.succ?_eq._proof_1_13`); it must never unfold,
/// whichever of the two definitions is taller.
#[test]
fn lazy_delta_reduces_a_projection_before_unfolding_the_other_side() {
    for (step_height, inst_height) in [(5, 1), (2, 2), (1, 5)] {
        let context = projection_context(
            vec![
                definition_entry(
                    "step",
                    decoded(&constant("terminal")),
                    ReducibilityHint::Regular(step_height),
                    DefinitionSafety::Safe,
                ),
                definition_entry(
                    "inst",
                    decoded(&Expr::app(constant("MkS"), constant("step"))),
                    ReducibilityHint::Regular(inst_height),
                    DefinitionSafety::Safe,
                ),
            ],
            vec![ProjectionRule::new(
                checker_name("S"),
                checker_name("MkS"),
                0,
            )],
        );
        let step = decoded(&Expr::app(constant("step"), constant("payload")));
        let projected = decoded(&Expr::app(
            Expr::proj(name("S"), 0, constant("inst")),
            constant("payload"),
        ));
        for (left, right) in [(&step, &projected), (&projected, &step)] {
            let progress = slow_equal(left, right, &context);
            assert_eq!(
                progress.delta_unfolds, 1,
                "heights step={step_height} inst={inst_height}: only `inst` may unfold"
            );
        }
    }
}

#[test]
fn generated_height_permutations_close_by_unfolding_only_the_taller_alias() {
    const CASES: usize = 320;
    let mut entries = Vec::new();
    for index in 0..CASES {
        let lower = format!("generated_lower_{index}");
        let higher = format!("generated_higher_{index}");
        let terminal = format!("generated_terminal_{index}");
        let lower_height = (index % 23) as u32;
        entries.push(definition_entry(
            lower.clone(),
            decoded(&constant(terminal)),
            ReducibilityHint::Regular(lower_height),
            DefinitionSafety::Safe,
        ));
        entries.push(definition_entry(
            higher,
            decoded(&constant(lower)),
            if index % 7 == 0 {
                ReducibilityHint::Abbrev
            } else {
                ReducibilityHint::Regular(lower_height.saturating_add(1))
            },
            DefinitionSafety::Safe,
        ));
    }
    let context = definition_context(entries);
    for index in 0..CASES {
        let progress = slow_equal(
            &decoded(&constant(format!("generated_higher_{index}"))),
            &decoded(&constant(format!("generated_lower_{index}"))),
            &context,
        );
        assert_eq!(
            progress.delta_unfolds, 1,
            "generated height ordering drifted at case {index}"
        );
    }
}

#[test]
fn lazy_delta_finds_safe_definition_heads_under_application_spines() {
    let context = definition_context(vec![definition_entry(
        "apply_identity",
        decoded(&identity()),
        ReducibilityHint::Opaque,
        DefinitionSafety::Safe,
    )]);
    let payload = decoded(&constant("application_payload"));
    let application = decoded(&Expr::app(
        constant("apply_identity"),
        constant("application_payload"),
    ));
    let progress = slow_equal(&application, &payload, &context);
    assert_eq!(progress.delta_unfolds, 1);
    assert!(
        progress.whnf_reductions >= 2,
        "one delta step must continue through the exposed beta redex"
    );
}

/// Lazy delta tries the same-head shortcut at every unfolding step. When a
/// chain of regular definitions keeps the same arguments from step to step, as
/// `List.merge` -> `List.merge._unary` -> `WellFounded.fix` does, one conversion
/// puts the same argument pair to the shortcut again and again. It must answer
/// that pair once: the Init frontier's `mergeSort_zipIdx.go._unary` spent its
/// whole 200-million-unit budget re-asking one failing pair.
#[test]
fn a_chain_of_same_head_steps_compares_its_arguments_once() {
    const STEPS: usize = 8;
    const WRAPS: usize = 200;
    let bound = || Expr::bvar(0).expect("bound variable");
    let lambda = |body: Expr| Expr::lam(name("x"), constant("carrier"), body, BinderInfo::Default);
    let step = |index: usize| {
        if index > STEPS {
            constant("base")
        } else {
            constant(format!("step_{index}"))
        }
    };
    // `slow y` unfolds to a `wrap` tower `WRAPS` deep, so comparing `slow a`
    // with `slow b` walks the whole tower before the leaves disagree.
    let tower = (0..WRAPS).fold(bound(), |inner, _| Expr::app(constant("wrap"), inner));
    let mut entries = vec![
        definition_entry(
            "slow",
            decoded(&lambda(tower)),
            ReducibilityHint::Regular(1),
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "base",
            decoded(&lambda(bound())),
            ReducibilityHint::Regular(1),
            DefinitionSafety::Safe,
        ),
    ];
    for index in 1..=STEPS {
        entries.push(definition_entry(
            format!("step_{index}"),
            decoded(&lambda(Expr::app(step(index + 1), bound()))),
            ReducibilityHint::Regular(u32::try_from(STEPS + 2 - index).expect("small height")),
            DefinitionSafety::Safe,
        ));
    }
    let context = definition_context(entries);
    let a = Expr::app(constant("slow"), constant("a"));
    let b = Expr::app(constant("slow"), constant("b"));
    let cost = |left: &Expr, right: &Expr| -> u64 {
        match def_eq(
            &decoded(left),
            &decoded(right),
            &context,
            DefEqBudget::unlimited(),
        ) {
            DefEqOutcome::NotEqual { progress, .. } | DefEqOutcome::Deferred { progress, .. } => {
                progress.slow_comparisons
            }
            other => panic!("`slow a` and `slow b` must not convert: {other:?}"),
        }
    };

    let one_pair = cost(&a, &b);
    let from = |index: usize| {
        cost(
            &Expr::app(step(index), a.clone()),
            &Expr::app(step(index), b.clone()),
        )
    };
    let four_more_steps = from(1).saturating_sub(from(1 + STEPS / 2));
    assert!(
        one_pair > 2 * u64::try_from(WRAPS).expect("small"),
        "the pair must be expensive for this test to mean anything: {one_pair}"
    );
    assert!(
        four_more_steps < one_pair,
        "four more same-head steps cost {four_more_steps} slow comparisons, more than one \
         comparison of their shared arguments ({one_pair}): the pair was compared again"
    );
}

#[test]
fn lazy_delta_resources_cancellation_and_recursion_are_typed_and_recoverable() {
    let context = definition_context(vec![
        definition_entry(
            "loop",
            decoded(&constant("loop")),
            ReducibilityHint::Regular(5),
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "short",
            decoded(&constant("terminal")),
            ReducibilityHint::Regular(1),
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "tall",
            decoded(&constant("short")),
            ReducibilityHint::Regular(10),
            DefinitionSafety::Safe,
        ),
    ]);
    let loop_term = decoded(&constant("loop"));
    let terminal = decoded(&constant("terminal"));
    assert!(matches!(
        def_eq(
            &loop_term,
            &terminal,
            &context,
            DefEqBudget::new(
                QuickDefEqBudget::unlimited(),
                u64::MAX,
                8,
                u64::MAX,
                u64::MAX,
                WhnfBudget::unlimited(),
            ),
        ),
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::Normalizations,
            allowed: 8,
            observed: 9,
            progress: fln_checker::defeq::DefEqProgress {
                delta_unfolds: 2,
                ..
            },
        })
    ));

    let tall = decoded(&constant("tall"));
    let short = decoded(&constant("short"));
    let mut saw_delta_cancellation = false;
    for cancel_at in 1_u64..=128 {
        let mut polls = 0_u64;
        let interrupted = def_eq_with(&tall, &short, &context, DefEqBudget::unlimited(), || {
            polls = polls.saturating_add(1);
            polls >= cancel_at
        });
        if matches!(
            interrupted,
            DefEqOutcome::Inconclusive(DefEqStop::Whnf {
                stop: WhnfStop::DefinitionInstantiation {
                    stop: fln_checker::term::TermStop::Cancelled { .. },
                    ..
                },
                ..
            })
        ) {
            saw_delta_cancellation = true;
            break;
        }
    }
    assert!(
        saw_delta_cancellation,
        "cancellation must be observable inside a selected lazy-delta step"
    );

    let recovered = slow_equal(&tall, &short, &context);
    assert_eq!(recovered.delta_unfolds, 1);
}

#[test]
fn exact_function_eta_is_symmetric_and_shifts_outer_bounds() {
    let function = decoded(&constant("eta_function"));
    let contracted = decoded(&eta(constant("eta_function")));
    let left_progress = slow_equal(&contracted, &function, &WhnfContext::default());
    let right_progress = slow_equal(&function, &contracted, &WhnfContext::default());
    assert_eq!(left_progress, right_progress);
    assert!(left_progress.slow_comparisons > 0);
    assert_eq!(left_progress.delta_unfolds, 0);

    let shifted = decoded(&Expr::lam(
        name("shifted"),
        Expr::sort(Level::zero()),
        Expr::app(
            Expr::bvar(1).expect("outer variable under eta binder"),
            Expr::bvar(0).expect("eta argument"),
        ),
        BinderInfo::Default,
    ));
    let outside = decoded(&Expr::bvar(0).expect("outer variable"));
    assert!(matches!(
        def_eq(
            &shifted,
            &outside,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::Equal(_)
    ));
}

#[test]
fn eta_virtual_binder_tracks_nested_scope_names_styles_and_universes() {
    let universe = parameter("eta_u");
    let equivalent = Level::max(universe.clone(), Level::zero()).expect("shallow equivalent level");
    let inside_nested = Expr::lam(
        name("inside_name"),
        Expr::sort(universe.clone()),
        Expr::app(
            Expr::bvar(0).expect("nested local"),
            Expr::bvar(2).expect("outer variable beyond eta binder"),
        ),
        BinderInfo::Default,
    );
    let outside_nested = Expr::lam(
        name("outside_name"),
        Expr::sort(equivalent.clone()),
        Expr::app(
            Expr::bvar(0).expect("nested local"),
            Expr::bvar(1).expect("outer variable"),
        ),
        BinderInfo::Implicit,
    );
    let inside_function = Expr::app(Expr::const_(name("EtaWrap"), vec![universe]), inside_nested);
    let outside_function = Expr::app(
        Expr::const_(name("EtaWrap"), vec![equivalent]),
        outside_nested,
    );
    let progress = slow_equal(
        &decoded(&eta(inside_function)),
        &decoded(&outside_function),
        &WhnfContext::default(),
    );
    assert!(progress.slow_comparisons > 10);

    let dependent_function = Expr::app(
        constant("EtaWrap"),
        Expr::lam(
            name("nested"),
            Expr::sort(Level::zero()),
            Expr::bvar(1).expect("consumed eta binder"),
            BinderInfo::Default,
        ),
    );
    let independent_function = Expr::app(
        constant("EtaWrap"),
        Expr::lam(
            name("nested"),
            Expr::sort(Level::zero()),
            Expr::bvar(0).expect("nested local"),
            BinderInfo::Default,
        ),
    );
    assert!(matches!(
        def_eq(
            &decoded(&eta(dependent_function)),
            &decoded(&independent_function),
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::Deferred {
            need: fln_checker::defeq::DefEqDeferred {
                left_class: ExpressionClass::Lambda,
                right_class: ExpressionClass::Apply,
                ..
            },
            ..
        }
    ));
}

#[test]
fn eta_virtual_binder_covers_every_checker_wire_constructor() {
    let function = eta_all_wire_variants();
    let progress = slow_equal(
        &decoded(&eta(function.clone())),
        &decoded(&function),
        &WhnfContext::default(),
    );
    assert!(progress.slow_comparisons > 20);
    assert_eq!(progress.delta_unfolds, 0);
}

#[test]
fn eta_gate_misses_and_structural_mismatches_remain_deferred() {
    let function = constant("eta_gate_function");
    let cases = [
        (
            Expr::lam(
                name("wrong_body"),
                Expr::sort(Level::zero()),
                function.clone(),
                BinderInfo::Default,
            ),
            function.clone(),
        ),
        (
            Expr::lam(
                name("wrong_argument"),
                Expr::sort(Level::zero()),
                Expr::app(function.clone(), Expr::bvar(1).expect("non-eta argument")),
                BinderInfo::Default,
            ),
            function.clone(),
        ),
        (
            Expr::lam(
                name("metadata_argument"),
                Expr::sort(Level::zero()),
                Expr::app(
                    function.clone(),
                    Expr::mdata(
                        KVMap::new(),
                        Expr::bvar(1).expect("metadata cannot hide a non-eta argument"),
                    ),
                ),
                BinderInfo::Default,
            ),
            function.clone(),
        ),
        (eta(function), constant("different_function")),
    ];

    for (index, (left, right)) in cases.into_iter().enumerate() {
        assert!(
            matches!(
                def_eq(
                    &decoded(&left),
                    &decoded(&right),
                    &WhnfContext::default(),
                    DefEqBudget::unlimited(),
                ),
                DefEqOutcome::Deferred { .. }
            ),
            "eta gate miss {index} became decisive"
        );
    }
}

#[test]
fn eta_comparison_limits_cancellation_and_recovery_are_exact() {
    let mut function = constant("eta_budget_head");
    for index in 0..64 {
        function = Expr::app(function, constant(format!("eta_budget_{index}")));
    }
    let contracted = decoded(&eta(function.clone()));
    let outside = decoded(&function);
    let full = slow_equal(&contracted, &outside, &WhnfContext::default());

    let wrong_argument = decoded(&Expr::lam(
        name("wrong_argument"),
        Expr::sort(Level::zero()),
        Expr::app(
            function,
            Expr::bvar(1).expect("non-eta argument for comparison floor"),
        ),
        BinderInfo::Default,
    ));
    let prefix = match def_eq(
        &wrong_argument,
        &outside,
        &WhnfContext::default(),
        DefEqBudget::unlimited(),
    ) {
        DefEqOutcome::Deferred { progress, .. } => progress,
        other => panic!("wrong eta argument did not defer: {other:?}"),
    };
    assert!(full.slow_comparisons > prefix.slow_comparisons);

    let budget = |max_slow_comparisons| {
        DefEqBudget::new(
            QuickDefEqBudget::unlimited(),
            max_slow_comparisons,
            u64::MAX,
            u64::MAX,
            u64::MAX,
            WhnfBudget::unlimited(),
        )
    };
    let allowed = full.slow_comparisons - 1;
    assert!(matches!(
        def_eq(
            &contracted,
            &outside,
            &WhnfContext::default(),
            budget(allowed),
        ),
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::SlowComparisons,
            allowed: actual_allowed,
            observed,
            progress,
        }) if actual_allowed == allowed
            && observed == allowed + 1
            && progress.slow_comparisons == allowed
    ));
    assert_eq!(
        match def_eq(
            &contracted,
            &outside,
            &WhnfContext::default(),
            budget(full.slow_comparisons),
        ) {
            DefEqOutcome::Equal(progress) => progress,
            other => panic!("exact eta comparison budget did not pass: {other:?}"),
        },
        full
    );

    let mut saw_eta_cancellation = false;
    for cancel_at in 1_u64..=4_096 {
        let mut polls = 0_u64;
        let interrupted = def_eq_with(
            &contracted,
            &outside,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
            || {
                polls = polls.saturating_add(1);
                polls >= cancel_at
            },
        );
        if matches!(
            interrupted,
            DefEqOutcome::Inconclusive(DefEqStop::Cancelled { progress, .. })
                if progress.slow_comparisons > prefix.slow_comparisons
                    && progress.slow_comparisons < full.slow_comparisons
        ) {
            saw_eta_cancellation = true;
            break;
        }
    }
    assert!(
        saw_eta_cancellation,
        "cancellation never reached the virtual-binder comparison"
    );
    assert_eq!(
        slow_equal(&contracted, &outside, &WhnfContext::default()),
        full
    );
}

#[test]
fn eta_virtual_bound_index_has_an_exact_intrinsic_boundary() {
    const MAX_INDEX: u32 = (1 << 20) - 2;
    let contracted = decoded(&eta(
        Expr::bvar(MAX_INDEX).expect("last checker-owned bound index")
    ));
    let exact_outside =
        decoded(&Expr::bvar(MAX_INDEX - 1).expect("last shiftable checker-owned bound index"));
    assert!(matches!(
        def_eq(
            &contracted,
            &exact_outside,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::Equal(_)
    ));

    let overflowing_outside =
        decoded(&Expr::bvar(MAX_INDEX).expect("last checker-owned bound index"));
    assert!(matches!(
        def_eq(
            &contracted,
            &overflowing_outside,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::BoundIndex,
            allowed,
            observed,
            ..
        }) if allowed == u64::from(MAX_INDEX) && observed == allowed + 1
    ));
}

#[test]
fn nat_offsets_close_zero_successors_and_a_terminal_mismatch_exactly() {
    let context = WhnfContext::default();
    let zero = decoded(&nat_zero());
    let literal_zero = decoded(&nat_literal(0));
    let zero_progress = slow_equal(&zero, &literal_zero, &context);
    assert_eq!(zero_progress.nat_offset_steps, 0);
    assert_eq!(zero_progress.materialized_arena_nodes, 0);

    for (left, right) in [
        (nat_literal(1), nat_succ(nat_zero())),
        (nat_succ(nat_zero()), nat_literal(1)),
        (nat_succ(nat_literal(4)), nat_literal(5)),
        (nat_literal(5), nat_succ(nat_literal(4))),
    ] {
        let progress = slow_equal(&decoded(&left), &decoded(&right), &context);
        assert_eq!(progress.nat_offset_steps, 1);
        assert_eq!(progress.materialized_arena_nodes, 1);
    }

    assert!(matches!(
        def_eq(
            &decoded(&nat_literal(2)),
            &decoded(&nat_succ(nat_zero())),
            &context,
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::NotEqual {
            mismatch: DefEqMismatch::NatOffsets { .. },
            progress: fln_checker::defeq::DefEqProgress {
                nat_offset_steps: 1,
                ..
            },
        }
    ));
    assert!(matches!(
        def_eq(
            &decoded(&nat_zero()),
            &decoded(&nat_succ(constant("arbitrary_predecessor"))),
            &context,
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::Deferred { .. }
    ));
}

#[test]
fn generated_nat_offset_orientations_match_their_direct_predecessors() {
    const CASES: usize = 320;
    for index in 0..CASES {
        let predecessor = (index as u64).saturating_mul(1_000_003).saturating_add(17);
        let literal = nat_literal(predecessor.saturating_add(1));
        let successor = nat_succ(nat_literal(predecessor));
        let (left, right) = if index % 2 == 0 {
            (literal, successor)
        } else {
            (successor, literal)
        };
        let progress = slow_equal(&decoded(&left), &decoded(&right), &WhnfContext::default());
        assert_eq!(
            progress.nat_offset_steps, 1,
            "generated offset orientation drifted at case {index}"
        );
    }
}

#[test]
fn nat_offset_large_limbs_are_direct_and_shape_guards_do_not_fire() {
    let huge = nat_limbs(vec![0, 1]);
    let huge_predecessor = nat_limbs(vec![u64::MAX]);
    let progress = slow_equal(
        &decoded(&huge),
        &decoded(&nat_succ(huge_predecessor)),
        &WhnfContext::default(),
    );
    assert_eq!(progress.nat_offset_steps, 1);
    assert_eq!(progress.nat_offset_limb_steps, 3);
    assert_eq!(progress.materialized_arena_nodes, 1);
    assert_eq!(progress.materialized_owned_units, 2);

    let zero_with_level = Expr::const_(qualified("Nat", "zero"), vec![Level::zero()]);
    let succ_with_level = Expr::app(
        Expr::const_(qualified("Nat", "succ"), vec![Level::zero()]),
        nat_zero(),
    );
    let over_applied = Expr::app(nat_succ(nat_zero()), constant("extra"));
    for guarded in [
        zero_with_level,
        succ_with_level,
        over_applied,
        constant("Nat.zero"),
    ] {
        assert!(matches!(
            def_eq(
                &decoded(&guarded),
                &decoded(&nat_literal(0)),
                &WhnfContext::default(),
                DefEqBudget::unlimited(),
            ),
            DefEqOutcome::Deferred { .. }
        ));
    }
}

#[test]
fn delta_exposed_nat_offsets_rerun_before_the_next_definition_step() {
    let context = definition_context(vec![
        definition_entry(
            "two",
            decoded(&nat_literal(2)),
            ReducibilityHint::Regular(8),
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "zero_alias",
            decoded(&nat_literal(0)),
            ReducibilityHint::Abbrev,
            DefinitionSafety::Safe,
        ),
    ]);

    // A closed successor chain is a `reduce_nat` candidate, and the pin tries
    // that before every delta step: the chain collapses to `2` and no offset
    // is ever peeled. Two reductions, because the outer successor's operand
    // WHNF reduces the inner `Nat.succ Nat.zero` first.
    let two = slow_equal(
        &decoded(&constant("two")),
        &decoded(&nat_succ(nat_succ(nat_zero()))),
        &context,
    );
    assert_eq!(two.delta_unfolds, 1);
    assert_eq!(two.nat_offset_steps, 0);
    assert_eq!(two.nat_reductions, 2);

    // The same chain over a let-bound free variable is outside `reduce_nat`
    // (the pin requires both sides free of `fvar`s, bound or not), so the
    // delta step is what exposes the offsets, and both peels must run before
    // the zeta step that finally reaches `Nat.zero`.
    let open_context = WhnfContext::new(
        vec![FreeBinding::new(checker_name("x"), decoded(&nat_zero()))],
        Vec::new(),
        match ConstantEnvironment::build(
            vec![definition_entry(
                "two",
                decoded(&nat_literal(2)),
                ReducibilityHint::Regular(8),
                DefinitionSafety::Safe,
            )],
            EnvironmentBudget::unlimited(),
        ) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("constant environment did not build: {other:?}"),
        },
    );
    let exposed = slow_equal(
        &decoded(&constant("two")),
        &decoded(&nat_succ(nat_succ(Expr::fvar(FVarId(name("x")))))),
        &open_context,
    );
    assert_eq!(exposed.delta_unfolds, 1);
    assert_eq!(exposed.nat_offset_steps, 2);
    assert_eq!(exposed.nat_reductions, 0);

    let zero = slow_equal(
        &decoded(&constant("zero_alias")),
        &decoded(&nat_zero()),
        &context,
    );
    assert_eq!(zero.delta_unfolds, 1);
    assert_eq!(zero.nat_offset_steps, 0);
}

#[test]
fn nat_offset_materialization_resources_cancellation_and_recovery_are_exact() {
    const LIMBS: usize = 64;
    let mut value_limbs = vec![0; LIMBS];
    value_limbs[LIMBS - 1] = 1;
    let predecessor_limbs = vec![u64::MAX; LIMBS - 1];
    let value = decoded(&nat_limbs(value_limbs));
    let successor = decoded(&nat_succ(nat_limbs(predecessor_limbs)));

    let budget = |nodes, owned| {
        DefEqBudget::new(
            QuickDefEqBudget::unlimited(),
            u64::MAX,
            u64::MAX,
            nodes,
            owned,
            WhnfBudget::unlimited(),
        )
    };
    assert!(matches!(
        def_eq(
            &value,
            &successor,
            &WhnfContext::default(),
            budget(0, u64::MAX),
        ),
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::MaterializedArenaNodes,
            allowed: 0,
            observed: 1,
            progress: fln_checker::defeq::DefEqProgress {
                materialized_arena_nodes: 0,
                materialized_owned_units: 0,
                ..
            },
        })
    ));
    assert!(matches!(
        def_eq(
            &value,
            &successor,
            &WhnfContext::default(),
            budget(u64::MAX, LIMBS as u64 - 1),
        ),
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::MaterializedOwnedUnits,
            allowed,
            observed,
            progress: fln_checker::defeq::DefEqProgress {
                materialized_arena_nodes: 0,
                materialized_owned_units: 0,
                ..
            },
        }) if allowed == LIMBS as u64 - 1 && observed == LIMBS as u64
    ));

    let exact = match def_eq(
        &value,
        &successor,
        &WhnfContext::default(),
        budget(1, LIMBS as u64),
    ) {
        DefEqOutcome::Equal(progress) => progress,
        other => panic!("exact Nat offset materialization budget did not pass: {other:?}"),
    };
    assert_eq!(exact.materialized_arena_nodes, 1);
    assert_eq!(exact.materialized_owned_units, LIMBS as u64);

    let mut saw_copy_cancellation = false;
    for cancel_at in 1_u64..=512 {
        let mut polls = 0_u64;
        let interrupted = def_eq_with(
            &value,
            &successor,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
            || {
                polls = polls.saturating_add(1);
                polls >= cancel_at
            },
        );
        if matches!(
            interrupted,
            DefEqOutcome::Inconclusive(DefEqStop::Cancelled {
                progress: fln_checker::defeq::DefEqProgress {
                    nat_offset_limb_steps,
                    materialized_arena_nodes: 0,
                    materialized_owned_units: 0,
                    ..
                },
                ..
            }) if nat_offset_limb_steps > LIMBS as u64
        ) {
            saw_copy_cancellation = true;
            break;
        }
    }
    assert!(
        saw_copy_cancellation,
        "cancellation must be observable after predecessor copying begins"
    );
    let recovered = slow_equal(&value, &successor, &WhnfContext::default());
    assert_eq!(recovered.materialized_arena_nodes, 1);
    assert_eq!(recovered.materialized_owned_units, LIMBS as u64);
}

#[test]
fn rigid_negative_can_be_discovered_after_pure_reduction() {
    let one = Expr::lit(Literal::Nat(NatLit::from_u64(1)));
    let two = Expr::lit(Literal::Nat(NatLit::from_u64(2)));
    let reduced_one = decoded(&Expr::app(
        Expr::lam(
            Name::anonymous(),
            Expr::sort(Level::zero()),
            one,
            BinderInfo::Default,
        ),
        constant("ignored"),
    ));
    assert!(matches!(
        def_eq(
            &reduced_one,
            &decoded(&two),
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::NotEqual {
            mismatch: DefEqMismatch::NatLiterals { .. },
            progress: fln_checker::defeq::DefEqProgress {
                whnf_reductions: 1,
                ..
            },
        }
    ));
}

#[test]
fn slow_resources_refusals_and_cancellation_are_typed_and_recoverable() {
    let payload = constant("payload");
    let beta = decoded(&Expr::app(identity(), payload.clone()));
    let value = decoded(&payload);

    let no_comparisons = DefEqBudget::new(
        QuickDefEqBudget::unlimited(),
        0,
        u64::MAX,
        u64::MAX,
        u64::MAX,
        WhnfBudget::unlimited(),
    );
    assert!(matches!(
        def_eq(&beta, &value, &WhnfContext::default(), no_comparisons,),
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::SlowComparisons,
            allowed: 0,
            observed: 1,
            ..
        })
    ));

    let identical = decoded(&constant("identical"));
    assert!(matches!(
        def_eq(
            &identical,
            &identical,
            &WhnfContext::default(),
            no_comparisons,
        ),
        DefEqOutcome::Equal(fln_checker::defeq::DefEqProgress {
            quick_comparisons: 1,
            slow_comparisons: 0,
            normalizations: 0,
            ..
        })
    ));

    let no_normalizations = DefEqBudget::new(
        QuickDefEqBudget::unlimited(),
        u64::MAX,
        0,
        u64::MAX,
        u64::MAX,
        WhnfBudget::unlimited(),
    );
    assert!(matches!(
        def_eq(&beta, &value, &WhnfContext::default(), no_normalizations,),
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::Normalizations,
            allowed: 0,
            observed: 1,
            ..
        })
    ));

    let no_materialized_nodes = DefEqBudget::new(
        QuickDefEqBudget::unlimited(),
        u64::MAX,
        u64::MAX,
        0,
        u64::MAX,
        WhnfBudget::unlimited(),
    );
    assert!(matches!(
        def_eq(
            &beta,
            &value,
            &WhnfContext::default(),
            no_materialized_nodes,
        ),
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::MaterializedArenaNodes,
            allowed: 0,
            observed: 1,
            ..
        })
    ));

    let no_materialized_units = DefEqBudget::new(
        QuickDefEqBudget::unlimited(),
        u64::MAX,
        u64::MAX,
        u64::MAX,
        0,
        WhnfBudget::unlimited(),
    );
    assert!(matches!(
        def_eq(
            &beta,
            &value,
            &WhnfContext::default(),
            no_materialized_units,
        ),
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::MaterializedOwnedUnits,
            allowed: 0,
            observed,
            ..
        }) if observed > 0
    ));

    let nested_left = decoded(&Expr::app(
        Expr::app(identity(), constant("function")),
        Expr::app(identity(), constant("argument")),
    ));
    let nested_right = decoded(&Expr::app(constant("function"), constant("argument")));
    let one_reduction = DefEqBudget::new(
        QuickDefEqBudget::unlimited(),
        u64::MAX,
        u64::MAX,
        u64::MAX,
        u64::MAX,
        WhnfBudget::new(u64::MAX, 1, TermBudget::unlimited()),
    );
    assert!(matches!(
        def_eq(
            &nested_left,
            &nested_right,
            &WhnfContext::default(),
            one_reduction,
        ),
        DefEqOutcome::Inconclusive(DefEqStop::Whnf {
            side: DefEqSide::Left,
            stop: WhnfStop::Resource {
                limit: WhnfLimit::Reductions,
                allowed: 0,
                observed: 1,
                ..
            },
            ..
        })
    ));

    let duplicate_context = WhnfContext::new(
        vec![
            FreeBinding::new(checker_name("x"), decoded(&constant("first"))),
            FreeBinding::new(checker_name("x"), decoded(&constant("second"))),
        ],
        Vec::new(),
        ConstantEnvironment::empty(),
    );
    let free = decoded(&Expr::fvar(FVarId(name("x"))));
    assert!(matches!(
        def_eq(
            &free,
            &decoded(&constant("first")),
            &duplicate_context,
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::Refused {
            side: DefEqSide::Left,
            refusal: WhnfRefusal::DuplicateFreeBinding {
                first: 0,
                second: 1,
            },
            ..
        }
    ));

    let mut polls = 0_u64;
    assert!(matches!(
        def_eq_with(
            &beta,
            &value,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
            || {
                polls = polls.saturating_add(1);
                polls >= 3
            },
        ),
        DefEqOutcome::Inconclusive(DefEqStop::Cancelled {
            polls: 1,
            progress: fln_checker::defeq::DefEqProgress {
                quick_comparisons: 1,
                slow_comparisons: 0,
                ..
            },
        })
    ));

    assert!(matches!(
        def_eq(
            &beta,
            &value,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::Equal(_)
    ));
}

#[test]
fn resource_and_cancellation_are_typed_nonanswers_with_exact_recovery() {
    let simple = decoded(&constant("simple"));
    assert_eq!(
        quick_def_eq(&simple, &simple, QuickDefEqBudget::new(0, u64::MAX)),
        QuickDefEqOutcome::Inconclusive(QuickDefEqStop::Resource {
            limit: QuickDefEqLimit::Comparisons,
            allowed: 0,
            observed: 1,
            completed_comparisons: 0,
        })
    );

    let sort = decoded(&Expr::sort(Level::zero()));
    assert_eq!(
        quick_def_eq(&sort, &sort, QuickDefEqBudget::new(u64::MAX, 1)),
        QuickDefEqOutcome::Inconclusive(QuickDefEqStop::Resource {
            limit: QuickDefEqLimit::LevelArenaNodes,
            allowed: 1,
            observed: 2,
            completed_comparisons: 0,
        })
    );

    assert_eq!(
        quick_def_eq_with(&simple, &simple, QuickDefEqBudget::unlimited(), || true,),
        QuickDefEqOutcome::Inconclusive(QuickDefEqStop::Cancelled {
            polls: 1,
            completed_comparisons: 0,
        })
    );
    let expected = quick_def_eq(&simple, &simple, QuickDefEqBudget::unlimited());
    let mut polls = 0_u64;
    let interrupted = quick_def_eq_with(&simple, &simple, QuickDefEqBudget::unlimited(), || {
        polls = polls.saturating_add(1);
        polls >= 2
    });
    assert_eq!(
        interrupted,
        QuickDefEqOutcome::Inconclusive(QuickDefEqStop::Cancelled {
            polls: 2,
            completed_comparisons: 0,
        })
    );
    assert_eq!(
        quick_def_eq(&simple, &simple, QuickDefEqBudget::unlimited()),
        expected,
        "a typed non-answer cannot mutate either source or poison recovery"
    );
}

fn deep_application(depth: usize) -> Result<WireExpr, String> {
    let mut writer = CanonWriter::new();
    writer.schema(SCHEMA_EXPR);
    for _ in 0..depth {
        writer.u8(5);
    }
    writer.u8(0);
    writer.u32(0);
    for _ in 0..depth {
        writer.u8(0);
        writer.u32(1);
    }
    let bytes = writer.into_bytes();
    match decode_expr(&bytes, DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(value)) => Ok(value),
        other => Err(format!("deep expression did not decode: {other:?}")),
    }
}

fn write_sort_zero(writer: &mut CanonWriter) {
    writer.u8(3);
    writer.u8(0);
}

fn write_anonymous_lambda_prefix(writer: &mut CanonWriter) {
    writer.u8(6);
    writer.u64(0);
    write_sort_zero(writer);
}

fn write_simple_constant(writer: &mut CanonWriter, component: &str) {
    writer.u8(4);
    writer.u64(1);
    writer.u8(1);
    writer.str(component);
    writer.u64(0);
}

fn write_deep_eta_function(writer: &mut CanonWriter, depth: usize) {
    writer.u8(5);
    write_simple_constant(writer, "DeepEtaWrap");
    for _ in 0..depth {
        write_anonymous_lambda_prefix(writer);
    }
    writer.u8(0);
    writer.u32(0);
    for _ in 0..depth {
        writer.u8(0);
    }
}

fn deep_eta_terms(depth: usize) -> Result<(WireExpr, WireExpr), String> {
    let mut contracted = CanonWriter::new();
    contracted.schema(SCHEMA_EXPR);
    write_anonymous_lambda_prefix(&mut contracted);
    contracted.u8(5);
    write_deep_eta_function(&mut contracted, depth);
    contracted.u8(0);
    contracted.u32(0);
    contracted.u8(0);

    let mut outside = CanonWriter::new();
    outside.schema(SCHEMA_EXPR);
    write_deep_eta_function(&mut outside, depth);

    let decode = |bytes: Vec<u8>| match decode_expr(&bytes, DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(value)) => Ok(value),
        other => Err(format!("deep eta expression did not decode: {other:?}")),
    };
    Ok((
        decode(contracted.into_bytes())?,
        decode(outside.into_bytes())?,
    ))
}

fn deep_eta_child() -> Result<(), String> {
    const DEPTH: usize = 50_000;
    let (contracted, outside) = deep_eta_terms(DEPTH)?;
    match def_eq(
        &contracted,
        &outside,
        &WhnfContext::default(),
        DefEqBudget::unlimited(),
    ) {
        DefEqOutcome::Equal(progress)
            if progress.quick_comparisons == 1
                && progress.slow_comparisons >= DEPTH.saturating_mul(2) as u64
                && progress.delta_unfolds == 0 =>
        {
            Ok(())
        }
        other => Err(format!("deep eta conversion drifted: {other:?}")),
    }
}

#[test]
fn deep_exact_function_eta_fits_a_64k_stack() {
    const CHILD_ENV: &str = "FLN_CHECKER_EXACT_ETA_DEEP_CHILD";
    if std::env::var_os(CHILD_ENV).is_some() {
        let result = std::thread::Builder::new()
            .name("fln-checker-exact-eta-deep".to_owned())
            .stack_size(64 * 1024)
            .spawn(deep_eta_child)
            .expect("spawn bounded-stack eta child thread")
            .join()
            .expect("bounded-stack eta child thread did not panic");
        result.expect("bounded-stack exact eta conversion");
        return;
    }

    let executable = std::env::current_exe().expect("current test executable");
    let output = Command::new(executable)
        .env(CHILD_ENV, "1")
        .args([
            "--exact",
            "deep_exact_function_eta_fits_a_64k_stack",
            "--nocapture",
        ])
        .output()
        .expect("run bounded-stack eta child process");
    assert!(
        output.status.success(),
        "bounded-stack eta child failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn deep_child() -> Result<(), String> {
    const DEPTH: usize = 50_000;
    let left = deep_application(DEPTH)?;
    let right = deep_application(DEPTH)?;
    match quick_def_eq(&left, &right, QuickDefEqBudget::unlimited()) {
        QuickDefEqOutcome::Equal(QuickDefEqResult { comparisons })
            if comparisons == DEPTH.saturating_mul(2).saturating_add(1) as u64 =>
        {
            Ok(())
        }
        other => Err(format!("deep quick equality drifted: {other:?}")),
    }
}

#[test]
fn deep_quick_equality_fits_a_64k_stack() {
    const CHILD_ENV: &str = "FLN_CHECKER_DEFEQ_DEEP_CHILD";
    if std::env::var_os(CHILD_ENV).is_some() {
        let result = std::thread::Builder::new()
            .name("fln-checker-defeq-deep".to_owned())
            .stack_size(64 * 1024)
            .spawn(deep_child)
            .expect("spawn bounded-stack child thread")
            .join()
            .expect("bounded-stack child thread did not panic");
        result.expect("bounded-stack quick equality");
        return;
    }

    let executable = std::env::current_exe().expect("current test executable");
    let output = Command::new(executable)
        .env(CHILD_ENV, "1")
        .args([
            "--exact",
            "deep_quick_equality_fits_a_64k_stack",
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

fn deep_slow_child() -> Result<(), String> {
    const DEPTH: usize = 50_000;
    let binding_value = deep_application(DEPTH)?;
    let right = deep_application(DEPTH)?;
    let left = decoded(&Expr::fvar(FVarId(name("deep_free"))));
    let context = WhnfContext::new(
        vec![FreeBinding::new(checker_name("deep_free"), binding_value)],
        Vec::new(),
        ConstantEnvironment::empty(),
    );
    match def_eq(&left, &right, &context, DefEqBudget::unlimited()) {
        DefEqOutcome::Equal(progress)
            if progress.quick_comparisons == 1
                // Pair comparisons (2n + 4) plus one charged spine visit for
                // each application and its head on both sides (2n + 2).
                && progress.slow_comparisons
                    == DEPTH.saturating_mul(4).saturating_add(6) as u64
                && progress.normalizations == 2
                && progress.whnf_reductions == 1
                // Only the beta-reducing left side materializes (DEPTH*2+1 nodes);
                // the already-core right spine skips copying entirely.
                && progress.materialized_arena_nodes
                    == DEPTH.saturating_mul(2).saturating_add(1) as u64 =>
        {
            Ok(())
        }
        other => Err(format!("deep pure conversion drifted: {other:?}")),
    }
}

#[test]
fn deep_pure_conversion_fits_a_64k_stack() {
    const CHILD_ENV: &str = "FLN_CHECKER_SLOW_DEFEQ_DEEP_CHILD";
    if std::env::var_os(CHILD_ENV).is_some() {
        let result = std::thread::Builder::new()
            .name("fln-checker-slow-defeq-deep".to_owned())
            .stack_size(64 * 1024)
            .spawn(deep_slow_child)
            .expect("spawn bounded-stack child thread")
            .join()
            .expect("bounded-stack child thread did not panic");
        result.expect("bounded-stack pure conversion");
        return;
    }

    let executable = std::env::current_exe().expect("current test executable");
    let output = Command::new(executable)
        .env(CHILD_ENV, "1")
        .args([
            "--exact",
            "deep_pure_conversion_fits_a_64k_stack",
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

fn deep_lazy_delta_child() -> Result<(), String> {
    const DEPTH: usize = 50_000;
    let names: Vec<_> = (0..=DEPTH)
        .map(|index| format!("deep_lazy_definition_{index}"))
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
                        ReducibilityHint::Regular(
                            u32::try_from(DEPTH - index).expect("depth fits u32"),
                        ),
                        DefinitionSafety::Safe,
                        Vec::new(),
                    ),
                ),
            )
        })
        .collect();
    let context = definition_context(entries);
    let left = decoded(&constant(names[0].clone()));
    let right = decoded(&constant(names[DEPTH].clone()));
    match def_eq(&left, &right, &context, DefEqBudget::unlimited()) {
        DefEqOutcome::Equal(progress)
            if progress.quick_comparisons == 1
                && progress.slow_comparisons
                    == DEPTH.saturating_mul(5).saturating_add(1) as u64
                && progress.normalizations == DEPTH.saturating_mul(3) as u64
                && progress.whnf_reductions == DEPTH as u64
                && progress.delta_unfolds == DEPTH as u64
                // Only the DEPTH actual delta-step unfolds materialize; the
                // 2*DEPTH already-core no-op checks skip copying entirely.
                && progress.materialized_arena_nodes == DEPTH as u64 =>
        {
            Ok(())
        }
        other => Err(format!("deep lazy-delta conversion drifted: {other:?}")),
    }
}

#[test]
fn deep_lazy_delta_conversion_fits_a_64k_stack() {
    const CHILD_ENV: &str = "FLN_CHECKER_LAZY_DELTA_DEEP_CHILD";
    if std::env::var_os(CHILD_ENV).is_some() {
        let result = std::thread::Builder::new()
            .name("fln-checker-lazy-delta-deep".to_owned())
            .stack_size(64 * 1024)
            .spawn(deep_lazy_delta_child)
            .expect("spawn bounded-stack lazy-delta child thread")
            .join()
            .expect("bounded-stack lazy-delta child thread did not panic");
        result.expect("bounded-stack lazy-delta conversion");
        return;
    }

    let executable = std::env::current_exe().expect("current test executable");
    let output = Command::new(executable)
        .env(CHILD_ENV, "1")
        .args([
            "--exact",
            "deep_lazy_delta_conversion_fits_a_64k_stack",
            "--nocapture",
        ])
        .output()
        .expect("run bounded-stack lazy-delta child process");
    assert!(
        output.status.success(),
        "bounded-stack lazy-delta child failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn write_nat_constant(writer: &mut CanonWriter, leaf: &str) {
    writer.u8(4);
    writer.u64(2);
    writer.u8(1);
    writer.str("Nat");
    writer.u8(1);
    writer.str(leaf);
    writer.u64(0);
}

fn deep_nat_successors(depth: usize) -> Result<WireExpr, String> {
    let mut writer = CanonWriter::new();
    writer.schema(SCHEMA_EXPR);
    for _ in 0..depth {
        writer.u8(5);
        write_nat_constant(&mut writer, "succ");
    }
    write_nat_constant(&mut writer, "zero");
    match decode_expr(&writer.into_bytes(), DecodeBudget::unlimited()) {
        DecodeOutcome::Complete(Ok(value)) => Ok(value),
        other => Err(format!(
            "deep Nat successor expression did not decode: {other:?}"
        )),
    }
}

fn deep_nat_offset_child() -> Result<(), String> {
    const DEPTH: usize = 50_000;
    let left = deep_nat_successors(DEPTH)?;
    let right = decoded(&nat_literal(DEPTH as u64));
    match def_eq(
        &left,
        &right,
        &WhnfContext::default(),
        DefEqBudget::unlimited(),
    ) {
        DefEqOutcome::Equal(progress)
            if progress.quick_comparisons == 1
                && progress.slow_comparisons
                    == DEPTH.saturating_mul(5).saturating_add(2) as u64
                && progress.normalizations == 0
                && progress.whnf_steps == 0
                && progress.whnf_reductions == 0
                && progress.delta_unfolds == 0
                && progress.nat_offset_steps == DEPTH as u64
                && progress.nat_offset_limb_steps
                    == DEPTH.saturating_mul(2).saturating_sub(1) as u64
                && progress.materialized_arena_nodes == DEPTH as u64
                && progress.materialized_owned_units
                    == DEPTH.saturating_mul(2).saturating_sub(1) as u64 =>
        {
            Ok(())
        }
        other => Err(format!("deep Nat offset conversion drifted: {other:?}")),
    }
}

#[test]
fn deep_nat_offset_conversion_fits_a_64k_stack() {
    const CHILD_ENV: &str = "FLN_CHECKER_NAT_OFFSET_DEEP_CHILD";
    if std::env::var_os(CHILD_ENV).is_some() {
        let result = std::thread::Builder::new()
            .name("fln-checker-nat-offset-deep".to_owned())
            .stack_size(64 * 1024)
            .spawn(deep_nat_offset_child)
            .expect("spawn bounded-stack Nat offset child thread")
            .join()
            .expect("bounded-stack Nat offset child thread did not panic");
        result.expect("bounded-stack Nat offset conversion");
        return;
    }

    let executable = std::env::current_exe().expect("current test executable");
    let output = Command::new(executable)
        .env(CHILD_ENV, "1")
        .args([
            "--exact",
            "deep_nat_offset_conversion_fits_a_64k_stack",
            "--nocapture",
        ])
        .output()
        .expect("run bounded-stack Nat offset child process");
    assert!(
        output.status.success(),
        "bounded-stack Nat offset child failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn defeq_production_code_has_no_primary_semantic_path() {
    let source = include_str!("../src/defeq.rs");
    for forbidden in [
        "fln_core::",
        "TypeChecker",
        "Expr::is_def_eq",
        "Level::is_equiv",
        "fln_kernel",
    ] {
        assert!(
            !source.contains(forbidden),
            "checker quick-defeq source shares forbidden semantic path `{forbidden}`"
        );
    }
}

/// The slow phase's `(Apply, Apply)` arm decomposes by congruence — unless one
/// side is an unreduced beta-redex, whose lambda HEAD can never match the other
/// side's spine head (a telescope local, a constant). Such a pair must route
/// through normalization first. The real pinned `Init.instTransEq_1` body
/// deferred on exactly this exposure (fln-51y8 item 120): the argument's
/// inferred type `(r a) b` against the redex `((λ x. λ h. (r a) x) b) hproof`,
/// which beta-reduces to `(r a) b`.
#[test]
fn a_redex_side_is_normalized_before_spine_congruence() {
    let r = Expr::fvar(FVarId(name("r")));
    let a = Expr::fvar(FVarId(name("a")));
    let b = Expr::fvar(FVarId(name("b")));
    let h_proof = Expr::fvar(FVarId(name("h_proof")));
    let actual = decoded(&Expr::app(Expr::app(r.clone(), a.clone()), b.clone()));
    let redex = decoded(&Expr::app(
        Expr::app(
            Expr::lam(
                name("x"),
                Expr::sort(Level::zero()),
                Expr::lam(
                    name("h"),
                    Expr::sort(Level::zero()),
                    Expr::app(Expr::app(r, a), Expr::bvar(1).expect("x under h")),
                    BinderInfo::Default,
                ),
                BinderInfo::Default,
            ),
            b,
        ),
        h_proof,
    ));
    assert!(matches!(
        def_eq(
            &actual,
            &redex,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
        ),
        DefEqOutcome::Equal(..)
    ));
}

#[test]
fn safe_delta_heads_normalize_whole_applications_before_congruence() {
    let f = Expr::fvar(FVarId(name("f")));
    let x = Expr::fvar(FVarId(name("x")));
    let twice = Expr::lam(
        name("f"),
        Expr::sort(Level::zero()),
        Expr::lam(
            name("x"),
            Expr::sort(Level::zero()),
            Expr::app(
                Expr::bvar(1).unwrap(),
                Expr::app(Expr::bvar(1).unwrap(), Expr::bvar(0).unwrap()),
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let context = definition_context(vec![definition_entry(
        "twice",
        decoded(&twice),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    )]);
    let lhs = decoded(&Expr::app(
        Expr::app(constant("twice"), f.clone()),
        x.clone(),
    ));
    let rhs = decoded(&Expr::app(f.clone(), Expr::app(f, x)));
    assert!(matches!(
        def_eq(&lhs, &rhs, &context, DefEqBudget::unlimited()),
        DefEqOutcome::Equal(_)
    ));
    assert!(matches!(
        def_eq(&rhs, &lhs, &context, DefEqBudget::unlimited()),
        DefEqOutcome::Equal(_)
    ));
}

#[test]
fn quick_argument_mismatches_do_not_reject_erasing_beta_or_delta_functions() {
    let erase = Expr::lam(
        name("x"),
        constant("Nat"),
        nat_literal(7),
        BinderInfo::Default,
    );
    let context = definition_context(vec![definition_entry(
        "erase",
        decoded(&erase),
        ReducibilityHint::Regular(1),
        DefinitionSafety::Safe,
    )]);
    for head in [erase, constant("erase")] {
        let lhs = decoded(&Expr::app(head.clone(), nat_literal(1)));
        let rhs = decoded(&Expr::app(head, nat_literal(2)));
        assert!(matches!(
            quick_def_eq(&lhs, &rhs, QuickDefEqBudget::unlimited()),
            QuickDefEqOutcome::NotEqual { .. }
        ));
        assert!(matches!(
            def_eq(&lhs, &rhs, &context, DefEqBudget::unlimited()),
            DefEqOutcome::Equal(_)
        ));
        assert!(matches!(
            def_eq_with(&lhs, &rhs, &context, DefEqBudget::unlimited(), || true),
            DefEqOutcome::Inconclusive(_)
        ));
    }
    assert!(matches!(
        def_eq(
            &decoded(&nat_literal(1)),
            &decoded(&nat_literal(2)),
            &context,
            DefEqBudget::unlimited()
        ),
        DefEqOutcome::NotEqual { .. }
    ));
}

#[test]
fn zeta_ignores_unused_values_instead_of_comparing_them_as_injective_arguments() {
    let term = |value| {
        decoded(&Expr::let_e(
            name("unused"),
            constant("Nat"),
            nat_literal(value),
            nat_literal(7),
            true,
        ))
    };
    assert!(matches!(
        def_eq(
            &term(1),
            &term(2),
            &WhnfContext::default(),
            DefEqBudget::unlimited()
        ),
        DefEqOutcome::Equal(_)
    ));
}

#[test]
fn a_local_definition_can_erase_different_arguments_without_false_mismatch() {
    let local = name("local_function");
    let erase = Expr::lam(
        name("x"),
        constant("Nat"),
        nat_literal(7),
        BinderInfo::Default,
    );
    let context = WhnfContext::new(
        vec![FreeBinding::new(
            checker_name("local_function"),
            decoded(&erase),
        )],
        Vec::new(),
        ConstantEnvironment::empty(),
    );
    let head = Expr::fvar(FVarId(local));
    let left = decoded(&Expr::app(head.clone(), nat_literal(1)));
    let right = decoded(&Expr::app(head, nat_literal(2)));
    assert!(matches!(
        def_eq(&left, &right, &context, DefEqBudget::unlimited()),
        DefEqOutcome::Equal(_)
    ));
    assert!(!matches!(
        def_eq(
            &left,
            &decoded(&nat_literal(8)),
            &context,
            DefEqBudget::unlimited()
        ),
        DefEqOutcome::Equal(_)
    ));
}

#[test]
fn nested_eta_expansions_compare_symmetrically_without_delta_unfolding() {
    for layers in [2, 8, 256] {
        let outside = Expr::fvar(FVarId(name("eta_repeated_function")));
        let mut inside = outside.clone();
        for _ in 0..layers {
            inside = eta(inside);
        }
        let inside = decoded(&inside);
        let outside = decoded(&outside);
        let left = slow_equal(&inside, &outside, &WhnfContext::default());
        let right = slow_equal(&outside, &inside, &WhnfContext::default());
        assert_eq!(left, right);
        assert_eq!(left.delta_unfolds, 0);
        assert!(left.slow_comparisons >= layers * 2);
    }
}

#[test]
fn nested_eta_virtual_shift_rejects_capture_of_every_removed_binder() {
    let outside = decoded(&Expr::bvar(0).unwrap());
    for innermost in 0..=4 {
        let mut inside = Expr::bvar(innermost).unwrap();
        for _ in 0..4 {
            inside = eta(inside);
        }
        let outcome = def_eq(
            &decoded(&inside),
            &outside,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
        );
        if innermost == 4 {
            assert!(matches!(outcome, DefEqOutcome::Equal(_)), "{outcome:?}");
        } else {
            assert!(
                matches!(outcome, DefEqOutcome::Deferred { .. }),
                "{outcome:?}"
            );
        }
    }
}

#[test]
fn a_non_eta_inner_layer_is_not_assumed_to_contract() {
    let function = constant("eta_fixed_function");
    let bad = Expr::lam(
        name("inner"),
        Expr::sort(Level::zero()),
        Expr::app(function.clone(), Expr::bvar(1).unwrap()),
        BinderInfo::Default,
    );
    assert!(matches!(
        def_eq(
            &decoded(&eta(bad)),
            &decoded(&function),
            &WhnfContext::default(),
            DefEqBudget::unlimited()
        ),
        DefEqOutcome::Deferred { .. }
    ));
}

#[test]
fn nested_eta_work_is_bounded_and_cancellation_preserves_recovery() {
    let mut input = constant("eta_stopping_function");
    for _ in 0..64 {
        input = eta(input);
    }
    let left = decoded(&input);
    let right = decoded(&constant("eta_stopping_function"));
    let full = slow_equal(&left, &right, &WhnfContext::default());
    let budget = DefEqBudget::new(
        QuickDefEqBudget::unlimited(),
        full.slow_comparisons - 1,
        u64::MAX,
        u64::MAX,
        u64::MAX,
        WhnfBudget::unlimited(),
    );
    assert!(matches!(
        def_eq(&left, &right, &WhnfContext::default(), budget),
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::SlowComparisons,
            ..
        })
    ));
    assert!(matches!(
        def_eq_with(
            &left,
            &right,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
            || true
        ),
        DefEqOutcome::Inconclusive(DefEqStop::Quick(QuickDefEqStop::Cancelled { .. }))
    ));
    let mut completed_polls = 0;
    assert!(matches!(
        def_eq_with(
            &left,
            &right,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
            || {
                completed_polls += 1;
                false
            }
        ),
        DefEqOutcome::Equal(_)
    ));
    let mut polls = 0;
    let interrupted = def_eq_with(
        &left,
        &right,
        &WhnfContext::default(),
        DefEqBudget::unlimited(),
        || {
            polls += 1;
            polls == completed_polls - 1
        },
    );
    assert!(
        matches!(interrupted, DefEqOutcome::Inconclusive(DefEqStop::Cancelled { progress, .. })
        if progress.slow_comparisons > 16 && progress.slow_comparisons < full.slow_comparisons),
        "cancellation must reach nested eta contraction: {interrupted:?}"
    );
    assert_eq!(slow_equal(&left, &right, &WhnfContext::default()), full);
}

fn telescope_eta(function: Expr, width: u32) -> Expr {
    let mut body = function;
    for index in (0..width).rev() {
        body = Expr::app(body, Expr::bvar(index).unwrap());
    }
    for index in 0..width {
        body = Expr::lam(
            name(format!("eta_{index}")),
            Expr::sort(Level::zero()),
            body,
            BinderInfo::Default,
        );
    }
    body
}

#[test]
fn leading_eta_telescopes_compare_in_both_orientations() {
    for width in [2, 3, 8, 256] {
        for outside in [
            constant("many_arguments"),
            Expr::fvar(FVarId(name("local_function"))),
            Expr::app(constant("partial"), nat_literal(7)),
        ] {
            let expanded = decoded(&telescope_eta(outside.clone(), width));
            let outside = decoded(&outside);
            let forward = slow_equal(&expanded, &outside, &WhnfContext::default());
            let reverse = slow_equal(&outside, &expanded, &WhnfContext::default());
            assert_eq!(forward, reverse);
            assert_eq!(forward.delta_unfolds, 0);
        }
    }
}

#[test]
fn telescope_eta_cannot_capture_any_removed_bound_variable() {
    for width in [2, 3, 8] {
        for index in 0..=width {
            let inside = decoded(&telescope_eta(Expr::bvar(index).unwrap(), width));
            let outside = decoded(&Expr::bvar(0).unwrap());
            for (a, b) in [(&inside, &outside), (&outside, &inside)] {
                let outcome = def_eq(a, b, &WhnfContext::default(), DefEqBudget::unlimited());
                if index == width {
                    assert!(matches!(outcome, DefEqOutcome::Equal(_)), "{outcome:?}");
                } else {
                    assert!(
                        matches!(outcome, DefEqOutcome::Deferred { .. }),
                        "{outcome:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn telescope_eta_requires_every_argument_once_in_the_correct_order() {
    for indices in [
        vec![0, 1],
        vec![0, 0],
        vec![1, 1],
        vec![1],
        vec![2, 0],
        vec![1, 0, 0],
    ] {
        let function = constant("telescope_order");
        let mut body = function.clone();
        for index in indices {
            body = Expr::app(body, Expr::bvar(index).unwrap());
        }
        for _ in 0..2 {
            body = Expr::lam(
                name("x"),
                Expr::sort(Level::zero()),
                body,
                BinderInfo::Default,
            );
        }
        assert!(matches!(
            def_eq(
                &decoded(&body),
                &decoded(&function),
                &WhnfContext::default(),
                DefEqBudget::unlimited()
            ),
            DefEqOutcome::Deferred { .. }
        ));
    }
}

#[test]
fn telescope_eta_sees_through_metadata_without_changing_binder_scope() {
    // Metadata on the exact bound-zero argument is nonsemantic, whereas the
    // gate-miss regression above retains a genuinely wrong bound-one argument.
    let function = constant("metadata_single_eta");
    let expanded = Expr::lam(
        name("x"),
        Expr::sort(Level::zero()),
        Expr::app(
            function.clone(),
            Expr::mdata(KVMap::new(), Expr::bvar(0).unwrap()),
        ),
        BinderInfo::Default,
    );
    assert_eq!(
        slow_equal(
            &decoded(&expanded),
            &decoded(&function),
            &WhnfContext::default()
        )
        .delta_unfolds,
        0
    );

    let metadata = |e| Expr::mdata(KVMap::new(), e);
    let f = Expr::fvar(FVarId(name("dependent_eta")));
    let body = metadata(Expr::app(
        metadata(Expr::app(f.clone(), metadata(Expr::bvar(1).unwrap()))),
        metadata(Expr::bvar(0).unwrap()),
    ));
    let inside = Expr::lam(
        name("A"),
        Expr::sort(Level::one()),
        metadata(Expr::lam(
            name("a"),
            Expr::bvar(0).unwrap(),
            body,
            BinderInfo::Implicit,
        )),
        BinderInfo::Implicit,
    );
    assert_eq!(
        slow_equal(&decoded(&inside), &decoded(&f), &WhnfContext::default()).delta_unfolds,
        0
    );
}

#[test]
fn telescope_eta_composes_with_preexisting_nested_eta_layers() {
    let function = constant("mixed_eta");
    let mut inside = telescope_eta(function.clone(), 3);
    for _ in 0..4 {
        inside = eta(inside);
    }
    assert_eq!(
        slow_equal(
            &decoded(&inside),
            &decoded(&function),
            &WhnfContext::default()
        )
        .delta_unfolds,
        0
    );
}

#[test]
fn telescope_eta_stops_are_typed_and_do_not_poison_recovery() {
    let left = decoded(&telescope_eta(constant("bounded_telescope"), 64));
    let right = decoded(&constant("bounded_telescope"));
    let progress = slow_equal(&left, &right, &WhnfContext::default());
    let budget = DefEqBudget::new(
        QuickDefEqBudget::unlimited(),
        progress.slow_comparisons - 1,
        u64::MAX,
        u64::MAX,
        u64::MAX,
        WhnfBudget::unlimited(),
    );
    assert!(matches!(
        def_eq(&left, &right, &WhnfContext::default(), budget),
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::SlowComparisons,
            ..
        })
    ));
    let mut total = 0;
    assert!(matches!(
        def_eq_with(
            &left,
            &right,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
            || {
                total += 1;
                false
            }
        ),
        DefEqOutcome::Equal(_)
    ));
    let mut polls = 0;
    assert!(matches!(
        def_eq_with(
            &left,
            &right,
            &WhnfContext::default(),
            DefEqBudget::unlimited(),
            || {
                polls += 1;
                polls == total - 1
            }
        ),
        DefEqOutcome::Inconclusive(DefEqStop::Cancelled { .. })
    ));
    assert_eq!(slow_equal(&left, &right, &WhnfContext::default()), progress);
}

#[test]
fn deeply_curried_eta_telescopes_fit_a_small_stack() {
    // Encode directly so the host expression implementation is not the test's
    // construction or destruction stack. The checker owns its flat arenas.
    std::thread::Builder::new()
        .stack_size(64 * 1024)
        .spawn(|| {
            let depth = 5000_u32;
            let mut writer = CanonWriter::new();
            writer.schema(SCHEMA_EXPR);
            for _ in 0..depth {
                write_anonymous_lambda_prefix(&mut writer);
            }
            for _ in 0..depth {
                writer.u8(5);
            }
            write_simple_constant(&mut writer, "CurriedEta");
            for index in (0..depth).rev() {
                writer.u8(0);
                writer.u32(index);
            }
            for _ in 0..depth {
                writer.u8(0);
            }
            let DecodeOutcome::Complete(Ok(inside)) =
                decode_expr(&writer.into_bytes(), DecodeBudget::unlimited())
            else {
                panic!("valid deep eta input");
            };
            let outside = decoded(&constant("CurriedEta"));
            assert_eq!(
                slow_equal(&inside, &outside, &WhnfContext::default()).delta_unfolds,
                0
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn long_spine_classification_is_metered_cancellable_and_query_local() {
    const DEPTH: usize = 4096;
    let binding = deep_application(DEPTH).expect("flat application arena");
    let right = deep_application(DEPTH).expect("flat application arena");
    let left = decoded(&Expr::fvar(FVarId(name("spine_alias"))));
    let context = WhnfContext::new(
        vec![FreeBinding::new(checker_name("spine_alias"), binding)],
        Vec::new(),
        ConstantEnvironment::empty(),
    );
    let complete = slow_equal(&left, &right, &context);
    assert_eq!(complete.slow_comparisons, 4 * DEPTH as u64 + 6);
    // The small budget expires during the first spine scan, not after an
    // unbounded traversal. Charging scans must not merely add an end-of-query
    // estimate; this exact prefix and cancellation checkpoint test that.
    let mut budget = DefEqBudget::unlimited();
    budget.max_slow_comparisons = 64;
    let mut scan_polls = 0;
    let prefix = def_eq_with(&left, &right, &context, budget, &mut || {
        scan_polls += 1;
        false
    });
    assert!(matches!(prefix,
        DefEqOutcome::Inconclusive(DefEqStop::Resource {
            limit: DefEqLimit::SlowComparisons, allowed: 64, observed: 65, progress,
        }) if progress.slow_comparisons == 64));
    let mut polls = 0;
    let stopped = def_eq_with(
        &left,
        &right,
        &context,
        DefEqBudget::unlimited(),
        &mut || {
            polls += 1;
            polls == scan_polls - 1
        },
    );
    assert!(matches!(stopped,
        DefEqOutcome::Inconclusive(DefEqStop::Cancelled { progress, .. })
        if progress.slow_comparisons < complete.slow_comparisons));
    // No completed or partially built cache leaks across a failed query.
    assert_eq!(slow_equal(&left, &right, &context), complete);
}

#[test]
fn unit_like_structure_argument_satisfies_eta_contraction() {
    let punit = checker_name("PUnit");
    let punit_unit = checker_name("PUnit.unit");
    let entries = vec![
        ConstantEntry::new(
            punit.clone(),
            ConstantDeclaration::inductive(
                Vec::new(),
                decoded(&Expr::sort(Level::one())),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    0,
                    0,
                    vec![punit.clone()],
                    vec![punit_unit.clone()],
                    0,
                    false,
                    false,
                ),
            ),
        ),
        ConstantEntry::new(
            punit_unit.clone(),
            ConstantDeclaration::constructor(
                Vec::new(),
                decoded(&constant("PUnit")),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(punit.clone(), 0, 0, 0),
            ),
        ),
        definition_entry(
            "Unit",
            decoded(&constant("PUnit")),
            ReducibilityHint::Abbrev,
            DefinitionSafety::Safe,
        ),
        definition_entry(
            "Unit.unit",
            decoded(&constant("PUnit.unit")),
            ReducibilityHint::Abbrev,
            DefinitionSafety::Safe,
        ),
    ];
    let environment = match ConstantEnvironment::build(entries, EnvironmentBudget::unlimited()) {
        EnvironmentOutcome::Complete { environment, .. } => environment,
        other => panic!("constant environment did not build: {other:?}"),
    };
    let context = WhnfContext::new(Vec::new(), Vec::new(), environment);

    let function = constant("target_fn");
    let contracted = Expr::lam(
        name("u"),
        constant("Unit"),
        Expr::app(function.clone(), constant("Unit.unit")),
        BinderInfo::Default,
    );
    let left = decoded(&contracted);
    let right = decoded(&function);
    assert!(matches!(
        def_eq(&left, &right, &context, DefEqBudget::unlimited()),
        DefEqOutcome::Equal(_)
    ));
    assert!(matches!(
        def_eq(&right, &left, &context, DefEqBudget::unlimited()),
        DefEqOutcome::Equal(_)
    ));
}

#[test]
fn rigid_type_formers_clash_with_unbound_vars_without_false_rejecting_lets_or_erased_args() {
    let prop = Expr::sort(Level::zero());
    let type_ = Expr::sort(Level::one());
    let arrow = Expr::forall_e(
        name("x"),
        constant("Nat"),
        constant("Nat"),
        BinderInfo::Default,
    );
    let family_type = Expr::forall_e(name("p"), prop.clone(), type_.clone(), BinderInfo::Default);
    let entry = |label: &str, ty: &Expr, parameters, indices| {
        let id = checker_name(label);
        ConstantEntry::new(
            id.clone(),
            ConstantDeclaration::inductive(
                Vec::new(),
                decoded(ty),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    parameters,
                    indices,
                    vec![id],
                    Vec::new(),
                    0,
                    false,
                    false,
                ),
            ),
        )
    };
    let environment = match ConstantEnvironment::build(
        vec![
            entry("Nat", &type_, 0, 0),
            entry("Family", &family_type, 1, 0),
        ],
        EnvironmentBudget::unlimited(),
    ) {
        EnvironmentOutcome::Complete { environment, .. } => environment,
        other => panic!("environment did not build: {other:?}"),
    };
    let let_nat = FreeBinding::new(checker_name("let_nat"), decoded(&constant("Nat")));
    let context = WhnfContext::new(vec![let_nat], Vec::new(), environment);
    let compare =
        |a: &Expr, b: &Expr| def_eq(&decoded(a), &decoded(b), &context, DefEqBudget::unlimited());

    let rigid_var = Expr::fvar(FVarId(name("alpha")));
    let rigid_app = Expr::app(Expr::fvar(FVarId(name("F"))), constant("Nat"));
    let saturated_family = Expr::app(constant("Family"), prop.clone());

    // Every rigid type former (`Sort`, `Forall`, saturated registered `Inductive`)
    // clashes decisively with a bare unbound `Free` variable or neutral `Apply`
    // headed by one, in both orientations and under injective `Forall` binders.
    for rigid_type in [
        prop.clone(),
        type_.clone(),
        arrow.clone(),
        constant("Nat"),
        saturated_family,
    ] {
        for var_term in [rigid_var.clone(), rigid_app.clone()] {
            for (a, b) in [(&rigid_type, &var_term), (&var_term, &rigid_type)] {
                assert!(
                    matches!(
                        compare(a, b),
                        DefEqOutcome::NotEqual {
                            mismatch: DefEqMismatch::RigidTypeVar { .. },
                            ..
                        }
                    ),
                    "expected RigidTypeVar for ({a:?}, {b:?})"
                );
                // Speculative argument position under an ordinary constant must STILL defer.
                assert!(matches!(
                    compare(
                        &Expr::app(constant("f"), a.clone()),
                        &Expr::app(constant("f"), b.clone())
                    ),
                    DefEqOutcome::Deferred { .. }
                ));
                // Erasing beta redex must STILL compare Equal.
                let erase = Expr::lam(
                    name("T"),
                    type_.clone(),
                    nat_literal(7),
                    BinderInfo::Default,
                );
                assert!(matches!(
                    compare(
                        &Expr::app(erase.clone(), a.clone()),
                        &Expr::app(erase, b.clone())
                    ),
                    DefEqOutcome::Equal(_)
                ));
            }
        }
    }

    // Injective `Forall` exposes a rigid `Bound` variable: `∀ (T : Type), T` vs `∀ (T : Type), Nat`.
    let forall_bvar = Expr::forall_e(
        name("T"),
        type_.clone(),
        Expr::bvar(0).expect("bvar 0"),
        BinderInfo::Default,
    );
    let forall_nat = Expr::forall_e(
        name("T"),
        type_.clone(),
        constant("Nat"),
        BinderInfo::Default,
    );
    for (a, b) in [(&forall_bvar, &forall_nat), (&forall_nat, &forall_bvar)] {
        assert!(matches!(
            compare(a, b),
            DefEqOutcome::NotEqual {
                mismatch: DefEqMismatch::RigidTypeVar { .. },
                ..
            }
        ));
    }

    // Positive controls that MUST NOT false-reject:
    // 1. A `let`-bound `Free` variable unfolds to `Nat` and compares Equal.
    let bound_fvar = Expr::fvar(FVarId(name("let_nat")));
    assert!(matches!(
        compare(&bound_fvar, &constant("Nat")),
        DefEqOutcome::Equal(_)
    ));
    assert!(matches!(
        compare(&constant("Nat"), &bound_fvar),
        DefEqOutcome::Equal(_)
    ));
    // 2. Two distinct unbound `Free` variables might be proofs of a `Prop` -> Deferred.
    let other_var = Expr::fvar(FVarId(name("beta")));
    assert!(matches!(
        compare(&rigid_var, &other_var),
        DefEqOutcome::Deferred { .. }
    ));
    // 3. An unsaturated inductive family is NOT a saturated type -> Deferred.
    assert!(matches!(
        compare(&rigid_var, &constant("Family")),
        DefEqOutcome::Deferred { .. }
    ));
}

#[test]
fn non_prop_multi_constructor_data_values_clash_without_touching_props_or_structures() {
    let prop = Expr::sort(Level::zero());
    let type_ = Expr::sort(Level::one());
    let u_param = Level::param(name("u"));
    let sort_u = Expr::sort(u_param);

    let bool_id = checker_name("MyBool");
    let bool_t = checker_name("MyBool.t");
    let bool_f = checker_name("MyBool.f");

    let list_id = checker_name("MyList");
    let list_nil = checker_name("MyList.nil");
    let list_cons = checker_name("MyList.cons");

    let or_id = checker_name("MyOr");
    let or_inl = checker_name("MyOr.inl");
    let or_inr = checker_name("MyOr.inr");

    let box_id = checker_name("MyBox");
    let box_mk = checker_name("MyBox.mk");

    let poly_id = checker_name("MyPoly");
    let poly_a = checker_name("MyPoly.a");
    let poly_b = checker_name("MyPoly.b");

    let list_ty = Expr::forall_e(name("a"), type_.clone(), type_.clone(), BinderInfo::Default);
    let list_cons_ty = Expr::forall_e(
        name("a"),
        type_.clone(),
        Expr::forall_e(
            name("h"),
            Expr::bvar(0).expect("bvar 0"),
            Expr::forall_e(
                name("t"),
                Expr::app(constant("MyList"), Expr::bvar(1).expect("bvar 1")),
                Expr::app(constant("MyList"), Expr::bvar(2).expect("bvar 2")),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );

    let entries = vec![
        // Multi-constructor non-Prop inductive `MyBool : Type`
        ConstantEntry::new(
            bool_id.clone(),
            ConstantDeclaration::inductive(
                Vec::new(),
                decoded(&type_),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    0,
                    0,
                    vec![bool_id.clone()],
                    vec![bool_t.clone(), bool_f.clone()],
                    0,
                    false,
                    false,
                ),
            ),
        ),
        ConstantEntry::new(
            bool_t,
            ConstantDeclaration::constructor(
                Vec::new(),
                decoded(&constant("MyBool")),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(bool_id.clone(), 0, 0, 0),
            ),
        ),
        ConstantEntry::new(
            bool_f,
            ConstantDeclaration::constructor(
                Vec::new(),
                decoded(&constant("MyBool")),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(bool_id, 1, 0, 0),
            ),
        ),
        // Parameterized multi-constructor non-Prop inductive `MyList : Type -> Type`
        ConstantEntry::new(
            list_id.clone(),
            ConstantDeclaration::inductive(
                Vec::new(),
                decoded(&list_ty),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    1,
                    0,
                    vec![list_id.clone()],
                    vec![list_nil.clone(), list_cons.clone()],
                    0,
                    true,
                    false,
                ),
            ),
        ),
        ConstantEntry::new(
            list_nil,
            ConstantDeclaration::constructor(
                Vec::new(),
                decoded(&Expr::forall_e(
                    name("a"),
                    type_.clone(),
                    Expr::app(constant("MyList"), Expr::bvar(0).expect("bvar 0")),
                    BinderInfo::Default,
                )),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(list_id.clone(), 0, 1, 0),
            ),
        ),
        ConstantEntry::new(
            list_cons,
            ConstantDeclaration::constructor(
                Vec::new(),
                decoded(&list_cons_ty),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(list_id, 1, 1, 2),
            ),
        ),
        // Multi-constructor Prop inductive `MyOr : Prop` (proof irrelevance MUST prevent refutation!)
        ConstantEntry::new(
            or_id.clone(),
            ConstantDeclaration::inductive(
                Vec::new(),
                decoded(&prop),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    0,
                    0,
                    vec![or_id.clone()],
                    vec![or_inl.clone(), or_inr.clone()],
                    0,
                    false,
                    false,
                ),
            ),
        ),
        ConstantEntry::new(
            or_inl,
            ConstantDeclaration::constructor(
                Vec::new(),
                decoded(&constant("MyOr")),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(or_id.clone(), 0, 0, 0),
            ),
        ),
        ConstantEntry::new(
            or_inr,
            ConstantDeclaration::constructor(
                Vec::new(),
                decoded(&constant("MyOr")),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(or_id, 1, 0, 0),
            ),
        ),
        // Single-constructor structure `MyBox : Type` (structure eta MUST prevent refutation!)
        ConstantEntry::new(
            box_id.clone(),
            ConstantDeclaration::inductive(
                Vec::new(),
                decoded(&type_),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    0,
                    0,
                    vec![box_id.clone()],
                    vec![box_mk.clone()],
                    0,
                    false,
                    false,
                ),
            ),
        ),
        ConstantEntry::new(
            box_mk,
            ConstantDeclaration::constructor(
                Vec::new(),
                decoded(&Expr::forall_e(
                    name("v"),
                    constant("MyBool"),
                    constant("MyBox"),
                    BinderInfo::Default,
                )),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(box_id, 0, 0, 1),
            ),
        ),
        // Universe-polymorphic `MyPoly.{u} : Sort u` (could instantiate at Prop -> MUST defer!)
        ConstantEntry::new(
            poly_id.clone(),
            ConstantDeclaration::inductive(
                vec![checker_name("u")],
                decoded(&sort_u),
                ConstantSafety::Safe,
                InductiveDeclaration::new(
                    0,
                    0,
                    vec![poly_id.clone()],
                    vec![poly_a.clone(), poly_b.clone()],
                    0,
                    false,
                    false,
                ),
            ),
        ),
        ConstantEntry::new(
            poly_a,
            ConstantDeclaration::constructor(
                vec![checker_name("u")],
                decoded(&Expr::const_(name("MyPoly"), vec![Level::param(name("u"))])),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(poly_id.clone(), 0, 0, 0),
            ),
        ),
        ConstantEntry::new(
            poly_b,
            ConstantDeclaration::constructor(
                vec![checker_name("u")],
                decoded(&Expr::const_(name("MyPoly"), vec![Level::param(name("u"))])),
                ConstantSafety::Safe,
                ConstructorDeclaration::new(poly_id, 1, 0, 0),
            ),
        ),
    ];

    let environment = match ConstantEnvironment::build(entries, EnvironmentBudget::unlimited()) {
        EnvironmentOutcome::Complete { environment, .. } => environment,
        other => panic!("environment did not build: {other:?}"),
    };
    let let_t = FreeBinding::new(checker_name("let_t"), decoded(&constant("MyBool.t")));
    let context = WhnfContext::new(vec![let_t], Vec::new(), environment);
    let compare =
        |a: &Expr, b: &Expr| def_eq(&decoded(a), &decoded(b), &context, DefEqBudget::unlimited());

    let rigid_var = Expr::fvar(FVarId(name("x")));
    let rigid_app = Expr::app(Expr::fvar(FVarId(name("g"))), constant("MyBool.t"));
    let nil_bool = Expr::app(constant("MyList.nil"), constant("MyBool"));
    let cons_bool = Expr::app(
        Expr::app(
            Expr::app(constant("MyList.cons"), constant("MyBool")),
            constant("MyBool.t"),
        ),
        nil_bool.clone(),
    );

    // 1. Distinct saturated non-Prop multi-constructors reject in both orientations.
    for (a, b) in [
        (constant("MyBool.t"), constant("MyBool.f")),
        (constant("MyBool.f"), constant("MyBool.t")),
        (nil_bool.clone(), cons_bool.clone()),
        (cons_bool.clone(), nil_bool.clone()),
    ] {
        assert!(
            matches!(
                compare(&a, &b),
                DefEqOutcome::NotEqual {
                    mismatch: DefEqMismatch::DataConstructors { .. },
                    ..
                }
            ),
            "expected DataConstructors for ({a:?}, {b:?})"
        );
        // Speculative argument position must STILL defer, and erasing beta must compare Equal.
        assert!(matches!(
            compare(
                &Expr::app(constant("f"), a.clone()),
                &Expr::app(constant("f"), b.clone())
            ),
            DefEqOutcome::Deferred { .. }
        ));
        let erase = Expr::lam(
            name("v"),
            constant("MyBool"),
            nat_literal(1),
            BinderInfo::Default,
        );
        assert!(matches!(
            compare(&Expr::app(erase.clone(), a), &Expr::app(erase, b)),
            DefEqOutcome::Equal(_)
        ));
    }

    // 2. Saturated non-Prop multi-constructor vs rigid unbound variable / rigid type former rejects.
    for ctor in [constant("MyBool.t"), nil_bool, cons_bool] {
        for other in [
            rigid_var.clone(),
            rigid_app.clone(),
            prop.clone(),
            constant("MyBool"),
        ] {
            for (a, b) in [(&ctor, &other), (&other, &ctor)] {
                assert!(
                    matches!(
                        compare(a, b),
                        DefEqOutcome::NotEqual {
                            mismatch: DefEqMismatch::DataConstructorVar { .. },
                            ..
                        }
                    ),
                    "expected DataConstructorVar for ({a:?}, {b:?})"
                );
            }
        }
    }

    // 3. Soundness guards that MUST NOT false-reject:
    // (a) Prop multi-constructor inductive (`MyOr`): proof irrelevance can equate constructors!
    assert!(matches!(
        compare(&constant("MyOr.inl"), &constant("MyOr.inr")),
        DefEqOutcome::Deferred { .. }
    ));
    assert!(matches!(
        compare(&constant("MyOr.inl"), &rigid_var),
        DefEqOutcome::Deferred { .. }
    ));
    // (b) Single-constructor structure (`MyBox`): structure eta can equate `MyBox.mk v` with `x`!
    let box_val = Expr::app(constant("MyBox.mk"), constant("MyBool.t"));
    assert!(matches!(
        compare(&box_val, &rigid_var),
        DefEqOutcome::Deferred { .. }
    ));
    // (c) Polymorphic `Sort u` inductive (`MyPoly.{0}` is in `Prop`): MUST defer!
    let poly_a_0 = Expr::const_(name("MyPoly.a"), vec![Level::zero()]);
    let poly_b_0 = Expr::const_(name("MyPoly.b"), vec![Level::zero()]);
    assert!(matches!(
        compare(&poly_a_0, &poly_b_0),
        DefEqOutcome::Deferred { .. }
    ));
    // (d) `let`-bound `Free` equal to `MyBool.t` unfolds and compares Equal.
    let bound_fvar = Expr::fvar(FVarId(name("let_t")));
    assert!(matches!(
        compare(&bound_fvar, &constant("MyBool.t")),
        DefEqOutcome::Equal(_)
    ));
    // (e) Unsaturated constructor (`MyList.cons MyBool`) MUST defer!
    let unsat_cons = Expr::app(constant("MyList.cons"), constant("MyBool"));
    assert!(matches!(
        compare(&unsat_cons, &rigid_var),
        DefEqOutcome::Deferred { .. }
    ));
}
