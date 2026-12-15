use super::*;
fn b(index: u32) -> Expr {
    Expr::bvar(index).unwrap()
}
fn nat() -> Expr {
    Expr::const_(name("Nat"), vec![])
}
fn limits(nodes: usize) -> IngressLimits {
    IngressLimits {
        max_nodes: nodes,
        ..IngressLimits::default()
    }
}

#[test]
fn repeated_open_subterms_fit_the_bound_for_the_work_actually_reused() {
    fn diamond(mut leaf: Expr) -> Expr {
        for _ in 0..25 {
            leaf = Expr::app(leaf.clone(), leaf);
        }
        leaf
    }
    let environment = Environment::new();
    let replacement = Expr::const_(name("Nat.zero"), vec![]);
    let leaf = diamond(b(0));
    let shared = Expr::app(leaf.clone(), leaf);
    let separate = Expr::app(diamond(b(0)), diamond(b(0)));
    let expected = diamond(replacement.clone());
    let expected = Expr::app(expected.clone(), expected);
    let mut left = Preparation::new(&environment, limits(128));
    let mut right = Preparation::new(&environment, limits(128));
    assert_eq!(left.substitution(&shared, &replacement).unwrap(), expected);
    assert_eq!(
        right.substitution(&separate, &replacement).unwrap(),
        expected
    );
    assert_eq!(left.visited, right.visited);
    let mut bounded = Preparation::new(&environment, limits(10));
    assert!(matches!(
        bounded.substitution(&separate, &replacement),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit: 10,
            observed: 11
        })
    ));
    let before = bounded.visited;
    bounded.limits = limits(128);
    assert_eq!(
        bounded.substitution(&separate, &replacement).unwrap(),
        expected
    );
    assert!(
        bounded.visited > before + 1,
        "failed work cannot become a cache hit"
    );
}

#[test]
fn substitution_and_replacement_lifting_have_distinct_memo_domains() {
    let environment = Environment::new();
    let replacement = Expr::app(b(0), b(1));
    let source = Expr::app(
        replacement.clone(),
        Expr::lam(name("x"), nat(), b(1), BinderInfo::Default),
    );
    let expected = Expr::app(
        Expr::app(replacement.clone(), b(0)),
        Expr::lam(name("x"), nat(), Expr::app(b(1), b(2)), BinderInfo::Default),
    );
    let mut envelope = Preparation::new(&environment, limits(20));
    charge(&mut envelope, &source, Operation::Substitute(&replacement)).unwrap();
    assert_eq!(envelope.visited, 20);
    let mut preparation = Preparation::new(&environment, limits(22));
    assert_eq!(
        preparation.substitution(&source, &replacement).unwrap(),
        expected
    );
    assert_eq!(preparation.visited, 22);
    let mut bounded = Preparation::new(&environment, limits(21));
    assert!(matches!(
        bounded.substitution(&source, &replacement),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit: 21,
            observed: 22
        })
    ));
    let before = bounded.visited;
    bounded.limits = limits(128);
    assert_eq!(
        bounded.substitution(&source, &replacement).unwrap(),
        expected
    );
    assert!(
        bounded.visited > before + 1,
        "failed publication cannot become a cache hit"
    );
}

#[test]
fn replacement_lifting_is_charged_at_its_actual_binder_depth() {
    let environment = Environment::new();
    let value = Expr::app(b(0), b(1));
    let body = Expr::lam(name("x"), nat(), b(1), BinderInfo::Default);
    // Lam enter/exit + Nat clone + BVar enter/exit + lifted App and two BVars.
    let mut envelope = Preparation::new(&environment, limits(11));
    charge(&mut envelope, &body, Operation::Substitute(&value)).unwrap();
    assert_eq!(envelope.visited, 11);
    // The public path additionally charges exact-cache lookup and completion.
    let mut preparation = Preparation::new(&environment, limits(13));
    assert_eq!(
        preparation.substitution(&body, &value).unwrap(),
        Expr::lam(name("x"), nat(), Expr::app(b(1), b(2)), BinderInfo::Default)
    );
    assert_eq!(preparation.visited, 13);
    let mut bounded = Preparation::new(&environment, limits(10));
    assert!(matches!(
        bounded.substitution(&body, &value),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit: 10,
            observed: 11
        })
    ));
    // The failed attempt cannot mutate the caller's expressions.
    assert_eq!(body, Expr::lam(name("x"), nat(), b(1), BinderInfo::Default));
    assert_eq!(value, Expr::app(b(0), b(1)));
}
#[test]
fn closed_and_unused_replacements_never_expand_a_disconnected_product() {
    let environment = Environment::new();
    let mut huge = b(0);
    for _ in 0..25 {
        huge = Expr::app(huge.clone(), huge);
    }
    let mut preparation = Preparation::new(&environment, limits(6));
    // The replacement is unused. Core subst only decrements the outside index.
    assert_eq!(preparation.substitution(&b(1), &huge).unwrap(), b(0));
    let closed = Expr::lam(name("x"), nat(), b(0), BinderInfo::Default);
    assert_eq!(preparation.substitution(&closed, &huge).unwrap(), closed);
    // At depth zero no traversal of the replacement is needed, even if open.
    assert_eq!(preparation.substitution(&b(0), &huge).unwrap(), huge);
    assert_eq!(preparation.visited, 6);
}
#[test]
fn lets_metadata_and_projections_preserve_capture_avoiding_scopes() {
    let environment = Environment::new();
    let let_body = Expr::let_e(name("x"), b(0), b(0), Expr::app(b(1), b(0)), false);
    let body = Expr::mdata(KVMap::new(), Expr::proj(name("Record"), 0, let_body));
    let expected = Expr::mdata(
        KVMap::new(),
        Expr::proj(
            name("Record"),
            0,
            Expr::let_e(name("x"), b(2), b(2), Expr::app(b(3), b(0)), false),
        ),
    );
    let mut preparation = Preparation::new(&environment, limits(100));
    assert_eq!(preparation.substitution(&body, &b(2)).unwrap(), expected);
    let shifted = Expr::forall_e(name("A"), b(3), Expr::app(b(4), b(0)), BinderInfo::Implicit);
    let original = Expr::forall_e(name("A"), b(0), Expr::app(b(1), b(0)), BinderInfo::Implicit);
    assert_eq!(preparation.lift(&original, 3).unwrap(), shifted);
    let before = preparation.visited;
    assert_eq!(preparation.lift(&original, 0).unwrap(), original);
    assert_eq!(preparation.visited, before + 1);
}
#[test]
fn shared_and_unshared_syntax_have_identical_fuel_and_results() {
    let environment = Environment::new();
    let leaf = Expr::app(b(0), b(1));
    let shared = Expr::app(leaf.clone(), leaf);
    let unshared = Expr::app(Expr::app(b(0), b(1)), Expr::app(b(0), b(1)));
    for budget in 0..=20 {
        let mut left = Preparation::new(&environment, limits(budget));
        let mut right = Preparation::new(&environment, limits(budget));
        assert_eq!(
            left.substitution(&shared, &nat()),
            right.substitution(&unshared, &nat())
        );
        assert_eq!(left.visited, right.visited);
    }
}
#[test]
fn deep_open_syntax_is_bounded_on_a_small_host_stack() {
    let mut body = b(3000);
    for _ in 0..3000 {
        body = Expr::lam(Name::anonymous(), nat(), body, BinderInfo::Default);
    }
    std::thread::Builder::new()
        .stack_size(128 * 1024)
        .spawn(move || {
            let environment = Environment::new();
            let mut preparation = Preparation::new(&environment, limits(20_000));
            let substituted = preparation.substitution(&body, &b(0)).unwrap();
            // An open replacement lifted through 3000 binders still denotes the
            // same outer variable. Core uses a heap stack for the actual transform.
            assert_eq!(substituted, body);
            let mut bounded = Preparation::new(&environment, limits(50));
            assert!(matches!(
                bounded.substitution(&body, &b(0)),
                Err(IngressError::ResourceLimit { .. })
            ));
        })
        .unwrap()
        .join()
        .unwrap();
}
#[test]
fn variable_overflow_is_still_a_typed_refusal() {
    let environment = Environment::new();
    let mut preparation = Preparation::new(&environment, limits(20));
    let greatest = b(fln_core::expr::MAX_LOOSE_BVAR_RANGE - 1);
    assert!(preparation.lift(&greatest, 1).is_err());
    assert!(
        preparation
            .substitution(
                &Expr::lam(name("x"), nat(), b(1), BinderInfo::Default),
                &greatest
            )
            .is_err()
    );
}

#[test]
fn lift_dag_memoization_and_simultaneous_substitution_match_sequential() {
    let environment = Environment::new();
    // 14-deep shared diamond of open applications (2^14 = 16,384 tree leaves)
    // must lift within a tight node budget matching the core's DAG memo.
    let mut diamond = Expr::app(b(0), b(1));
    for _ in 0..14 {
        diamond = Expr::app(diamond.clone(), diamond);
    }
    let mut preparation = Preparation::new(&environment, limits(300));
    let lifted = preparation.lift(&diamond, 3).unwrap();
    assert!(preparation.visited < 300, "{}", preparation.visited);
    assert_eq!(lifted, diamond.lift_loose(0, 3).unwrap());

    // Tighter budget still fails cleanly with ResourceLimit.
    let mut too_tight = Preparation::new(&environment, limits(10));
    assert!(matches!(
        too_tight.lift(&diamond, 3),
        Err(IngressError::ResourceLimit {
            resource: IngressResource::Nodes,
            limit: 10,
            observed: 11,
        })
    ));

    // Simultaneous substitution must match sequential outermost-to-innermost
    // substitution, including open replacements lifted under nested binders.
    let body = Expr::lam(
        name("k"),
        b(2),
        Expr::app(
            Expr::app(b(3), Expr::app(b(2), b(1))),
            Expr::app(b(0), b(4)),
        ),
        BinderInfo::Default,
    );
    let replacements = [Expr::app(nat(), b(0)), b(2), Expr::app(b(1), nat())];
    let mut batch = Preparation::new(&environment, limits(200));
    let batched = batch.substitutions(&body, &replacements).unwrap();

    // Sequential equivalent: `subst_loose(0, &[v0, v1, v2])` maps BVar(2) -> v0,
    // BVar(1) -> v1, BVar(0) -> v2, and decrements BVar(j >= 3) by 3.
    let expected = body.subst_loose(0, &replacements).unwrap();
    assert_eq!(batched, expected);

    // Empty simultaneous substitution is the identity with zero tree walk.
    let before = batch.visited;
    assert_eq!(batch.substitutions(&body, &[]).unwrap(), body);
    assert_eq!(batch.visited, before);

    // Shared vs independently allocated trees consume identical fuel.
    let shared_leaf = Expr::app(b(0), b(1));
    let shared = Expr::app(shared_leaf.clone(), shared_leaf);
    let unshared = Expr::app(Expr::app(b(0), b(1)), Expr::app(b(0), b(1)));
    let pair = [nat(), b(0)];
    for budget in 0..=30 {
        let mut left = Preparation::new(&environment, limits(budget));
        let mut right = Preparation::new(&environment, limits(budget));
        assert_eq!(
            left.substitutions(&shared, &pair),
            right.substitutions(&unshared, &pair)
        );
        assert_eq!(left.visited, right.visited);
    }
}
