//! `whnfCore` keeps head delta disabled while its constructor probes use full
//! ambient WHNF. All fixture definitions cross ordinary kernel admission.

use super::*;
use crate::records::{RecordBudget, RecordSpec, record_declarations};
use crate::reducibility::{Reducibility, register};
use fln_core::expr::NatLit;
use fln_core::outcome::Outcome;
use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
use fln_env::pmap::CollisionBudget;
use fln_kernel::capability::{Published, admit};
use fln_kernel::council::{Council, CouncilOutcome, convene};

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn constant(text: &str) -> Expr {
    Expr::const_(name(text), vec![])
}

fn app(head: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(head, Expr::app)
}

fn lam(domain: Expr, body: Expr) -> Expr {
    Expr::lam(name("x"), domain, body, BinderInfo::Default)
}

fn bound(index: u32) -> Expr {
    Expr::bvar(index).unwrap()
}

fn number(value: u64) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_u64(value)))
}

fn limits() -> Budget {
    Budget::for_stack_bytes(2 * 1024 * 1024)
}

fn publish(env: &Environment, declaration: Declaration) -> Environment {
    let Outcome::Complete(admitted) = admit(env, declaration, limits()) else {
        panic!("constructor-demand fixture admission did not complete");
    };
    let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted) else {
        panic!("constructor-demand fixture was refused");
    };
    match checked.publish(
        DeclarationBudget::default(),
        CollisionBudget::default(),
        None,
    ) {
        Outcome::Complete(Published::Committed(DeclarationCommitted::Published(result))) => {
            result.environment
        }
        Outcome::Complete(Published::BlockCommitted(result)) => result.environment,
        other => panic!("constructor-demand fixture publication failed: {other:?}"),
    }
}

fn definition(
    env: &Environment,
    text: &str,
    type_: Expr,
    value: Expr,
    status: Reducibility,
) -> Environment {
    let declaration = Declaration::Defn(DefinitionVal {
        base: ConstantVal {
            name: name(text),
            level_params: vec![],
            type_,
        },
        value,
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: vec![name(text)],
    });
    register(&publish(env, declaration), &name(text), status).unwrap()
}

fn environment() -> Environment {
    let mut env = publish(
        &Environment::new(),
        crate::seed::nat_inductive_seed_declaration(),
    );
    env = publish(&env, crate::seed::bool_seed_declaration());
    for (text, value, status) in [
        ("visibleTrue", "Bool.true", Reducibility::Reducible),
        ("ordinaryTrue", "Bool.true", Reducibility::Semireducible),
        ("opaqueTrue", "Bool.true", Reducibility::Irreducible),
        ("selectedBranch", "Bool.false", Reducibility::Reducible),
    ] {
        env = definition(&env, text, constant("Bool"), constant(value), status);
    }
    definition(
        &env,
        "visibleIdentity",
        Expr::forall_e(
            name("x"),
            constant("Bool"),
            constant("Bool"),
            BinderInfo::Default,
        ),
        lam(constant("Bool"), bound(0)),
        Reducibility::Reducible,
    )
}

fn choose(major: Expr, branch: Expr) -> Expr {
    app(
        Expr::const_(name("Bool.rec"), vec![Level::one()]),
        [
            lam(constant("Bool"), constant("Bool")),
            constant("Bool.false"),
            branch,
            major,
        ],
    )
}

fn core(ctx: &mut Context, input: &Expr) -> Result<Expr, NatDefinitionElabError> {
    ctx.with_simp_reduction_config(|this| {
        this.reduce_source_core(input, UnificationTransparency::Abbreviations, false)
    })
}

#[test]
fn demanded_aliases_reduce_without_unfolding_the_head_or_selected_branch() {
    let env = environment();
    let mut ctx = Context::new(&env, limits());
    let alias = constant("visibleTrue");
    let unchanged = core(&mut ctx, &alias).unwrap();
    assert!(std::ptr::eq(alias.node(), unchanged.node()));
    let input = choose(alias, constant("selectedBranch"));
    assert_eq!(core(&mut ctx, &input).unwrap(), constant("selectedBranch"));

    // The selected inner branch is itself demanded by the outer recursor,
    // whereas the final branch must return to the original no-delta policy.
    let nested = choose(
        choose(constant("visibleTrue"), constant("visibleTrue")),
        constant("selectedBranch"),
    );
    assert_eq!(core(&mut ctx, &nested).unwrap(), constant("selectedBranch"));
    assert_eq!(ctx.txn.env, env);
    assert!(ctx.txn.mvars.is_empty());
}

#[test]
fn failed_demands_preserve_original_majors_and_partial_applications() {
    let mut ctx = Context::new(&environment(), limits());
    let local = FVarId(name("flag"));
    ctx.txn.lctx.add_param(
        local.clone(),
        local.0.clone(),
        constant("Bool"),
        BinderInfo::Default,
    );
    let neutral = Expr::app(constant("visibleIdentity"), Expr::fvar(local));
    for input in [
        choose(constant("ordinaryTrue"), constant("Bool.true")),
        choose(constant("opaqueTrue"), constant("Bool.true")),
        choose(neutral.clone(), constant("Bool.true")),
        choose(
            choose(neutral, constant("visibleTrue")),
            constant("Bool.true"),
        ),
        app(
            Expr::const_(name("Bool.rec"), vec![Level::one()]),
            [
                lam(constant("Bool"), constant("Bool")),
                constant("selectedBranch"),
                constant("visibleTrue"),
            ],
        ),
    ] {
        let reduced = core(&mut ctx, &input).unwrap();
        assert!(std::ptr::eq(input.node(), reduced.node()), "{input:?}");
    }
}

#[test]
fn demanded_reduction_keeps_beta_iota_zeta_and_local_let_controls() {
    let mut ctx = Context::new(&environment(), limits());
    let branch = constant("Bool.true");
    for (major, config) in [
        (
            Expr::app(lam(constant("Bool"), bound(0)), constant("visibleTrue")),
            SimpReductionConfig {
                beta: false,
                ..Default::default()
            },
        ),
        (
            constant("visibleTrue"),
            SimpReductionConfig {
                iota: false,
                ..Default::default()
            },
        ),
        (
            Expr::let_e(
                name("major"),
                constant("Bool"),
                constant("visibleTrue"),
                bound(0),
                false,
            ),
            SimpReductionConfig {
                zeta: false,
                ..Default::default()
            },
        ),
    ] {
        let input = choose(major, branch.clone());
        ctx.simp_reductions = Some(config);
        assert_eq!(core(&mut ctx, &input).unwrap(), input);
        assert!(ctx.simp_active_reductions.is_none());
        ctx.simp_reductions = Some(SimpReductionConfig::default());
        assert_eq!(core(&mut ctx, &input).unwrap(), branch);
    }

    let local = FVarId(name("localMajor"));
    ctx.txn.lctx.add_let(
        local.clone(),
        local.0.clone(),
        constant("Bool"),
        constant("visibleTrue"),
    );
    let input = choose(Expr::fvar(local), branch.clone());
    assert_eq!(core(&mut ctx, &input).unwrap(), input);
    ctx.simp_reductions = Some(SimpReductionConfig {
        zeta_delta: true,
        ..Default::default()
    });
    assert_eq!(core(&mut ctx, &input).unwrap(), branch);
}

#[test]
fn projections_demand_only_reducible_receivers_and_preserve_field_policy() {
    let mut env = environment();
    for declaration in record_declarations(
        &RecordSpec {
            name: name("DemandBox"),
            level_params: vec![],
            parameters: vec![],
            fields: vec![LocalDecl {
                id: FVarId(name("value")),
                user_name: name("value"),
                type_: constant("Bool"),
                value: None,
                binder_info: BinderInfo::Default,
                index: 0,
            }],
            result_level: Level::one(),
            is_class: false,
        },
        RecordBudget::default(),
    )
    .unwrap()
    {
        env = publish(&env, declaration);
    }
    env = definition(
        &env,
        "visibleBox",
        constant("DemandBox"),
        Expr::app(constant("DemandBox.mk"), constant("selectedBranch")),
        Reducibility::Reducible,
    );
    env = definition(
        &env,
        "boxIdentity",
        Expr::forall_e(
            name("x"),
            constant("DemandBox"),
            constant("DemandBox"),
            BinderInfo::Default,
        ),
        lam(constant("DemandBox"), bound(0)),
        Reducibility::Reducible,
    );
    let mut ctx = Context::new(&env, limits());
    let input = Expr::proj(name("DemandBox"), 0, constant("visibleBox"));
    assert_eq!(core(&mut ctx, &input).unwrap(), constant("selectedBranch"));
    ctx.simp_reductions = Some(SimpReductionConfig {
        proj: false,
        ..Default::default()
    });
    assert_eq!(core(&mut ctx, &input).unwrap(), input);
    ctx.simp_reductions = None;
    let local = FVarId(name("box"));
    ctx.txn.lctx.add_param(
        local.clone(),
        local.0.clone(),
        constant("DemandBox"),
        BinderInfo::Default,
    );
    let stuck = Expr::proj(
        name("DemandBox"),
        0,
        Expr::app(constant("boxIdentity"), Expr::fvar(local)),
    );
    let unchanged = core(&mut ctx, &stuck).unwrap();
    assert!(std::ptr::eq(stuck.node(), unchanged.node()));
}

#[test]
fn quotient_majors_use_the_same_scoped_full_reduction() {
    let mut env = environment();
    env = publish(&env, crate::seed::eq_seed_declaration());
    env = publish(&env, crate::seed::quotient_seed_declaration());
    let nat = constant("Nat");
    let equality = |left, right| {
        app(
            Expr::const_(name("Eq"), vec![Level::one()]),
            [nat.clone(), left, right],
        )
    };
    let relation = lam(nat.clone(), lam(nat.clone(), equality(bound(1), bound(0))));
    let quotient_type = app(
        Expr::const_(name("Quot"), vec![Level::one()]),
        [nat.clone(), relation.clone()],
    );
    env = definition(
        &env,
        "visibleQuotient",
        quotient_type,
        app(
            Expr::const_(name("Quot.mk"), vec![Level::one()]),
            [nat.clone(), relation.clone(), number(7)],
        ),
        Reducibility::Reducible,
    );
    let respects = lam(
        nat.clone(),
        lam(nat.clone(), lam(equality(bound(1), bound(0)), bound(0))),
    );
    let input = app(
        Expr::const_(name("Quot.lift"), vec![Level::one(), Level::one()]),
        [
            nat.clone(),
            relation,
            nat.clone(),
            lam(nat, bound(0)),
            respects,
            constant("visibleQuotient"),
        ],
    );
    let mut ctx = Context::new(&env, limits());
    assert_eq!(core(&mut ctx, &input).unwrap(), number(7));
    ctx.simp_reductions = Some(SimpReductionConfig {
        iota: false,
        ..Default::default()
    });
    assert_eq!(core(&mut ctx, &input).unwrap(), input);
}

#[test]
fn closed_numerals_and_custom_instances_keep_their_transparency_and_values() {
    let mut env = environment();
    assert!(matches!(
        env.find(&name("Nat.rec")),
        Some(ConstantInfo::Rec(_))
    ));
    for declaration in crate::instances::numeric::declarations()
        .unwrap()
        .declarations
    {
        let selected = match &declaration {
            Declaration::Inductive(block) => block.types[0].base.name == name("OfNat"),
            Declaration::Defn(value) => {
                [name("OfNat.ofNat"), name("instOfNatNat")].contains(&value.base.name)
            }
            _ => false,
        };
        if selected {
            env = publish(&env, declaration);
        }
    }
    // The pin leaves class fields semireducible and marks instances
    // instance-reducible. A reducible constructor demand must not widen this.
    env = register(&env, &name("OfNat.ofNat"), Reducibility::Semireducible).unwrap();
    env = crate::instances::register_class(&env, &name("OfNat")).unwrap();
    env = crate::instances::register_instance(&env, &name("instOfNatNat"), 100).unwrap();
    env = definition(
        &env,
        "customZero",
        app(
            Expr::const_(name("OfNat"), vec![Level::zero()]),
            [constant("Nat"), number(0)],
        ),
        app(
            Expr::const_(name("OfNat.mk"), vec![Level::zero()]),
            [constant("Nat"), number(0), number(1)],
        ),
        Reducibility::InstanceReducible,
    );
    env = crate::instances::register_instance(&env, &name("customZero"), 1000).unwrap();
    let Some(ConstantInfo::Defn(projection)) = env.find(&name("OfNat.ofNat")).cloned() else {
        panic!("admitted OfNat field must be a definition");
    };
    // unfoldProjInst? narrows the named field's receiver even when the
    // same dictionary, reduced on its own at .implicit, exposes a constructor.
    let implicit = register(&env, &name("customZero"), Reducibility::ImplicitReducible).unwrap();
    let mut trial = Context::new(&implicit, limits());
    let dictionary = constant("customZero");
    let major = app(
        Expr::const_(name("OfNat.ofNat"), vec![Level::zero()]),
        [constant("Nat"), number(0), dictionary.clone()],
    );
    assert_ne!(
        trial
            .reduce_source_head(&dictionary, UnificationTransparency::Implicit, false)
            .unwrap(),
        dictionary
    );
    for mode in [
        UnificationTransparency::Instances,
        UnificationTransparency::Implicit,
    ] {
        assert_eq!(
            trial.reduce_source_head(&major, mode, false).unwrap(),
            major
        );
    }
    assert_eq!(
        trial
            .unfold_simp_definition(&major, &projection, false)
            .unwrap(),
        major
    );
    let mut ctx = Context::new(&env, limits());
    for (instance, value, answer) in [
        (
            Expr::app(constant("instOfNatNat"), number(0)),
            number(0),
            number(7),
        ),
        (constant("customZero"), number(1), number(9)),
    ] {
        let major = app(
            Expr::const_(name("OfNat.ofNat"), vec![Level::zero()]),
            [constant("Nat"), number(0), instance],
        );
        assert_eq!(
            ctx.unfold_simp_definition(&major, &projection, false)
                .unwrap(),
            value
        );
        ctx.simp_reductions = Some(SimpReductionConfig {
            proj: false,
            ..Default::default()
        });
        assert_eq!(
            ctx.unfold_simp_definition(&major, &projection, false)
                .unwrap(),
            major
        );
        ctx.simp_reductions = Some(SimpReductionConfig {
            beta: false,
            ..Default::default()
        });
        // Delta still consumes the named instance's own parameters.
        assert_eq!(
            ctx.unfold_simp_definition(&major, &projection, false)
                .unwrap(),
            value
        );
        ctx.simp_reductions = None;
        let input = app(
            Expr::const_(name("Nat.rec"), vec![Level::one()]),
            [
                lam(constant("Nat"), constant("Nat")),
                number(7),
                lam(constant("Nat"), lam(constant("Nat"), number(9))),
                major,
            ],
        );
        assert_eq!(core(&mut ctx, &input).unwrap(), input);
        assert_eq!(
            ctx.reduce_source_core(&input, UnificationTransparency::Instances, false)
                .unwrap(),
            answer
        );
    }

    let local = FVarId(name("localNumeralDictionary"));
    ctx.txn.lctx.add_let(
        local.clone(),
        local.0.clone(),
        app(
            Expr::const_(name("OfNat"), vec![Level::zero()]),
            [constant("Nat"), number(0)],
        ),
        constant("customZero"),
    );
    let local_major = app(
        Expr::const_(name("OfNat.ofNat"), vec![Level::zero()]),
        [constant("Nat"), number(0), Expr::fvar(local)],
    );
    assert_eq!(
        ctx.unfold_simp_definition(&local_major, &projection, false)
            .unwrap(),
        local_major
    );
    ctx.simp_reductions = Some(SimpReductionConfig {
        zeta_delta: true,
        ..Default::default()
    });
    assert_eq!(
        ctx.unfold_simp_definition(&local_major, &projection, false)
            .unwrap(),
        number(1)
    );
    let partial = app(
        Expr::const_(name("OfNat.ofNat"), vec![Level::zero()]),
        [constant("Nat"), number(0)],
    );
    assert_eq!(
        ctx.unfold_simp_definition(&partial, &projection, true)
            .unwrap(),
        partial
    );
}

#[test]
fn demanded_reduction_is_metered_and_uses_heap_continuations() {
    let env = environment();
    let input = choose(constant("visibleTrue"), constant("selectedBranch"));
    let mut control = Context::new(&env, limits());
    assert_eq!(
        core(&mut control, &input).unwrap(),
        constant("selectedBranch")
    );
    let mut limited = Context::new(&env, limits());
    limited.simp_reductions = Some(SimpReductionConfig::default());
    limited.txn.budget.max_heartbeats = control.txn.budget.heartbeats_consumed - 1;
    assert!(matches!(
        core(&mut limited, &input),
        Err(NatDefinitionElabError::Inference(
            SourceInferenceError::ResourceLimit
        ))
    ));
    assert!(limited.simp_active_reductions.is_none());
    assert_eq!(limited.txn.env, env);
    assert!(limited.txn.mvars.is_empty());
    std::thread::Builder::new()
        .stack_size(64 * 1024)
        .spawn(move || {
            let mut input = constant("visibleTrue");
            for _ in 0..2_000 {
                input = choose(input, constant("visibleTrue"));
            }
            let mut ctx = Context::new(&env, Budget::for_stack_bytes(64 * 1024));
            assert_eq!(core(&mut ctx, &input).unwrap(), constant("visibleTrue"));
        })
        .unwrap()
        .join()
        .unwrap();
}
