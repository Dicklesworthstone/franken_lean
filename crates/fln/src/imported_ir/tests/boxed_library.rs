use super::*;

#[test]
fn pinned_library_callbacks_execute_across_modules_and_replay() {
    let library = fixture();
    let policy = bounded_partition(&[("Nat.min", "library-code"), ("Nat.blt", "library-code")]);
    for (owner, high, low) in [("Nat.min", "2", "2"), ("Nat.blt", "1", "0")] {
        let wrapper = Name::str(name(owner), "_boxed");
        let caller = function(
            "User.apply",
            2,
            vec![
                binding(
                    3,
                    IrExpr::Pap {
                        function: wrapper.clone(),
                        args: vec![IrArg::Var(1)],
                    },
                ),
                binding(
                    4,
                    IrExpr::Ap {
                        x: 3,
                        args: vec![IrArg::Var(2)],
                    },
                ),
            ],
            IrArg::Var(4),
        );
        let users = BTreeSet::from([caller.name().clone()]);
        let modules = [library.clone(), module(vec![caller])];
        for (inputs, expected) in [([2, 9], high), ([9, 2], low)] {
            let compiled = compile(
                &modules,
                &name("User.apply"),
                &inputs.map(nat),
                &policy,
                &users,
                IrExecutionLimits::default(),
            )
            .unwrap();
            assert_native_owned_result(&compiled, expected);
            assert_eq!(
                compiled
                    .reference_functions()
                    .iter()
                    .map(|f| f.name.clone())
                    .collect::<BTreeSet<_>>(),
                BTreeSet::from([name("User.apply"), name(owner), wrapper.clone()]),
            );
        }
    }
}

#[test]
fn pinned_library_wrappers_unbox_float_parameters_before_forwarding() {
    let library = crate::decode_ir_artifact(
        include_bytes!("../../../../fln-olean/fixtures/ir/FloatModule.ir"),
        32 * 1024 * 1024,
    )
    .unwrap();
    let policy = bounded_partition(&[
        ("float64Add", "library-code"),
        ("float32Add", "library-code"),
    ]);
    for (entry, ty, inputs, expected) in [
        (
            "float64Add._boxed",
            IrType::Float,
            [1.5f64.to_bits(), 2.5f64.to_bits()],
            4.0f64.to_bits(),
        ),
        (
            "float32Add._boxed",
            IrType::Float32,
            [u64::from(1.5f32.to_bits()), u64::from(2.5f32.to_bits())],
            u64::from(4.0f32.to_bits()),
        ),
    ] {
        let compiled = compile(
            std::slice::from_ref(&library),
            &name(entry),
            &inputs.map(|bits| float_argument(&ty, bits)),
            &policy,
            &BTreeSet::new(),
            IrExecutionLimits::default(),
        )
        .unwrap();
        assert_float_ir_bits(&compiled, &ty, expected);
    }
}

#[test]
fn changed_boxed_adapters_cannot_inherit_the_library_class() {
    let library = fixture();
    let policy = bounded_partition(&[("Nat.blt", "library-code")]);
    let wrapper = name("Nat.blt._boxed");
    for mutation in 0..8 {
        let mut changed = library.clone();
        let Some(IrDecl::Function {
            params,
            body,
            result,
            sorry_dep,
            ..
        }) = changed.decls.iter_mut().find(|d| d.name() == &wrapper)
        else {
            panic!("missing pin-produced wrapper")
        };
        match mutation {
            0 => params[0].borrow = true,
            1 => *result = IrType::TObject,
            2 => *sorry_dep = Some(name("sorryAx")),
            3 | 4 => {
                let IrStmt::VDecl {
                    expr: IrExpr::Fap { function, args },
                    ..
                } = &mut body.stmts[0]
                else {
                    panic!("missing owner call")
                };
                if mutation == 3 {
                    *function = name("Nat.ble");
                } else {
                    args.swap(0, 1);
                }
            }
            5 => {
                body.stmts.remove(1);
            }
            6 => body.stmts.push(number(15, 42)),
            7 => *body.terminal = IrTerminal::Ret(IrArg::Var(params[0].x)),
            _ => unreachable!(),
        }
        assert!(
            matches!(
                compile(&[changed], &wrapper, &[nat(2), nat(3)], &policy,
                    &BTreeSet::new(), IrExecutionLimits::default()),
                Err(IrExecutionError::Unclassified(ref n)) if n == &wrapper
            ),
            "mutation {mutation} passed the adapter check"
        );
    }
    for class in ["toolchain-api", "user-facing-data"] {
        let policy = bounded_partition(&[("Nat.blt", class)]);
        assert!(
            compile(
                std::slice::from_ref(&library),
                &wrapper,
                &[nat(2), nat(3)],
                &policy,
                &BTreeSet::new(),
                IrExecutionLimits::default()
            )
            .is_err()
        );
    }
}

#[test]
fn structurally_matching_wrapper_must_still_have_unique_binders() {
    let mut library = fixture();
    let wrapper = name("Nat.blt._boxed");
    let Some(IrDecl::Function { params, body, .. }) =
        library.decls.iter_mut().find(|d| d.name() == &wrapper)
    else {
        panic!("missing pin-produced wrapper")
    };
    // The shape still directly boxes and returns the owner's result, but
    // the call's temporary shadows an argument. Structural IR validation
    // must reject the complete selected module before any lowering.
    let shadow = params[0].x;
    let IrStmt::VDecl { x, .. } = &mut body.stmts[0] else {
        panic!("missing owner call")
    };
    *x = shadow;
    let IrStmt::VDecl {
        expr: IrExpr::Box { x, .. },
        ..
    } = &mut body.stmts[3]
    else {
        panic!("missing result boxing")
    };
    *x = shadow;
    assert!(matches!(
        compile(&[library], &wrapper, &[nat(2), nat(3)], &bounded_partition(&[("Nat.blt", "library-code")]),
            &BTreeSet::new(), IrExecutionLimits::default()),
        Err(IrExecutionError::IrValidation(IrTypeValidationError::Structural(error)))
            if matches!(error.kind, fln_olean::ir_validate::IrValidationErrorKind::DuplicateIndex { index } if index == shadow)
    ));
}

#[test]
fn pin_reduced_recursor_callback_checks_both_forwarders() {
    let mut library = fixture();
    let owner = name("Nat.recCompiled");
    let reduced = Name::str(owner.clone(), "_redArg");
    let wrapper = Name::str(reduced.clone(), "_boxed");
    let caller = function(
        "User.recurse",
        2,
        vec![
            binding(
                3,
                IrExpr::Pap {
                    function: name("Nat.add"),
                    args: vec![],
                },
            ),
            binding(
                4,
                IrExpr::Pap {
                    function: wrapper.clone(),
                    args: vec![IrArg::Var(1), IrArg::Var(3)],
                },
            ),
            binding(
                5,
                IrExpr::Ap {
                    x: 4,
                    args: vec![IrArg::Var(2)],
                },
            ),
        ],
        IrArg::Var(5),
    );
    let policy = bounded_partition(&[("Nat.recCompiled", "library-code")]);
    let run = |library: &IrModule, iterations| {
        compile(
            &[library.clone(), module(vec![caller.clone()])],
            caller.name(),
            &[nat(10), nat(iterations)],
            &policy,
            &BTreeSet::from([caller.name().clone()]),
            IrExecutionLimits::default(),
        )
    };
    for (iterations, expected) in [(0, "10"), (4, "16")] {
        let compiled = run(&library, iterations).unwrap();
        assert_native_owned_result(&compiled, expected);
        assert_eq!(
            compiled
                .reference_functions()
                .iter()
                .map(|f| f.name.clone())
                .collect::<BTreeSet<_>>(),
            BTreeSet::from([
                owner.clone(),
                reduced.clone(),
                wrapper.clone(),
                caller.name().clone()
            ]),
        );
    }
    let modules = [library.clone(), module(vec![caller.clone()])];
    let prepare = |policy: &VerifiedPartition, users: &BTreeSet<Name>| {
        compile(
            &modules,
            caller.name(),
            &[nat(10), nat(4)],
            policy,
            users,
            IrExecutionLimits::default(),
        )
    };
    for helper in [&reduced, &wrapper] {
        let users = BTreeSet::from([caller.name().clone(), helper.clone()]);
        assert!(matches!(prepare(&policy, &users),
            Err(IrExecutionError::UserOverridesCensus(ref name)) if name == helper));
    }

    // User attribution only grants the explicitly listed functions. No IR
    // adapter may inherit it from a user-specified parent or sibling.
    let no_census = bounded_partition(&[]);
    let mut users = BTreeSet::from([caller.name().clone(), owner.clone()]);
    assert!(matches!(prepare(&no_census, &users),
        Err(IrExecutionError::Unclassified(ref name)) if name == &wrapper));
    users.insert(wrapper.clone());
    assert!(matches!(prepare(&no_census, &users),
        Err(IrExecutionError::Unclassified(ref name)) if name == &reduced));
    users.insert(reduced.clone());
    assert_native_owned_result(&prepare(&no_census, &users).unwrap(), "16");

    // Even a perfect boxed wrapper cannot lend library authority to a
    // similarly named _redArg when the classified owner does not delegate.
    let Some(IrDecl::Function { body, .. }) = library.decls.iter_mut().find(|d| d.name() == &owner)
    else {
        panic!("missing pin-produced recursor")
    };
    body.stmts.clear();
    body.terminal = Box::new(IrTerminal::Ret(IrArg::Var(2)));
    assert!(
        matches!(run(&library, 4), Err(IrExecutionError::Unclassified(ref n)) if n == &reduced)
    );
}
