//! The platform producer uses actual Prelude declarations, with neither an
//! admitted IO closure nor a manufactured platform-width definition.
use super::*;

fn platform_environment(fixture: &Fixture) -> Environment {
    let needed = super::super::super::actual_dependencies(
        &fixture.environment,
        &[
            "System.Platform.getNumBits",
            "System.Platform.numBits",
            "Unit.unit",
            // The compiler's inert proof slot is the checked Bool.false
            // scalar. Keep its real model even though it is not a logical
            // dependency of the platform producer's subtype.
            "Bool.false",
            "Nat.rec",
            "Nat.pred",
        ],
    );
    let mut environment = Environment::new();
    for label in &needed {
        environment = environment
            .with_entry(fixture.environment.entry(label).unwrap())
            .unwrap();
    }
    for (label, entries) in &fixture.externs {
        if needed.contains(label) {
            environment = externs::register(&environment, label, entries.clone()).unwrap();
        }
    }
    assert!(!environment.contains(&name("USize")));
    assert!(!environment.contains(&name("IO.Error")));
    environment
}

fn evaluation_steps(engine: &Engine, expression: &str, expected: Option<&str>) -> u64 {
    let source = format!("#eval {expression}");
    let result = engine
        .execute_source_commands_with_checks(
            source.as_bytes(),
            &KVMap::new(),
            EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
        )
        .unwrap_or_else(|error| panic!("{source}: {error:?}"))
        .into_complete()
        .unwrap();
    let execution = &result.batch.executions[result.batch.source_evaluation_indices[0]];
    let VmExit::Returned(value) = &execution.exit else {
        panic!("completed platform source: {:?}", execution.exit);
    };
    if let Some(expected) = expected {
        assert_eq!(
            fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
            Some(expected)
        );
    }
    value.usage.steps
}

#[test]
fn actual_platform_width_rebuilds_its_subtype_and_retains_strict_unit_work() {
    with_fixture(|fixture| {
        let rows = inventory(PLATFORM_DEPENDENCIES);
        assert_eq!(rows.len(), 20);
        assert_eq!(
            rows.keys().cloned().collect::<BTreeSet<_>>(),
            super::super::super::actual_dependencies(
                &fixture.environment,
                &["System.Platform.getNumBits"],
            )
        );
        let environment = platform_environment(fixture);
        for (label, digest) in rows {
            assert_eq!(environment.entry(&label).unwrap().digest().to_hex(), digest);
        }
        assert!(matches_word(&environment, "System.Platform.getNumBits").unwrap());
        assert_eq!(std::mem::size_of::<usize>(), 8);
        let engine = Engine::from_environment(environment);
        execute_and_replay(
            &engine,
            "#eval System.Platform.numBits\n#eval Subtype.val (System.Platform.getNumBits ())\n#eval (let f := System.Platform.getNumBits; Subtype.val (f ()))",
            &[
                Expected::Nat("64"),
                Expected::Nat("64"),
                Expected::Nat("64"),
            ],
        );
        let engine = checked_source(
            engine.environment().clone(),
            // A dead source let disappears before lowering. Keep it as a
            // control and make the live result depend on every recursive step.
            b"def deadWork (n : Nat) : Unit := let spent := Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih) n; ()\n\
              def unitWork (n : Nat) : Unit := Nat.rec (motive := fun _ => Unit) () (fun _ ih => ih) n",
        );
        assert_eq!(
            evaluation_steps(&engine, "deadWork 20", None),
            evaluation_steps(&engine, "deadWork 0", None),
            "the unused source binding is erased"
        );
        let work = evaluation_steps(&engine, "unitWork 20", None)
            - evaluation_steps(&engine, "unitWork 0", None);
        assert!(work > 0, "the strictness witness performs real VM work");
        assert_eq!(
            evaluation_steps(
                &engine,
                "Subtype.val (System.Platform.getNumBits (unitWork 20))",
                Some("64"),
            ) - evaluation_steps(
                &engine,
                "Subtype.val (System.Platform.getNumBits (unitWork 0))",
                Some("64"),
            ),
            work,
            "the ignored native Unit receiver is evaluated exactly once"
        );
    });
}

#[test]
fn platform_models_metadata_cache_and_budget_never_fall_back_to_an_inhabitant() {
    with_fixture(|fixture| {
        let root = name("System.Platform.getNumBits");
        let without_extern = rebuild(fixture, None, Some(&root));
        assert!(!matches_word(&without_extern, "System.Platform.getNumBits").unwrap());
        // The ordinary word contract permits absent metadata on an indirect
        // model dependency. That warmed cache cannot authorize its native call.
        assert!(matches_word(&without_extern, "USize.ofNat").unwrap());
        let checked = checked_source(
            without_extern,
            b"def warmPlatformWord : USize := USize.ofNat 7\ndef unavailablePlatform := System.Platform.getNumBits",
        );
        let body = |label| match checked.environment().find(&name(label)).unwrap() {
            ConstantInfo::Defn(value) => value.value.clone(),
            _ => panic!("checked platform cache control"),
        };
        let mut preparation =
            crate::runtime::Preparation::new(checked.environment(), IngressLimits::default());
        preparation.expression(&body("warmPlatformWord")).unwrap();
        assert_eq!(
            preparation
                .expression(&body("unavailablePlatform"))
                .unwrap(),
            c("System.Platform.getNumBits"),
            "a warm word cache cannot synthesize a native platform wrapper"
        );
        assert!(matches!(
            checked.execute_source_definition(
                b"def unavailablePlatformWidth : Nat := System.Platform.numBits",
                &KVMap::new(),
                EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
            ),
            Err(EngineExecutionError::Ingress(IngressError::UnknownConstant { name: missing, .. }))
                if missing == root
        ));

        for entry in [
            ExternEntry::Opaque,
            ExternEntry::Standard {
                backend: name("all"),
                symbol: "foreign_platform_width".to_owned(),
            },
        ] {
            let changed = externs::register(&fixture.environment, &root, vec![entry]).unwrap();
            assert!(matches!(
                matches_word(&changed, "System.Platform.getNumBits"),
                Err(IngressError::UnsupportedNode { .. })
            ));
        }
        for missing in ["Unit", "Subtype.mk", "Or.inr"] {
            assert!(matches!(
                matches_word(
                    &rebuild(fixture, Some(&name(missing)), None),
                    "System.Platform.getNumBits",
                ),
                Err(IngressError::UnsupportedNode { .. })
            ));
        }

        let Some(ConstantInfo::Opaque(original)) = fixture.environment.find(&root) else {
            panic!("actual opaque platform producer");
        };
        let ExprNode::Lam {
            binder_name,
            binder_type,
            binder_info,
            body,
        } = original.value.node()
        else {
            panic!("actual platform inhabitant lambda");
        };
        let mut head = body.clone();
        let mut args = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            args.push(a.clone());
            head = f.clone();
        }
        args.reverse();
        assert_eq!(args.len(), 4);
        let natural = |value| {
            Expr::lit(fln_core::expr::Literal::Nat(
                fln_core::expr::NatLit::from_u64(value),
            ))
        };
        let equality = |right| {
            apply(
                Expr::const_(name("Eq"), vec![Level::one()]),
                [c("Nat"), natural(32), natural(right)],
            )
        };
        args[2] = natural(32);
        args[3] = apply(
            c("Or.inl"),
            [
                equality(32),
                equality(64),
                apply(
                    Expr::const_(name("Eq.refl"), vec![Level::one()]),
                    [c("Nat"), natural(32)],
                ),
            ],
        );
        let mut changed = original.clone();
        changed.value = Expr::lam(
            binder_name.clone(),
            binder_type.clone(),
            apply(head, args),
            *binder_info,
        );
        let admitted = Engine::from_environment(rebuild(fixture, Some(&root), None))
            .admit_declaration(
                Declaration::Opaque(changed),
                &KVMap::new(),
                EngineAdmissionLimits::for_stack_bytes(STACK),
            )
            .expect("32 is an independently checked inhabitant of the actual subtype")
            .into_complete()
            .unwrap();
        let changed = externs::register(
            admitted.engine.environment(),
            &root,
            fixture.externs[&root].clone(),
        )
        .unwrap();
        assert!(matches!(
            matches_word(&changed, "System.Platform.getNumBits"),
            Err(IngressError::UnsupportedNode { .. })
        ));
        let engine = Engine::from_environment(changed);
        assert!(matches!(
            engine.execute_source_definition(
                b"def alteredPlatformWidth : Nat := System.Platform.numBits",
                &KVMap::new(),
                EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
            ),
            Err(EngineExecutionError::Ingress(
                IngressError::UnsupportedNode { .. }
            ))
        ));

        let environment = platform_environment(fixture);
        let mut work = 0;
        assert!(
            word_matches(
                &environment,
                &root,
                &mut None,
                &mut work,
                IngressLimits::default()
            )
            .unwrap()
        );
        assert!(matches!(
            word_matches(
                &environment,
                &root,
                &mut None,
                &mut 0,
                IngressLimits {
                    max_nodes: work - 1,
                    ..IngressLimits::default()
                }
            ),
            Err(IngressError::ResourceLimit {
                resource: IngressResource::Nodes,
                ..
            })
        ));
    });
}

fn platform_os_fixture() -> Option<(Environment, BTreeMap<Name, Vec<ExternEntry>>)> {
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.36.0/lib/lean")
            })
        })
        .filter(|library| library.is_dir());
    let Some(library) = library else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the actual pinned Reference library is required"
        );
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return None;
    };
    let mut constants = BTreeMap::new();
    let mut actual_externs = BTreeMap::new();
    for module in ["Init/Prelude", "Init/System/Platform"] {
        let path = library.join(module).with_extension("olean");
        let parts = [
            std::fs::read(&path).unwrap(),
            std::fs::read(path.with_extension("olean.server")).unwrap(),
            std::fs::read(path.with_extension("olean.private")).unwrap(),
        ];
        let decoded = decode_olean_module_artifacts(
            &parts[0],
            &parts[1],
            &parts[2],
            OleanDecodeLimits::new(BYTES),
        )
        .unwrap();
        let view = if decoded.module.is_module {
            fln_olean::region::OleanView::parse_with_dependencies(
                &parts[2],
                &[parts[0].as_slice(), parts[1].as_slice()],
            )
        } else {
            fln_olean::region::OleanView::parse(&parts[0])
        }
        .unwrap();
        let blocks = view
            .extension_payloads(OleanWalkBudget::default(), BYTES)
            .unwrap();
        let extensions = metadata::decode(&blocks, metadata::DecodeLimits::default()).unwrap();
        for row in extensions.externs {
            let entries: Vec<_> = row
                .entries
                .into_iter()
                .map(|entry| match entry {
                    metadata::ExternEntry::Adhoc { backend } => ExternEntry::Adhoc { backend },
                    metadata::ExternEntry::Inline { backend, pattern } => {
                        ExternEntry::Inline { backend, pattern }
                    }
                    metadata::ExternEntry::Standard { backend, symbol } => {
                        ExternEntry::Standard { backend, symbol }
                    }
                    metadata::ExternEntry::Opaque => ExternEntry::Opaque,
                })
                .collect();
            actual_externs.insert(row.declaration, entries);
        }
        for info in decoded.constants {
            constants.entry(info.name().clone()).or_insert(info);
        }
    }
    let raw_env = environment_from_constants(constants.into_values());
    let needed = super::super::super::actual_dependencies(
        &raw_env,
        &[
            "System.Platform.getIsWindows",
            "System.Platform.getIsOSX",
            "System.Platform.getIsLinux",
            "System.Platform.getIsEmscripten",
            "System.Platform.isWindows",
            "System.Platform.isOSX",
            "System.Platform.isLinux",
            "System.Platform.isEmscripten",
            "Unit.unit",
            "Bool.rec",
            "Inhabited.rec",
            "Nat.rec",
        ],
    );
    let mut environment = Environment::new();
    for label in &needed {
        environment = environment
            .with_entry(raw_env.entry(label).unwrap())
            .unwrap();
    }
    let mut kept_externs = BTreeMap::new();
    for (label, entries) in actual_externs {
        if needed.contains(&label) {
            environment = externs::register(&environment, &label, entries.clone()).unwrap();
            kept_externs.insert(label, entries);
        }
    }
    Some((environment, kept_externs))
}

fn rebuild_os(
    environment: &Environment,
    extern_map: &BTreeMap<Name, Vec<ExternEntry>>,
    missing: Option<&Name>,
    omit_extern: Option<&Name>,
) -> Environment {
    let mut rebuilt = Environment::new();
    for (label, _) in environment.constants() {
        if missing != Some(label) {
            rebuilt = rebuilt
                .with_entry(environment.entry(label).unwrap())
                .unwrap();
        }
    }
    for (label, entries) in extern_map {
        if missing != Some(label) && omit_extern != Some(label) {
            rebuilt = externs::register(&rebuilt, label, entries.clone()).unwrap();
        }
    }
    rebuilt
}

fn expected_bool(flag: bool) -> Expected {
    Expected::Nat(if flag { "1" } else { "0" })
}

#[test]
fn actual_platform_predicates_execute_replay_and_retain_strict_unit_work() {
    std::thread::Builder::new()
        .name("fln-platform-os-positive".to_owned())
        .stack_size(STACK)
        .spawn(|| {
            let Some((environment, _)) = platform_os_fixture() else {
                return;
            };
            for predicate in PlatformPredicate::ALL {
                assert!(
                    platform_predicate_matches(
                        &environment,
                        predicate,
                        None,
                        &mut None,
                        &mut 0,
                        IngressLimits::default(),
                    )
                    .unwrap(),
                    "pinned {} must match its checked contract",
                    predicate.source_name().to_display_string(),
                );
            }
            let engine = Engine::from_environment(environment);
            // The pin refuses an explicit Bool.rec in executable code. A match
            // observes the same branch choice via the generated eliminator.
            execute_and_replay(
                &engine,
                "#eval System.Platform.isWindows\n\
                 #eval System.Platform.isOSX\n\
                 #eval System.Platform.isLinux\n\
                 #eval System.Platform.isEmscripten\n\
                 #eval (let f := System.Platform.getIsLinux; f ())\n\
                 #eval match System.Platform.getIsLinux () with | .false => 10 | .true => 20",
                &[
                    expected_bool(cfg!(target_os = "windows")),
                    expected_bool(cfg!(target_os = "macos")),
                    expected_bool(cfg!(target_os = "linux")),
                    expected_bool(cfg!(target_os = "emscripten")),
                    expected_bool(cfg!(target_os = "linux")),
                    Expected::Nat(if cfg!(target_os = "linux") { "20" } else { "10" }),
                ],
            );
            let engine = checked_source(
                engine.environment().clone(),
                b"def unitWork (n : Nat) : Unit := Nat.rec (motive := fun _ => Unit) () (fun _ ih => ih) n",
            );
            let work = evaluation_steps(&engine, "unitWork 20", None)
                - evaluation_steps(&engine, "unitWork 0", None);
            assert!(work > 0, "the strictness witness performs real VM work");
            let expected = if cfg!(target_os = "linux") { "1" } else { "0" };
            assert_eq!(
                evaluation_steps(&engine, "System.Platform.getIsLinux (unitWork 20)", Some(expected))
                    - evaluation_steps(
                        &engine,
                        "System.Platform.getIsLinux (unitWork 0)",
                        Some(expected),
                    ),
                work,
                "the ignored native Unit receiver is evaluated exactly once"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn platform_predicates_refuse_missing_foreign_altered_initialized_and_preserve_implemented_by() {
    std::thread::Builder::new()
        .name("fln-platform-os-negative".to_owned())
        .stack_size(STACK)
        .spawn(|| {
            let Some((environment, extern_map)) = platform_os_fixture() else {
                return;
            };
            let windows = PlatformPredicate::Windows.source_name();
            let linux = PlatformPredicate::Linux.source_name();

            // 1. Missing extern returns Ok(false), never falls back to opaque default,
            //    and warming another predicate cannot authorize the missing one.
            let without_extern = rebuild_os(&environment, &extern_map, None, Some(&windows));
            assert!(
                !platform_predicate_matches(
                    &without_extern,
                    PlatformPredicate::Windows,
                    None,
                    &mut None,
                    &mut 0,
                    IngressLimits::default(),
                )
                .unwrap()
            );
            let checked = checked_source(
                without_extern,
                b"def warmLinux : Bool := System.Platform.getIsLinux ()\n\
                  def undecoratedWindows := System.Platform.getIsWindows",
            );
            let body = |label| match checked.environment().find(&name(label)).unwrap() {
                ConstantInfo::Defn(value) => value.value.clone(),
                _ => panic!("checked platform predicate control"),
            };
            let mut preparation =
                crate::runtime::Preparation::new(checked.environment(), IngressLimits::default());
            preparation.expression(&body("warmLinux")).unwrap();
            assert_eq!(
                preparation.expression(&body("undecoratedWindows")).unwrap(),
                c("System.Platform.getIsWindows"),
                "warming one platform predicate cannot authorize another without extern"
            );
            assert!(matches!(
                checked.execute_source_definition(
                    b"def missingWin : Bool := System.Platform.isWindows",
                    &KVMap::new(),
                    EngineExecutionLimits::new(Budget::for_stack_bytes(STACK)),
                ),
                Err(EngineExecutionError::Ingress(IngressError::UnknownConstant { name: missing, .. }))
                    if missing == windows
            ));

            // 2. Foreign or opaque extern attributes fail closed.
            for entry in [
                ExternEntry::Opaque,
                ExternEntry::Standard {
                    backend: name("all"),
                    symbol: "foreign_platform_is_windows".to_owned(),
                },
            ] {
                let changed = externs::register(&environment, &windows, vec![entry]).unwrap();
                assert!(matches!(
                    platform_predicate_matches(
                        &changed,
                        PlatformPredicate::Windows,
                        None,
                        &mut None,
                        &mut 0,
                        IngressLimits::default(),
                    ),
                    Err(IngressError::UnsupportedNode { .. })
                ));
            }

            // 3. Altered opaque body with genuine extern fails closed.
            let Some(ConstantInfo::Opaque(original)) = environment.find(&windows) else {
                panic!("actual opaque platform predicate");
            };
            let mut altered = original.clone();
            altered.value = Expr::lam(
                Name::anonymous(),
                c("Unit"),
                c("Bool.true"),
                BinderInfo::Default,
            );
            let admitted = Engine::from_environment(rebuild_os(
                &environment,
                &extern_map,
                Some(&windows),
                None,
            ))
            .admit_declaration(
                Declaration::Opaque(altered),
                &KVMap::new(),
                EngineAdmissionLimits::for_stack_bytes(STACK),
            )
            .expect("altered opaque inhabitant is type-valid")
            .into_complete()
            .unwrap();
            let altered_env = externs::register(
                admitted.engine.environment(),
                &windows,
                extern_map[&windows].clone(),
            )
            .unwrap();
            assert!(matches!(
                platform_predicate_matches(
                    &altered_env,
                    PlatformPredicate::Windows,
                    None,
                    &mut None,
                    &mut 0,
                    IngressLimits::default(),
                ),
                Err(IngressError::UnsupportedNode { .. })
            ));

            // 4. Missing support declarations or foreign extern on support fail closed.
            for missing in ["Unit", "Bool", "Pi.instInhabited"] {
                let pruned = rebuild_os(&environment, &extern_map, Some(&name(missing)), None);
                assert!(matches!(
                    platform_predicate_matches(
                        &pruned,
                        PlatformPredicate::Linux,
                        None,
                        &mut None,
                        &mut 0,
                        IngressLimits::default(),
                    ),
                    Err(IngressError::UnsupportedNode { .. })
                ));
            }
            let poisoned_bool =
                externs::register(&environment, &name("Bool"), vec![ExternEntry::Opaque]).unwrap();
            assert!(matches!(
                platform_predicate_matches(
                    &poisoned_bool,
                    PlatformPredicate::Linux,
                    None,
                    &mut None,
                    &mut 0,
                    IngressLimits::default(),
                ),
                Err(IngressError::UnsupportedNode { .. })
            ));

            // 5. Runtime initializer on the predicate is refused.
            let initializers = BTreeSet::from([linux.clone()]);
            assert!(matches!(
                platform_predicate_matches(
                    &environment,
                    PlatformPredicate::Linux,
                    Some(&initializers),
                    &mut None,
                    &mut 0,
                    IngressLimits::default(),
                ),
                Err(IngressError::UnsupportedNode { .. })
            ));
            let mut init_prep =
                crate::runtime::Preparation::new(&environment, IngressLimits::default())
                    .with_runtime_initializers(&initializers);
            assert!(matches!(
                init_prep.expression(&Expr::app(c("System.Platform.getIsLinux"), c("Unit.unit"))),
                Err(IngressError::UnsupportedNode { .. })
            ));

            // 6. Explicit @[implemented_by] replacement takes precedence over native extern.
            let with_override = checked_source(
                environment.clone(),
                b"def alwaysTruePlatform (_ : Unit) : Bool := Bool.true",
            );
            let override_env = fln_elab::implemented_by::register(
                with_override.environment(),
                &windows,
                &name("alwaysTruePlatform"),
            )
            .unwrap();
            let override_engine = Engine::from_environment(override_env);
            execute_and_replay(
                &override_engine,
                "#eval System.Platform.getIsWindows ()",
                &[Expected::Nat("1")],
            );

            // 7. Metering enforces node budget strictly.
            let mut work = 0;
            assert!(
                platform_predicate_matches(
                    &environment,
                    PlatformPredicate::Osx,
                    None,
                    &mut None,
                    &mut work,
                    IngressLimits::default(),
                )
                .unwrap()
            );
            assert!(matches!(
                platform_predicate_matches(
                    &environment,
                    PlatformPredicate::Osx,
                    None,
                    &mut None,
                    &mut 0,
                    IngressLimits {
                        max_nodes: work - 1,
                        ..IngressLimits::default()
                    },
                ),
                Err(IngressError::ResourceLimit {
                    resource: IngressResource::Nodes,
                    ..
                })
            ));
        })
        .unwrap()
        .join()
        .unwrap();
}
