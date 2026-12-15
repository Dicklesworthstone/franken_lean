//! Optional primitive failures are observed only by a body which requests it.
use super::*;

#[test]
fn module_mixfix_preflight_tracks_each_registration_without_exporting_code() {
    let module = Name::from_components(["Mix"]);
    let imports = [Name::from_components(["Init", "Notation"])];
    let mut grammar = SourceGrammar::for_header(Some(&module), true, true, &imports);
    for (index, command) in [
        r#"@[inherit_doc] infixr:66 (name := rightSub) " <->> " => Nat.sub"#,
        r#"infixl:66 (name := leftSub) " <<-> " => Nat.sub"#,
        r#"infix:50 (name := plainSub) " <--> " => Nat.sub"#,
        r#"prefix:75 (name := before) "+++" => Nat.succ"#,
        r#"postfix:90 (name := after) "+++" => Nat.succ"#,
        r#"@[inherit_doc] notation:64 (name := reverseSub) a:65 " <~> " b:65 => Nat.sub b a"#,
    ]
    .into_iter()
    .enumerate()
    {
        assert!(grammar.preflight_declaration(command.as_bytes()).unwrap());
        let data = grammar.export_native().unwrap();
        assert_eq!(data.declarations.len(), index + 1);
        assert!(data.rules.is_empty());
        let definition = &grammar.preflight_macros[index];
        assert_eq!(definition.key, data.declarations[index].decl);
        assert!(definition.uses_raw_coercions);
        assert_eq!(
            definition.rule.variables.len(),
            if matches!(index, 3 | 4) { 1 } else { 2 }
        );
    }
    assert!(grammar.own_macros.is_empty());
    assert!(matches!(
        grammar.validate_macros(Engine::builder().build_empty().environment(), None),
        Err(EngineExecutionError::UnexpectedPublication { .. })
    ));
}

#[test]
fn exported_compositions_require_checked_operators_and_account_for_all_operands() {
    let module = Name::from_components(["Mix"]);
    let imports = [Name::from_components(["Init", "Coe"])];
    let mut grammar = SourceGrammar::for_header(Some(&module), true, true, &imports);
    for command in [
        r#"macro "max" : prec => `(prec| 1024)"#,
        r#"notation:max "¬" p:40 => Not p"#,
        r#"notation:50 a:50 " ∈ " b:50 => Membership.mem b a"#,
        r#"notation:50 a:50 " ∉ " b:50 => ¬ (a ∈ b)"#,
    ] {
        assert!(
            grammar.preflight_declaration(command.as_bytes()).unwrap(),
            "{command}"
        );
    }
    assert_eq!(grammar.preflight_macros.len(), 4);
    assert!(grammar.preflight_macros[3].uses_raw_coercions);
    assert!(grammar.own_macros.is_empty());
    for rhs in ["¬ (a ∈ a)", "¬ (a ∈ missing)", "¬ a", "¬ (f a b)"] {
        let command = format!(r#"notation:50 a:50 " <!!> " b:50 => {rhs}"#);
        assert!(
            grammar.preflight_declaration(command.as_bytes()).is_err(),
            "{rhs}"
        );
        assert_eq!(grammar.preflight_macros.len(), 4);
        assert_eq!(grammar.export_native().unwrap().declarations.len(), 4);
    }
}

#[test]
fn module_notation_requires_a_global_application_of_each_operand_once() {
    let module = Name::from_components(["Mix"]);
    let imports = [Name::from_components(["Init", "Notation"])];
    for rhs in [
        "Nat.sub a a",
        "Nat.sub a",
        "Nat.sub b a a",
        "a b",
        "Nat.sub (Nat.succ a) b",
    ] {
        let mut grammar = SourceGrammar::for_header(Some(&module), true, true, &imports);
        let command = format!(r#"notation:64 a:65 " <~> " b:65 => {rhs}"#);
        assert!(
            grammar.preflight_declaration(command.as_bytes()).is_err(),
            "{rhs}"
        );
        assert!(grammar.preflight_macros.is_empty());
        assert!(grammar.export_native().unwrap().declarations.is_empty());
    }
    let mut grammar = SourceGrammar::for_header(Some(&module), true, true, &imports);
    let command = br#"infix:50 " <--> " => unknown"#;
    assert!(matches!(
        grammar.declare(command, |_| Resolution::Nothing, |_| false),
        Err(EngineExecutionError::ScopeTransition { message }) if message == "unknown identifier 'unknown'"
    ));
    assert!(grammar.export_native().unwrap().declarations.is_empty());
    assert!(matches!(
        grammar.declare(
            command,
            |_| Resolution::Overloaded(vec![
                Name::from_components(["Nat", "sub"]),
                Name::from_components(["Int", "sub"])
            ]),
            |_| false
        ),
        Err(EngineExecutionError::NotImplemented { .. })
    ));
    assert!(grammar.export_native().unwrap().declarations.is_empty());
    assert!(grammar.own_macros.is_empty());
}

#[test]
fn preflight_keeps_distinct_quoted_rules_without_authorizing_publication() {
    let module = Name::from_components(["Init", "Notation"]);
    let imports = [Name::from_components(["Init", "Coe"])];
    let mut grammar = SourceGrammar::for_header(Some(&module), true, true, &imports);
    for command in [
        r#"macro "max" : prec => `(prec| 1024)"#,
        r#"macro "arg" : prec => `(prec| 1023)"#,
    ] {
        assert!(grammar.preflight_declaration(command.as_bytes()).unwrap());
        assert!(grammar.export_native().unwrap().rules.is_empty());
    }
    assert_eq!(grammar.preflight_macros.len(), 2);
    assert_ne!(
        grammar.preflight_macros[0].key,
        grammar.preflight_macros[1].key
    );
    assert!(grammar.own_macros.is_empty());
    let engine = Engine::builder().build_empty();
    assert!(matches!(
        grammar.validate_macros(engine.environment(), None),
        Err(EngineExecutionError::UnexpectedPublication { .. })
    ));
}

#[test]
fn unused_primitive_errors_are_deferred_and_requested_errors_restore_registrations() {
    let mut grammar = SourceGrammar::implicit_init();
    grammar.has_macro_throw_unsupported = Err(EngineExecutionError::SourceScopeLimit {
        resource: "test macro primitive conversion",
        limit: 0,
    });
    for command in [
        "syntax \"checkedFallback! \" term : term",
        "macro_rules | `(checkedFallback! $x) => `($x)",
    ] {
        assert!(
            grammar
                .declare(command.as_bytes(), |_| Resolution::Unchecked, |_| false)
                .unwrap()
        );
    }
    let before = grammar.file.export_native().unwrap();
    let error = grammar
        .declare(
            b"macro_rules | `(checkedFallback! $x) => Lean.Macro.throwUnsupported",
            |name| Resolution::Global(name.clone()),
            |_| false,
        )
        .unwrap_err();
    assert!(matches!(
        error,
        EngineExecutionError::SourceScopeLimit {
            resource: "test macro primitive conversion",
            limit: 0,
        }
    ));
    assert_eq!(grammar.file.export_native().unwrap(), before);
    assert!(
        grammar
            .declare(
                b"macro \"stillAvailable! \" x:term : term => return x",
                |_| Resolution::Unchecked,
                |_| false,
            )
            .unwrap()
    );
}

#[test]
fn checked_macro_registration_revalidates_a_cached_primitive_capability() {
    let engine = Engine::builder().build_empty();
    let mut grammar = SourceGrammar::implicit_init();
    for command in [
        "local syntax \"checkedRefresh! \" term : term",
        "local macro_rules | `(checkedRefresh! $x) => `($x)",
    ] {
        grammar
            .declare(command.as_bytes(), |_| Resolution::Unchecked, |_| false)
            .unwrap();
    }
    let before = grammar.file.active_template_snapshot().unwrap();
    // Model an earlier successful check. The admitted entry must consult the
    // current engine instead of carrying this cached success across commands.
    grammar.has_macro_throw_unsupported = Ok(true);
    assert!(
        grammar
            .declare_checked(
                &engine,
                b"local macro_rules | `(checkedRefresh! $x) => Lean.Macro.throwUnsupported",
                |name| Resolution::Global(name.clone()),
                |_| false,
            )
            .is_err()
    );
    assert!(matches!(grammar.has_macro_throw_unsupported, Ok(false)));
    let after = grammar.file.active_template_snapshot().unwrap();
    assert_eq!(after.rules, before.rules);
    assert_eq!(after.orders, before.orders);
    assert_eq!(after.activations, before.activations);
    assert_eq!(after.initially_active, before.initially_active);
    // Absence of the optional primitive does not prohibit ordinary data or
    // quoted rules through the same admitted entry point.
    assert!(
        grammar
            .declare_checked(
                &engine,
                b"local macro_rules | `(checkedRefresh! $x) => return x",
                |name| Resolution::Global(name.clone()),
                |_| false,
            )
            .unwrap()
    );
}

#[test]
fn non_module_public_macros_collect_pending_definitions_and_fallback_cleanly() {
    let module = Name::from_components(["UserMacro"]);
    let mut grammar = SourceGrammar::for_header(Some(&module), false, false, &[]);
    let engine = Engine::builder().build_empty();
    let scope = SourceScope::default();
    let admission = EngineAdmissionLimits::new(crate::Budget::for_stack_bytes(2 * 1024 * 1024));

    // Public `macro`, `notation`, and `macro_rules` on a named non-module file
    // populate `pending_macros` with the module identity; seed environments without
    // `Lean.Macro` skip cleanly without mutating `own_macros`.
    for (command, expect_pending) in [
        (r#"notation "⟪" n "⟫" => double n"#, true),
        (r#"macro "dbl " x:term:max : term => `(double $x)"#, true),
        (r#"syntax "trip " term:max : term"#, false),
        (r#"macro_rules | `(trip $x) => `(double $x + $x)"#, true),
        (r#"local notation "loc" x => double x"#, false),
    ] {
        assert!(
            grammar
                .declare(command.as_bytes(), |_| Resolution::Unchecked, |_| false)
                .unwrap(),
            "{command}"
        );
        assert_eq!(
            !grammar.pending_macros.is_empty(),
            expect_pending,
            "{command}"
        );
        if expect_pending {
            assert_eq!(grammar.pending_macros[0].module, module);
        }
        assert!(grammar.parser_scope(&scope).is_ok(), "{command}");
        assert!(
            matches!(
                grammar
                    .admit_parser(&engine, &KVMap::new(), admission, &scope)
                    .unwrap(),
                Outcome::Complete(None)
            ),
            "empty seed env without Lean.Macro must skip cleanly: {command}"
        );
        assert!(grammar.own_macros.is_empty());
    }

    // Anonymous non-module files skip macro auxiliary collection cleanly.
    let mut anon = SourceGrammar::implicit_init();
    assert!(
        anon.declare(
            r#"notation "⟪" n "⟫" => double n"#.as_bytes(),
            |_| Resolution::Unchecked,
            |_| false,
        )
        .unwrap()
    );
    assert!(anon.pending_macros.is_empty());
    assert!(anon.pending_unexpanders.is_empty());

    // Public notations whose head resolves to a unique global collect a pending
    // app unexpander; macros, macro_rules, local notations, and duplicate-variable
    // notations do not.
    let mut unexp = SourceGrammar::for_header(Some(&module), false, false, &[]);
    let resolve_foo = |ident: &Name| {
        if *ident == Name::from_components(["double"]) {
            Resolution::Global(Name::from_components(["Foo", "double"]))
        } else if *ident == Name::from_components(["zero"]) {
            Resolution::Global(Name::from_components(["Foo", "zero"]))
        } else if *ident == Name::from_components(["addPair"]) {
            Resolution::Global(Name::from_components(["Foo", "addPair"]))
        } else {
            Resolution::Nothing
        }
    };
    assert!(
        unexp
            .declare(
                r#"notation "⟪" n "⟫" => double n"#.as_bytes(),
                resolve_foo,
                |_| false,
            )
            .unwrap()
    );
    assert_eq!(unexp.pending_macros.len(), 1);
    assert_eq!(unexp.pending_unexpanders.len(), 1);
    assert_eq!(
        unexp.pending_unexpanders[0].2.head,
        Name::from_components(["Foo", "double"])
    );
    assert_eq!(unexp.pending_unexpanders[0].2.arity, 1);
    let generated_name = macros::unexpander_declaration_name(
        &module,
        &unexp.pending_unexpanders[0].2.head,
        &Name::anonymous(),
        |_| false,
    )
    .unwrap();
    assert_eq!(
        generated_name,
        Name::from_components(["_aux_UserMacro___unexpand_Foo_double_1"])
    );
    // 0-ary notation collects both a macro rule and a 0-ary unexpander.
    assert!(
        unexp
            .declare(
                r#"notation "∅₀" => zero"#.as_bytes(),
                resolve_foo,
                |_| false
            )
            .unwrap()
    );
    assert_eq!(unexp.pending_macros.len(), 1);
    assert_eq!(unexp.pending_unexpanders.len(), 1);
    assert_eq!(
        unexp.pending_unexpanders[0].2.head,
        Name::from_components(["Foo", "zero"])
    );
    assert_eq!(unexp.pending_unexpanders[0].2.arity, 0);
    // 2-ary infixl mixfix collects both a macro rule and an arity-2 unexpander.
    assert!(
        unexp
            .declare(
                r#"infixl:65 " +++ " => addPair"#.as_bytes(),
                resolve_foo,
                |_| false,
            )
            .unwrap()
    );
    assert_eq!(unexp.pending_macros.len(), 1);
    assert_eq!(unexp.pending_unexpanders.len(), 1);
    assert_eq!(
        unexp.pending_unexpanders[0].2.head,
        Name::from_components(["Foo", "addPair"])
    );
    assert_eq!(unexp.pending_unexpanders[0].2.arity, 2);
    // Fixed-ident notation collects both a macro rule and an unexpander with fixed_idents.
    assert!(
        unexp
            .declare(
                r#"notation "zplus " x => addPair zero x"#.as_bytes(),
                resolve_foo,
                |_| false,
            )
            .unwrap()
    );
    assert_eq!(unexp.pending_macros.len(), 1);
    assert_eq!(unexp.pending_unexpanders.len(), 1);
    assert_eq!(unexp.pending_unexpanders[0].2.arity, 2);
    assert_eq!(
        unexp.pending_unexpanders[0].2.fixed_idents,
        vec![(0, Name::from_components(["zero"]))]
    );
    // Duplicate-variable notation collects a macro rule but derives no unexpander.
    assert!(
        unexp
            .declare(
                r#"notation "dup" n => addPair n n"#.as_bytes(),
                resolve_foo,
                |_| false,
            )
            .unwrap()
    );
    assert_eq!(unexp.pending_macros.len(), 1);
    assert!(unexp.pending_unexpanders.is_empty());
    // Local notation collects neither.
    assert!(
        unexp
            .declare(
                r#"local notation "loc⟪" n "⟫" => double n"#.as_bytes(),
                resolve_foo,
                |_| false,
            )
            .unwrap()
    );
    assert!(unexp.pending_macros.is_empty());
    assert!(unexp.pending_unexpanders.is_empty());

    // Negative control: an opaque axiom stub for Lean.PrettyPrinter.Unexpander
    // must be rejected as NotImplemented rather than emitting an ill-typed Defn.
    let opaque_env = engine
        .environment()
        .add_decl(fln_env::constants::ConstantInfo::Axiom(
            fln_env::constants::AxiomVal {
                base: fln_env::constants::ConstantVal {
                    name: Name::from_components(["Lean", "PrettyPrinter", "Unexpander"]),
                    level_params: Vec::new(),
                    type_: fln_core::expr::Expr::sort(fln_core::level::Level::one()),
                },
                is_unsafe: false,
            },
        ))
        .unwrap();
    let sample_unexp = fln_parse::extensions::Unexpander {
        head: Name::from_components(["Foo", "zero"]),
        arity: 0,
        fixed_idents: Vec::new(),
        precedence: 1024,
        items: Some(vec![fln_parse::extensions::UnexpanderItem::Atom(
            "∅₀".to_owned(),
        )]),
    };
    assert!(matches!(
        macros::generate_unexpander(
            &Name::from_components(["_aux_UserMacro___unexpand_Foo_zero_1"]),
            &Name::from_components(["term∅₀"]),
            &sample_unexp,
            &opaque_env,
            MacroDeclarationLimits::default(),
        ),
        Err(EngineExecutionError::NotImplemented { .. })
    ));
}
