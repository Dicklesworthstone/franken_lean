use super::*;
use crate::{Engine, EngineAdmissionLimits, KVMap, SourceCheckLimits};

const STACK: usize = 128 << 20;

fn budget() -> Budget {
    Budget::for_stack_bytes(STACK)
}

fn run(test: impl FnOnce(&Engine) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            if let Some(engine) = super::super::coercions::kinds_tests::notation_fixture() {
                test(engine);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

fn checked(engine: &Engine, source: &str) -> Engine {
    engine
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(EngineAdmissionLimits::new(budget())),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap()
        .engine
}

fn raw(engine: &Engine, scope: &SourceScope) -> Result<Outcome<()>, EngineExecutionError> {
    validate(
        engine.environment(),
        scope,
        budget(),
        &[name("term")],
        false,
    )
}

#[test]
fn captured_keywords_require_the_selected_raw_stx_constructor() {
    run(|engine| {
        let inject = |engine: &Engine| {
            validate(
                engine.environment(),
                &SourceScope::default(),
                budget(),
                &[],
                true,
            )
        };
        assert!(matches!(inject(engine).unwrap(), Outcome::Complete(())));
        for source in [
            "instance (priority := 2000) changedInput : Coe Lean.Syntax (Lean.TSyntax `rawStx) where\n  coe _ := Lean.TSyntax.mk Lean.Syntax.missing",
            "instance (priority := 2000) changedInput : CoeDep Lean.Syntax Lean.Syntax.missing (Lean.TSyntax `rawStx) where\n  coe := Lean.TSyntax.mk Lean.Syntax.missing",
        ] {
            let changed = checked(engine, source);
            assert!(matches!(
                inject(&changed),
                Err(EngineExecutionError::NotImplemented { .. })
            ));
            assert!(matches!(
                raw(&changed, &SourceScope::default()).unwrap(),
                Outcome::Complete(())
            ));
        }
    });
}

#[test]
fn raw_macro_results_bind_selected_conversions_and_all_dependent_value_shapes() {
    run(|engine| {
        assert!(matches!(
            raw(engine, &SourceScope::default()).unwrap(),
            Outcome::Complete(())
        ));
        for source in [
            "instance (priority := 2000) changedRaw : CoeOut (Lean.TSyntax `term) Lean.Syntax where\n  coe _ := Lean.Syntax.missing",
            "instance (priority := 2000) changedRaw : CoeTC (Lean.TSyntax `term) Lean.Syntax where\n  coe _ := Lean.Syntax.missing",
            "instance (priority := 2000) changedRaw (x : Lean.TSyntax `term) : CoeT (Lean.TSyntax `term) x Lean.Syntax where\n  coe := Lean.Syntax.missing",
            "instance (priority := 2000) changedRaw (x : Lean.Syntax) : CoeDep (Lean.TSyntax `term) (Lean.TSyntax.mk x) Lean.Syntax where\n  coe := Lean.Syntax.missing",
            "instance (priority := 2000) changedRaw (info : Lean.SourceInfo) (a b : Lean.Syntax) : CoeDep (Lean.TSyntax `term) (Lean.TSyntax.mk (Lean.Syntax.node2 info `Lean.Parser.Term.app a b)) Lean.Syntax where\n  coe := Lean.Syntax.missing",
            "instance (priority := 2000) changedRaw (info : Lean.SourceInfo) (a b : Lean.Syntax) : CoeT (Lean.TSyntax `term) (Lean.TSyntax.mk (Lean.Syntax.node2 info `Lean.Parser.Term.app a b)) Lean.Syntax where\n  coe := Lean.Syntax.missing",
        ] {
            let changed = checked(engine, source);
            let before = changed.logical_root(&KVMap::new());
            assert!(
                matches!(
                    raw(&changed, &SourceScope::default()),
                    Err(EngineExecutionError::NotImplemented { .. })
                ),
                "{source}",
            );
            assert_eq!(changed.logical_root(&KVMap::new()), before);
        }
        let unrelated = checked(
            engine,
            "instance (priority := 2000) unrelatedNameKind : CoeDep Lean.Name `term Lean.SyntaxNodeKinds where\n  coe := List.nil",
        );
        assert!(matches!(
            raw(&unrelated, &SourceScope::default()).unwrap(),
            Outcome::Complete(())
        ));
        assert!(matches!(
            validate(
                &Environment::new(),
                &SourceScope::default(),
                budget(),
                &[],
                false
            )
            .unwrap(),
            Outcome::Complete(())
        ));
    });
}

#[test]
fn raw_macro_result_selection_honors_scoped_and_section_instances() {
    run(|engine| {
        let scoped = checked(
            engine,
            "namespace RawScope\nscoped instance (priority := 2000) change (x : Lean.Syntax) : CoeDep (Lean.TSyntax `term) (Lean.TSyntax.mk x) Lean.Syntax where\n  coe := Lean.Syntax.missing\nend RawScope",
        );
        assert!(matches!(
            raw(&scoped, &SourceScope::default()).unwrap(),
            Outcome::Complete(())
        ));
        let mut active = SourceScope::default();
        active
            .instance_scopes
            .activate(scoped.environment(), &name("RawScope"))
            .unwrap();
        assert!(matches!(
            raw(&scoped, &active),
            Err(EngineExecutionError::NotImplemented { .. })
        ));

        for (source, accepted) in [
            ("variable [h : Inhabited Nat]", true),
            (
                "variable [h : CoeDep Lean.Name `term Lean.SyntaxNodeKinds]",
                true,
            ),
            (
                "variable [h : (info : Lean.SourceInfo) → (a b : Lean.Syntax) → CoeDep (Lean.TSyntax `term) (Lean.TSyntax.mk (Lean.Syntax.node2 info `Lean.Parser.Term.app a b)) Lean.Syntax]",
                false,
            ),
        ] {
            let Some(fln_parse::command_scope::ScopeCommand::Variable(binders)) =
                fln_parse::command_scope::parse(source.as_bytes()).unwrap()
            else {
                panic!("the source command must retain its section variable telescope");
            };
            let mut scope = SourceScope::default();
            scope.variables = fln_elab::source::scope::variables::declare(
                &binders,
                engine.environment(),
                budget(),
                &scope,
            )
            .unwrap_or_else(|error| panic!("{source}: {error:?}"));
            let result = raw(engine, &scope);
            assert_eq!(
                matches!(result, Ok(Outcome::Complete(()))),
                accepted,
                "{source}: {result:?}"
            );
        }
    });
}
