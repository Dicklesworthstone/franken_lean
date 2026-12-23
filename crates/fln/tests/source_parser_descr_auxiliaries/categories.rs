//! Category commands export both checked companions and their parser behavior.

#![forbid(unsafe_code)]

use super::*;

const CATEGORY_BASE: &str =
    "module\nprelude\npublic import Init.Prelude\npublic structure Lean.Parser.Category where\n";

const CATEGORY_LIBRARY: &str = r#"module
prelude
public import CategoryBase
namespace Library
syntax (name := precedingParser) "precedingCategory%" : term
declare_syntax_cat moduleExpr
syntax (name := categoryAtom) "categoryAtom%" : moduleExpr
syntax (name := categoryWrapper) "categoryTerm% " moduleExpr : term
declare_syntax_cat moduleKnob (behavior := both)
syntax (name := knobSyntax) "knob" ident : moduleKnob
syntax (name := knobWrapper) "categoryKnob% " moduleKnob : term
declare_syntax_cat _root_.rootExpr
syntax (name := rootCategoryAtom) "rootCategoryAtom%" : _root_.rootExpr
syntax (name := rootCategoryWrapper) "rootCategoryTerm% " _root_.rootExpr : term
end Library
"#;

const CATEGORY_FORWARDER: &str = "module\nprelude\npublic import Library\n";

#[test]
fn notation_source_grammar_reaches_its_client_before_any_object_is_loaded() {
    on_stack(|| {
        let files = [
            (
                "Pipes",
                "module\nprelude\npublic import Init.Notation\npublic theorem pipes : Eq (Nat.add 9 <| (33 : Nat)) 42 := rfl\n",
            ),
            (
                "Init.Notation",
                include_str!("../../../../vendor/lean4-src/src/Init/Notation.lean"),
            ),
            (
                "Init.Coe",
                include_str!("../../../../vendor/lean4-src/src/Init/Coe.lean"),
            ),
        ];
        with_parser_modules(&files, |inputs, _| {
            fln::source_check::modules::execution::preflight_source_library(
                inputs,
                SourceModuleCheckLimits::new(SourceCheckLimits::new(limits())),
            )
            .unwrap();
        });
    });
}

#[test]
fn module_category_and_scoped_parser_replay_from_their_census_owner() {
    on_stack(|| {
        let provider = r#"module
prelude
public import Init.Prelude
public section
namespace Lean
meta structure Parser.Category
syntax binderIdent := orelse(ident, hole)
namespace Parser.Tactic
syntax caseArg := binderIdent many(ppSpace binderIdent)
end Parser.Tactic
declare_syntax_cat rawStx
scoped syntax (name := withAnnotateTerm) "with_annotate_term " rawStx ppSpace term : term
end Lean
"#;
        let consumer = r#"module
prelude
public import Init.Notation
syntax (name := importCase) "importCase% " Lean.Parser.Tactic.caseArg : term
syntax (name := importRaw) "importRaw% " rawStx : term
"#;
        let mut session = parser_module_session(prelude_import());
        let files = [("Main", consumer), ("Init.Notation", provider)];
        for _ in 0..2 {
            let checked = checked_modules(&mut session, &files)
                .unwrap()
                .into_complete()
                .expect("the checked category and both nested aliases replay");
            for parser in ["importCase", "importRaw"] {
                assert!(matches!(
                    checked.checked.engine.environment().find(&name(parser)),
                    Some(ConstantInfo::Defn(_))
                ));
            }
        }
    });
}

#[test]
fn module_category_companions_are_checked_and_publicly_forwarded() {
    on_stack(|| {
        let imported = prelude_import();
        let base = imported.engine.clone();
        let before = base.logical_root(&KVMap::new());
        let mut session = parser_module_session(imported);
        let provider = checked_modules(
            &mut session,
            &[
                ("Library", CATEGORY_LIBRARY),
                ("CategoryBase", CATEGORY_BASE),
            ],
        )
        .unwrap()
        .into_complete()
        .expect("checked category algebra admits both generated companions");
        let consumer = checked_modules(
            &mut session,
            &[
                (
                    "Main",
                    "module\nprelude\npublic import Forward\nsyntax (name := consumerWrapper) \"consumerCategory% \" moduleExpr : term\n",
                ),
                ("Forward", CATEGORY_FORWARDER),
                ("Library", CATEGORY_LIBRARY),
                ("CategoryBase", CATEGORY_BASE),
            ],
        )
        .unwrap()
        .into_complete()
        .expect("public forwarding replays category and parser provenance");

        for (declaration, type_name) in [
            ("Lean.Parser.Category.moduleExpr", "Lean.Parser.Category"),
            ("Lean.Parser.Category.moduleKnob", "Lean.Parser.Category"),
            (
                "Lean.Parser.Category._root_.rootExpr",
                "Lean.Parser.Category",
            ),
            ("Library.moduleExpr.quot", "Lean.ParserDescr"),
            ("Library.moduleKnob.quot", "Lean.ParserDescr"),
            ("rootExpr.quot", "Lean.ParserDescr"),
            ("Library.categoryAtom", "Lean.ParserDescr"),
            ("Library.categoryWrapper", "Lean.ParserDescr"),
            ("Library.knobSyntax", "Lean.ParserDescr"),
        ] {
            let declaration = name(declaration);
            let Some(ConstantInfo::Defn(implementation)) =
                provider.checked.engine.environment().find(&declaration)
            else {
                panic!("missing checked category implementation {declaration:?}");
            };
            let Some(ConstantInfo::Axiom(signature)) =
                consumer.checked.engine.environment().find(&declaration)
            else {
                panic!("category companion body escaped its module: {declaration:?}");
            };
            assert_eq!(implementation.base, signature.base);
            assert_eq!(
                signature.base.type_,
                Expr::const_(name(type_name), Vec::new())
            );
            assert_eq!(implementation.safety, DefinitionSafety::Safe);
            assert!(!signature.is_unsafe);
        }
        let Some(ConstantInfo::Defn(marker)) = provider
            .checked
            .engine
            .environment()
            .find(&name("Lean.Parser.Category.moduleExpr"))
        else {
            panic!("the category marker is an admitted definition");
        };
        assert_eq!(
            marker.value,
            Expr::const_(name("Lean.Parser.Category.mk"), Vec::new())
        );
        assert!(
            !provider
                .checked
                .engine
                .environment()
                .contains(&name("Library.Lean.Parser.Category.moduleExpr"))
        );
        assert!(
            !provider
                .checked
                .engine
                .environment()
                .contains(&name("Library._root_.rootExpr.quot"))
        );
        assert_eq!(base.logical_root(&KVMap::new()), before);
    });
}

#[test]
fn imported_categories_parse_and_expand_after_forwarding_and_cache_replay() {
    on_stack(|| {
        let imported = prelude_import();
        let source = r#"module
public import Forward
local macro_rules | `(categoryTerm% categoryAtom%) => `(41)
local macro_rules | `(categoryKnob% knob $value:ident) => `($value)
local macro_rules | `(rootCategoryTerm% rootCategoryAtom%) => `(43)
public theorem category_works : (categoryTerm% categoryAtom%) = 41 := by rfl
public theorem non_reserved_category_token (knob : Nat) : (categoryKnob% knob knob) = knob := by rfl
public theorem root_category_works : (rootCategoryTerm% rootCategoryAtom%) = 43 := by rfl
"#;
        let files = [
            ("Main", source),
            ("Forward", CATEGORY_FORWARDER),
            ("Library", CATEGORY_LIBRARY),
            ("CategoryBase", CATEGORY_BASE),
            ("Init", "module\nprelude\npublic import Init.Prelude"),
        ];
        let executable = format!("{source}\n#eval (categoryTerm% categoryAtom%)\n");
        let execution = with_parser_modules(
            &[
                ("Main", &executable),
                ("Forward", CATEGORY_FORWARDER),
                ("Library", CATEGORY_LIBRARY),
                ("CategoryBase", CATEGORY_BASE),
                ("Init", "module\nprelude\npublic import Init.Prelude"),
            ],
            |inputs, entry| {
                imported.execute_lean_source_modules(
                    inputs,
                    entry,
                    &KVMap::new(),
                    SourceProgramLimits::new(EngineExecutionLimits::new(limits().kernel)),
                    None,
                )
            },
        )
        .unwrap()
        .into_complete()
        .expect("mixed execution retains both category interfaces before parsing users");
        let batch = &execution.modules.last().unwrap().commands.batch;
        let [index] = batch.source_evaluation_indices.as_slice() else {
            panic!("exactly one category expression is evaluated");
        };
        assert_eq!(
            fln::closed_vm_value(&batch.executions[*index].exit).unwrap(),
            Some(fln::ClosedVmValue::Scalar(41))
        );

        let mut session = parser_module_session(imported);
        for _ in 0..2 {
            let checked = checked_modules(&mut session, &files)
                .unwrap()
                .into_complete()
                .expect("the public category journal preserves its grammar and behavior");
            for theorem in [
                "category_works",
                "non_reserved_category_token",
                "root_category_works",
            ] {
                assert!(matches!(
                    checked.checked.engine.environment().find(&name(theorem)),
                    Some(ConstantInfo::Thm(_))
                ));
            }
        }
    });
}

#[test]
fn categories_require_checked_algebra_public_dependencies_and_fresh_companions() {
    on_stack(|| {
        let imported = prelude_import();
        let base = imported.engine.clone();
        let before = base.logical_root(&KVMap::new());
        let mut session = parser_module_session(imported);
        for source in [
            "module\nprelude\npublic import Init.Prelude\ndeclare_syntax_cat missingAlgebra",
            "module\nprelude\npublic import Init.Prelude\npublic axiom Lean.Parser.Category : Type\npublic axiom Lean.Parser.Category.mk : Lean.Parser.Category\ndeclare_syntax_cat fakeAlgebra",
            "module\nprelude\npublic import Init.Prelude\npublic structure Lean.Parser.Category where\n  field : Nat\ndeclare_syntax_cat wrongAlgebra",
        ] {
            let Err(error) = checked_modules(&mut session, &[("Main", source)]) else {
                panic!("category companions require the exact checked empty marker structure");
            };
            assert_eq!(
                error.disposition(),
                ("capability", false, 5),
                "{source}\n{error:?}"
            );
        }
        let Err(error) = checked_modules(
            &mut session,
            &[
                (
                    "Main",
                    "module\nprelude\npublic import CategoryBase\nimport Library\nsyntax (name := leakedCategory) \"leakedCategory% \" moduleExpr : term",
                ),
                ("Library", CATEGORY_LIBRARY),
                ("CategoryBase", CATEGORY_BASE),
            ],
        ) else {
            panic!("a public parser must not export a privately imported category dependency");
        };
        assert_eq!(error.disposition(), ("capability", false, 5), "{error:?}");

        for declaration in [
            "public def already.quot : Nat := 0\ndeclare_syntax_cat already",
            "public def Lean.Parser.Category.already : Nat := 0\ndeclare_syntax_cat already",
            "declare_syntax_cat already\ndeclare_syntax_cat already",
        ] {
            let source = format!("module\nprelude\npublic import CategoryBase\n{declaration}");
            let Err(error) = checked_modules(
                &mut session,
                &[("Main", &source), ("CategoryBase", CATEGORY_BASE)],
            ) else {
                panic!("category companions must obey ordinary checked name freshness");
            };
            assert_eq!(error.disposition().2, 1, "{source}\n{error:?}");
        }
        let recovered = checked_modules(
            &mut session,
            &[
                ("Library", CATEGORY_LIBRARY),
                ("CategoryBase", CATEGORY_BASE),
            ],
        )
        .unwrap()
        .into_complete()
        .expect("failed category candidates leave no partial session successor");
        assert!(
            recovered
                .checked
                .engine
                .environment()
                .contains(&name("Library.moduleExpr.quot"))
        );
        assert_eq!(base.logical_root(&KVMap::new()), before);
    });
}
