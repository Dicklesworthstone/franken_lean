//! The pin's relaxed auto-implicit policy applies to inferred term indices as
//! well as carriers. All inferred binders still enter ordinary checked headers.
#![forbid(unsafe_code)]

use fln::source_check::modules::SourceModuleCheckLimits;
use fln::{
    BinderInfo, Budget, ConstantInfo, Engine, EngineAdmissionLimits, Expr, ExprNode, KVMap, Name,
    SourceCheckLimits, SourceModuleInput,
};
use std::path::PathBuf;
use std::process::Command;

// This retains the declaration and anonymous-instance shape of Prelude's
// TSyntax, with a small source-built syntax type and Nat syntax kinds.
// Init/Prelude.lean marks SyntaxNodeKinds implicit_reducible. Without
// that attribute the pin still infers ks but cannot assign [] to it
// during instance search, since [] has type List Nat.
fn indexed_instance(attribute: &str, option: &str) -> String {
    format!(
        r#"namespace RelaxedHeader
inductive Syntax where
  | missing
  | atom (kind : Nat)
{attribute}def SyntaxNodeKinds := List Nat
structure TSyntax (ks : SyntaxNodeKinds) where
  raw : Syntax
instance : Inhabited Syntax where
  default := Syntax.missing
instance : Inhabited (TSyntax ks) where
  default := ⟨default⟩
{option}def emptySyntax : TSyntax (List.nil : SyntaxNodeKinds) := default
theorem default_raw : emptySyntax.raw = Syntax.missing := rfl
def recoverKinds (_value : TSyntax syntaxKinds) : SyntaxNodeKinds := syntaxKinds
theorem recovered_kinds : recoverKinds emptySyntax = (List.nil : SyntaxNodeKinds) := rfl
end RelaxedHeader
"#
    )
}

const TYPE_HEADERS: &str = r#"def keepCarrier (value : inferredCarrier) : inferredCarrier := value
def Applied (family : Type → Type) : Type := family Nat
def keepFamily (value : Applied inferredFamily) : Applied inferredFamily := value
def InstalledCarrier : Type := Nat
def useInstalled (value : InstalledCarrier) : InstalledCarrier := value
theorem carrier_result : keepCarrier (7 : Nat) = 7 := rfl
theorem family_result : @keepFamily (fun _ : Type => Nat) (9 : Nat) = (9 : Nat) := rfl
theorem installed_result (value : InstalledCarrier) : useInstalled value = value := rfl
"#;

const SCOPED_OPTIONS: &str = r#"set_option relaxedAutoImplicit false in
def strictSuffix (value : α₁') : α₁' := value
section
set_option relaxedAutoImplicit false
set_option relaxedAutoImplicit true in
def explicitlyRelaxed (value : longCarrier) : longCarrier := value
end
def defaultRestored (value : anotherCarrier) : anotherCarrier := value
set_option autoImplicit false in
def explicitlyBound (carrier : Type) (value : carrier) : carrier := value
theorem strict_works : strictSuffix (5 : Nat) = 5 := rfl
theorem restored_works : defaultRestored (7 : Nat) = 7 := rfl
"#;

const UNIVERSE_HEADERS: &str = r#"def relaxedUniverse (A : Sort wideUniverse) (value : A) : A := value
set_option relaxedAutoImplicit false in
def strictUniverse (A : Sort u₁') (value : A) : A := value
set_option autoImplicit false in
def anonymousUniverse (A : Sort _) (value : A) : A := value
universe DeclaredLevel
set_option autoImplicit false in
def explicitUniverse (A : Sort DeclaredLevel) (value : A) : A := value
set_option relaxedAutoImplicit false in
def explicitStrictUniverse (A : Sort DeclaredLevel) (value : A) : A := value
"#;

// In a prelude-free environment these names are unknown, so the pin treats
// them as implicit parameters. They are never guessed to be Init constants.
// Noncomputable declarations need no compiler marker constants from Prelude.
const EMPTY_PRELUDE: &str = "prelude\nnoncomputable def keepUnit (value : Unit) : Unit := value\nnoncomputable def keepIO (value : IO) : IO := value\n";

// Exported headers distinguish unknown names from uniquely resolved private
// declarations before trying automatic binders. `None` is a scope refusal;
// `Some` names the implicit carrier the pin and native engine must infer.
const MODULE_HEADERS: &[(&str, Option<&str>)] = &[
    (
        "public partial def keep (value : Missing) : Missing := keep value\n",
        Some("Missing"),
    ),
    (
        "namespace A\ninductive Hidden where | token\nend A\n\
         public partial def keep (value : Hidden) : Hidden := keep value\n",
        Some("Hidden"),
    ),
    (
        "namespace A\ninductive Hidden where | token\nend A\n\
         namespace B\ninductive Hidden where | token\nend B\nopen A B\n\
         public partial def keep (value : Hidden) : Hidden := keep value\n",
        Some("Hidden"),
    ),
    (
        "inductive Hidden where | token\n\
         public def keep (value : Hidden) : Hidden := value\n",
        None,
    ),
    (
        "inductive Hidden where | token\n\
         instance : Inhabited Hidden where default := Hidden.token\n\
         public partial def keep (value : Hidden) : Hidden := keep value\n",
        None,
    ),
    (
        "namespace A\ninductive Hidden where | token\nend A\nopen A\n\
         public partial def keep (value : Hidden) : Hidden := keep value\n",
        None,
    ),
    (
        "namespace A\ninductive Hidden where | token\n\
         public def keep (value : Hidden) : Hidden := value\nend A\n",
        None,
    ),
];

const REFUSED: &[&str] = &[
    "set_option autoImplicit false in\ndef disabled (value : longCarrier) : longCarrier := value\n",
    "set_option relaxedAutoImplicit false in\ndef strict (value : longCarrier) : longCarrier := value\n",
    "def selfName (value : selfName) : Nat := 0\n",
    "def qualified (value : MissingNamespace.Carrier) : Nat := 0\n",
    "def rooted (value : _root_.missingCarrier) : Nat := 0\n",
    "def bodyOnly : Nat := missingBodyValue\n",
    "def cannotGuessFamily (value : unavailableFamily Nat) : unavailableFamily Nat := value\n",
    "def later (carrier : Type) (value : carrier) (proof : value = laterValue) : Nat := 0\n",
    "structure Indexed (index : Nat) where\n  value : Nat\ndef wrongResult (_value : Indexed indexValue) : Bool := indexValue\n",
    "structure Indexed (index : Nat) where\n  value : Nat\nset_option relaxedAutoImplicit false in\ninstance : Inhabited (Indexed indexValue) where\n  default := ⟨0⟩\n",
    "structure Indexed (index : Nat) where\n  value : Nat\nset_option autoImplicit false in\ninstance : Inhabited (Indexed k) where\n  default := ⟨0⟩\n",
    "set_option relaxedAutoImplicit false\nset_option relaxedAutoImplicit true in\ndef temporarilyAllowed (value : longCarrier) : longCarrier := value\ndef stillStrict (value : secondCarrier) : secondCarrier := value\n",
    "macro \"unknownHeader\" : term => `(macroOnlyCarrier)\ndef hygienic (value : unknownHeader) : Nat := 0\n",
    "set_option autoImplicit false in\ndef noUniverse (A : Sort u) (value : A) : A := value\n",
    "set_option relaxedAutoImplicit false in\ndef longUniverse (A : Sort wideUniverse) (value : A) : A := value\n",
    "set_option relaxedAutoImplicit false in\ndef upperUniverse (A : Sort U) (value : A) : A := value\n",
    "set_option relaxedAutoImplicit false in\ndef greekUniverse (A : Sort α) (value : A) : A := value\n",
];

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 << 20))
}

fn on_stack(body: impl FnOnce() + Send) {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(scope, body)
            .unwrap()
            .join()
            .unwrap();
    });
}

fn seed() -> Engine {
    Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
}

fn checked(base: &Engine, source: &str) -> Engine {
    base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    )
    .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
    .into_complete()
    .unwrap()
    .engine
}

fn first_binder(engine: &Engine, declaration: &str) -> (Name, BinderInfo, Expr) {
    let constant = engine
        .environment()
        .find(&name(declaration))
        .unwrap_or_else(|| panic!("missing {declaration}"));
    let ExprNode::ForallE {
        binder_name,
        binder_type,
        binder_info,
        ..
    } = constant.constant_val().type_.node()
    else {
        panic!("{declaration} has no parameter")
    };
    (binder_name.clone(), *binder_info, binder_type.clone())
}

#[test]
fn anonymous_instances_infer_multi_letter_term_indices_before_their_bodies() {
    on_stack(|| {
        let base = seed();
        let checked = checked(&base, &indexed_instance("@[implicit_reducible] ", ""));
        let instance = "RelaxedHeader.instInhabitedTSyntax";
        let (binder, style, type_) = first_binder(&checked, instance);
        assert_eq!(binder, name("ks"));
        assert_eq!(style, BinderInfo::Implicit);
        assert_eq!(
            type_,
            Expr::const_(name("RelaxedHeader.SyntaxNodeKinds"), vec![])
        );
        assert!(matches!(
            checked.environment().find(&name(instance)),
            Some(ConstantInfo::Defn(_))
        ));
        assert!(!checked.environment().is_assumed(&name(instance)));
        assert!(matches!(
            checked
                .environment()
                .find(&name("RelaxedHeader.default_raw")),
            Some(ConstantInfo::Thm(_))
        ));
        assert_eq!(
            first_binder(&checked, "RelaxedHeader.recoverKinds").0,
            name("syntaxKinds")
        );
        assert!(!base.environment().contains(&name(instance)));
    });
}

const RELAX_TYPES: &str = "set_option backward.isDefEq.respectTransparency.types false in\n";

// Lean 4.36, tests/elab/9077.lean, scenarios 2 and 3. The expected argument
// is well typed at implicit transparency. Search must nevertheless obtain a
// dictionary for Copy α at instance transparency before it can use that value.
fn dictionary_assignment(extra: &str, carrier: &str, binder: &str) -> String {
    format!(
        r#"class Dict (α : Type) where
  n : Nat
@[implicit_reducible] def Copy (α : Type) := α
axiom Key (α : Type) {binder} : Type
class Need (β : Type) where
  n : Nat
instance selectKey (α : Type) [d : Dict α] : Need (@Key α d) where
  n := 7
{extra}def selected (α : Type) [d : Dict α] : Need (@Key {carrier} d) := inferInstance"#
    )
}

const COPY_DICT: &str = "instance copied (α : Type) [d : Dict α] : Dict (Copy α) := d\n";
const OTHER_DICT: &str = "instance different (α : Type) : Dict (Copy α) where\n  n := 0\n";
const RELAX_INSTANCE: &str =
    "set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in\n";

fn after_relaxed_instance() -> String {
    let relaxed = dictionary_assignment(RELAX_INSTANCE, "(Copy α)", "(d : Dict α)");
    format!(
        "{relaxed}\ndef restored (α : Type) [d : Dict α] : Need (@Key (Copy α) d) := inferInstance"
    )
}

fn ordinary_dictionary() -> String {
    dictionary_assignment("", "(Copy α)", "(d : Dict α)").replacen(
        "selectKey (α : Type) [d : Dict α]",
        "selectKey (α : Type) {d : Dict α}",
        1,
    )
}

// The replacement has the right type, but it unfolds only at .implicit.
// This forces the comparison after synthesis to use the first argument
// pass's own transparency (tests/elab/isDefEqArgsFirstPassBump.lean).
fn first_pass_dictionary(binder: &str, option: &str) -> String {
    dictionary_assignment(
        &format!(
            "@[implicit_reducible] def copied (α : Type) [d : Dict α] : Dict (Copy α) := d\n\
             attribute [instance] copied\n{option}"
        ),
        "(Copy α)",
        binder,
    )
}

#[test]
fn synthesized_replacement_respects_the_first_pass_binder() {
    on_stack(|| {
        let base = seed();
        checked(&base, &first_pass_dictionary("[d : Dict α]", DISABLE_BUMP));
        checked(&base, &first_pass_dictionary("{d : Dict α}", ""));
        for (binder, option) in [("(d : Dict α)", ""), ("{d : Dict α}", DISABLE_BUMP)] {
            let source = first_pass_dictionary(binder, option);
            assert_instance_failure(&base, &source, "def selected ");
        }
    });
}

#[test]
fn candidate_dictionary_requires_an_instance_at_the_inferred_carrier() {
    on_stack(|| {
        let base = seed();
        let root = base.logical_root(&KVMap::new());
        let binder = "(d : Dict α)";
        checked(&base, &dictionary_assignment("", "α", binder));
        checked(&base, &ordinary_dictionary());
        checked(
            &base,
            &dictionary_assignment(RELAX_INSTANCE, "(Copy α)", binder),
        );
        // Both declarations share a source file. Only the one under
        // `set_option ... in` may reuse d without synthesizing Dict (Copy α).
        assert_instance_failure(&base, &after_relaxed_instance(), "def restored ");
        assert_eq!(base.logical_root(&KVMap::new()), root);
        let options = KVMap::from_entries(vec![(
            name("backward.isDefEq.respectTransparency.instanceSearchTypes"),
            fln::DataValue::OfBool(false),
        )]);
        let source = dictionary_assignment("", "(Copy α)", binder);
        base.check_source_files(
            &[source.as_bytes()],
            &options,
            SourceCheckLimits::new(limits()),
        )
        .unwrap()
        .into_complete()
        .unwrap();
        for extra in ["", OTHER_DICT] {
            assert_instance_failure(
                &base,
                &dictionary_assignment(extra, "(Copy α)", binder),
                "def selected ",
            );
            assert_eq!(base.logical_root(&KVMap::new()), root);
        }
        let engine = checked(&base, &dictionary_assignment(COPY_DICT, "(Copy α)", binder));
        let Some(ConstantInfo::Defn(selected)) = engine.environment().find(&name("selected"))
        else {
            panic!("missing selected");
        };
        assert!(!selected.value.has_expr_mvar());
        assert!(!selected.value.has_level_mvar());
        // The selected evidence must actually use the newly synthesized
        // dictionary. Merely checking for one and keeping d would pass K1.
        let mut evidence = &selected.value;
        while let ExprNode::Lam { body, .. } = evidence.node() {
            evidence = body;
        }
        for expected in ["inferInstance", "selectKey", "copied"] {
            let ExprNode::App { f, a } = evidence.node() else {
                panic!("expected {expected} in {evidence:?}");
            };
            let mut head = f;
            while let ExprNode::App { f, .. } = head.node() {
                head = f;
            }
            assert!(matches!(head.node(), ExprNode::Const { name: n, .. } if *n == name(expected)));
            evidence = a;
        }
        assert_eq!(base.logical_root(&KVMap::new()), root);
    });
}

fn implicit_argument(binder: &str, option: &str) -> String {
    format!(
        r#"class Witness where
  n : Nat
def original : Witness := ⟨0⟩
@[implicit_reducible] def alternate : Witness := original
axiom Key {binder} : Type
class Needs (k : Type) where
  n : Nat
instance : Needs (@Key alternate) where
  n := 0
{option}def selected : Needs (@Key original) := inferInstance"#
    )
}

const DISABLE_BUMP: &str = "set_option backward.isDefEq.implicitBump false in\n";

const STRICT_BINDERS: &str = r#"def strictId {{A : Type}} (x : A) : A := x
def strictFun : ∀ {{A : Type}}, A → A := fun {{A : Type}} (x : A) => x
section
variable {{A : Type}}
def strictSection (x : A) : A := x
end
theorem from_header : strictId (3 : Nat) = 3 := rfl
theorem from_fun : strictFun (5 : Nat) = 5 := rfl
theorem from_section : strictSection (7 : Nat) = 7 := rfl"#;

const MIXED_BINDERS: &str = r#"class Witness where
  n : Nat
def original : Witness := ⟨0⟩
abbrev direct : Witness := original
@[implicit_reducible] def alternate : Witness := original
axiom Key {x : Witness} [w : Witness] {y : Witness} : Type
class Needs (k : Type) where
  n : Nat
instance : Needs (@Key direct alternate alternate) where
  n := 0
set_option backward.isDefEq.implicitBump false in
def instanceOnly : Needs (@Key original original alternate) := inferInstance
def restored : Needs (@Key original original original) := inferInstance"#;

fn blocked_after_instance() -> String {
    format!(
        "{MIXED_BINDERS}\n{DISABLE_BUMP}def blocked : Needs (@Key original original original) := inferInstance"
    )
}

#[test]
fn strict_ascii_binders_survive_headers_terms_and_sections() {
    on_stack(|| {
        let checked = checked(&seed(), STRICT_BINDERS);
        for declaration in ["strictId", "strictFun", "strictSection"] {
            assert_eq!(
                first_binder(&checked, declaration).1,
                BinderInfo::StrictImplicit
            );
        }
    });
}

#[test]
fn dictionary_transparency_does_not_escape_to_the_next_implicit() {
    on_stack(|| {
        let base = seed();
        checked(&base, MIXED_BINDERS);
        assert_instance_failure(&base, &blocked_after_instance(), "def blocked ");
    });
}

#[test]
fn implicit_bump_distinguishes_ordinary_and_instance_binders() {
    on_stack(|| {
        let base = seed();
        for binder in ["{w : Witness}", "{{w : Witness}}", "⦃w : Witness⦄"] {
            checked(&base, &implicit_argument(binder, ""));
            assert_instance_failure(
                &base,
                &implicit_argument(binder, DISABLE_BUMP),
                "def selected ",
            );
        }
        checked(&base, &implicit_argument("[w : Witness]", DISABLE_BUMP));
        assert_instance_failure(
            &base,
            &implicit_argument("(w : Witness)", ""),
            "def selected ",
        );
    });
}

fn literal_index(attribute: &str, option: &str) -> String {
    format!(
        r#"{attribute}def Label := String
structure Tagged (tag : Label) where
  n : Nat
instance : Inhabited (Tagged tag) where
  default := ⟨0⟩
{option}def emptyTag : Tagged ("test" : Label) := default"#
    )
}

fn assert_instance_failure(base: &Engine, source: &str, declaration: &str) {
    let Err(error) = base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    ) else {
        panic!("expected instance synthesis failure for {declaration}");
    };
    let fln::SourceCheckError::Command { offset, error, .. } = error else {
        panic!("expected command failure for {declaration}, got {error:?}");
    };
    assert_eq!(source.find(declaration), Some(offset));
    assert!(
        matches!(
            error.as_ref(),
            fln::EngineExecutionError::Frontend(fln::DefinitionFrontendError::Elaborate(
                fln_elab::NatDefinitionElabError::Inference(
                    fln_elab::source::SourceInferenceError::InstanceSynthesisRequired(_)
                )
            ))
        ),
        "{error:?}"
    );
}

#[test]
fn instance_search_respects_alias_transparency_for_constructor_and_literal_indices() {
    on_stack(|| {
        let base = seed();
        let root = base.logical_root(&KVMap::new());
        let relaxed = indexed_instance("", RELAX_TYPES);
        let accepted = checked(&base, &relaxed);
        assert!(
            accepted
                .environment()
                .contains(&name("RelaxedHeader.default_raw"))
        );
        assert_instance_failure(&base, &indexed_instance("", ""), "def emptySyntax ");
        checked(&base, &literal_index("@[implicit_reducible] ", ""));
        checked(&base, &literal_index("", RELAX_TYPES));
        assert_instance_failure(&base, &literal_index("", ""), "def emptyTag ");
        assert_eq!(base.logical_root(&KVMap::new()), root);
    });
}

#[test]
fn relaxed_headers_infer_types_and_type_families_without_shadowing_known_globals() {
    on_stack(|| {
        let checked = checked(&seed(), TYPE_HEADERS);
        let (carrier, style, type_) = first_binder(&checked, "keepCarrier");
        assert_eq!(carrier, name("inferredCarrier"));
        assert_eq!(style, BinderInfo::Implicit);
        assert!(matches!(type_.node(), ExprNode::Sort { .. }));
        let (family, style, type_) = first_binder(&checked, "keepFamily");
        assert_eq!(family, name("inferredFamily"));
        assert_eq!(style, BinderInfo::Implicit);
        assert!(matches!(type_.node(), ExprNode::ForallE { .. }));
        let (value, style, type_) = first_binder(&checked, "useInstalled");
        assert_eq!(value, name("value"));
        assert_eq!(style, BinderInfo::Default);
        assert_eq!(type_, Expr::const_(name("InstalledCarrier"), vec![]));
    });
}

#[test]
fn strict_and_relaxed_options_are_scoped_and_explicit_parameters_still_work() {
    on_stack(|| {
        let checked = checked(&seed(), SCOPED_OPTIONS);
        for (declaration, binder) in [
            ("strictSuffix", "α₁'"),
            ("explicitlyRelaxed", "longCarrier"),
            ("defaultRestored", "anotherCarrier"),
        ] {
            let (actual, style, _) = first_binder(&checked, declaration);
            assert_eq!(actual, name(binder));
            assert_eq!(style, BinderInfo::Implicit);
        }
        assert_eq!(
            first_binder(&checked, "explicitlyBound").1,
            BinderInfo::Default
        );
    });
}

#[test]
fn universe_names_obey_both_options_while_explicit_names_and_holes_remain_valid() {
    on_stack(|| {
        let checked = checked(&seed(), UNIVERSE_HEADERS);
        for (declaration, parameter) in [
            ("relaxedUniverse", "wideUniverse"),
            ("strictUniverse", "u₁'"),
            ("explicitUniverse", "DeclaredLevel"),
            ("explicitStrictUniverse", "DeclaredLevel"),
        ] {
            let constant = checked.environment().find(&name(declaration)).unwrap();
            assert_eq!(constant.constant_val().level_params, [name(parameter)]);
            assert_eq!(first_binder(&checked, declaration).1, BinderInfo::Default);
        }
        let constant = checked
            .environment()
            .find(&name("anonymousUniverse"))
            .unwrap();
        assert_eq!(constant.constant_val().level_params.len(), 1);
        assert!(!constant.constant_val().type_.has_level_mvar());
    });
}

#[test]
fn empty_world_headers_use_the_same_relaxed_policy_without_assumed_init_names() {
    on_stack(|| {
        let initial = Engine::builder().build_empty();
        let module = name("EmptyAutoImplicit");
        let checked = initial
            .check_source_modules(
                &[SourceModuleInput {
                    name: &module,
                    source: EMPTY_PRELUDE.as_bytes(),
                }],
                &module,
                &KVMap::new(),
                SourceModuleCheckLimits::new(SourceCheckLimits::new(limits())),
            )
            .unwrap()
            .into_complete()
            .unwrap();
        assert!(initial.environment().is_empty());
        for (declaration, binder) in [("keepUnit", "Unit"), ("keepIO", "IO")] {
            let (actual, style, type_) = first_binder(&checked.checked.engine, declaration);
            assert_eq!(actual, name(binder));
            assert_eq!(style, BinderInfo::Implicit);
            assert!(matches!(type_.node(), ExprNode::Sort { .. }));
            assert!(!checked.checked.engine.environment().contains(&name(binder)));
        }
    });
}

#[test]
fn public_headers_do_not_auto_bind_unique_private_resolutions() {
    on_stack(|| {
        let base = seed();
        let root = base.logical_root(&KVMap::new());
        let module = name("HeaderScope");
        for (body, binder) in MODULE_HEADERS {
            let source = format!("module\nprelude\n{body}");
            let result = base.check_source_modules(
                &[SourceModuleInput {
                    name: &module,
                    source: source.as_bytes(),
                }],
                &module,
                &KVMap::new(),
                SourceModuleCheckLimits::new(SourceCheckLimits::new(limits())),
            );
            if let Some(binder) = binder {
                let checked = result
                    .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
                    .into_complete()
                    .unwrap();
                let (actual, style, type_) = first_binder(&checked.checked.engine, "keep");
                assert_eq!(actual, name(binder), "{source}");
                assert_eq!(style, BinderInfo::Implicit, "{source}");
                assert!(matches!(type_.node(), ExprNode::Sort { .. }), "{source}");
            } else {
                assert!(result.is_err(), "accepted {source}");
            }
            assert_eq!(base.logical_root(&KVMap::new()), root);
        }
    });
}

#[test]
fn unknown_bodies_qualified_names_hygiene_and_invalid_headers_remain_refused() {
    on_stack(|| {
        let base = seed();
        let root = base.logical_root(&KVMap::new());
        for source in REFUSED {
            assert!(
                base.check_source_files(
                    &[source.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits()),
                )
                .is_err(),
                "accepted {source}"
            );
            assert_eq!(base.logical_root(&KVMap::new()), root);
        }
    });
}

#[test]
fn exact_pin_agrees_on_relaxed_header_option_and_unknown_name_cases() {
    let reference = std::env::var_os("FLN_REFERENCE_LEAN")
        .map(PathBuf::from)
        .or_else(|| {
            let library = PathBuf::from(std::env::var_os("FLN_REFERENCE_LIB")?);
            Some(library.parent()?.parent()?.join("bin/lean"))
        })
        .filter(|path| path.is_file());
    let Some(reference) = reference else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference is required"
        );
        eprintln!("SKIP: relaxed auto-implicit differential requires the pinned Reference");
        return;
    };
    let identity = Command::new(&reference).arg("--githash").output().unwrap();
    assert!(identity.status.success());
    assert_eq!(
        String::from_utf8(identity.stdout).unwrap().trim(),
        fln::OLEAN_PIN_COMMIT
    );
    let root = std::env::temp_dir().join(format!(
        "fln-relaxed-auto-implicits-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&root).unwrap();
    let prelude_instance = indexed_instance("@[implicit_reducible] ", "");
    let relaxed = indexed_instance("", RELAX_TYPES);
    let accepted = [
        prelude_instance.as_str(),
        relaxed.as_str(),
        TYPE_HEADERS,
        SCOPED_OPTIONS,
        STRICT_BINDERS,
        MIXED_BINDERS,
        UNIVERSE_HEADERS,
        EMPTY_PRELUDE,
    ];
    for (index, (source, accepted)) in accepted
        .into_iter()
        .map(|source| (source, true))
        .chain(REFUSED.iter().map(|source| (*source, false)))
        .map(|(source, accepted)| (source.to_owned(), accepted))
        .chain([
            (indexed_instance("", ""), false),
            (literal_index("", ""), false),
            (literal_index("@[implicit_reducible] ", ""), true),
            (literal_index("", RELAX_TYPES), true),
            (implicit_argument("{w : Witness}", ""), true),
            (implicit_argument("{w : Witness}", DISABLE_BUMP), false),
            (implicit_argument("{{w : Witness}}", ""), true),
            (implicit_argument("{{w : Witness}}", DISABLE_BUMP), false),
            (implicit_argument("⦃w : Witness⦄", ""), true),
            (implicit_argument("⦃w : Witness⦄", DISABLE_BUMP), false),
            (implicit_argument("[w : Witness]", DISABLE_BUMP), true),
            (implicit_argument("(w : Witness)", ""), false),
            (blocked_after_instance(), false),
            (dictionary_assignment("", "α", "(d : Dict α)"), true),
            (dictionary_assignment("", "(Copy α)", "(d : Dict α)"), false),
            (ordinary_dictionary(), true),
            (
                dictionary_assignment(RELAX_INSTANCE, "(Copy α)", "(d : Dict α)"),
                true,
            ),
            (after_relaxed_instance(), false),
            (
                dictionary_assignment(OTHER_DICT, "(Copy α)", "(d : Dict α)"),
                false,
            ),
            (
                dictionary_assignment(COPY_DICT, "(Copy α)", "(d : Dict α)"),
                true,
            ),
            (first_pass_dictionary("[d : Dict α]", DISABLE_BUMP), true),
            (first_pass_dictionary("{d : Dict α}", ""), true),
            (first_pass_dictionary("(d : Dict α)", ""), false),
            (first_pass_dictionary("{d : Dict α}", DISABLE_BUMP), false),
        ])
        .chain(MODULE_HEADERS.iter().map(|(body, binder)| {
            (
                format!("module\npublic import Init\n{body}"),
                binder.is_some(),
            )
        }))
        .enumerate()
    {
        let file = root.join(format!("case-{index}.lean"));
        std::fs::write(&file, &source).unwrap();
        let output = Command::new(&reference)
            .current_dir(&root)
            .env_remove("LEAN_PATH")
            .env_remove("LEAN_SYSROOT")
            .arg("-j1")
            .arg(&file)
            .output()
            .unwrap();
        assert_eq!(output.status.success(), accepted, "{source}\n{output:?}");
    }
}
