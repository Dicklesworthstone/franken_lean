//! Explicit quotation capture kinds choose clauses, not just capture names.
#![forbid(unsafe_code)]
use fln::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name, SourceCheckLimits,
};
use fln_env::constants::ConstantInfo;

fn check(source: &str) -> Result<usize, String> {
    let admission = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let engine = Engine::with_source_seed(admission)
        .unwrap()
        .into_complete()
        .unwrap();
    engine
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(admission),
        )
        .map_err(|error| format!("{error:?}"))
        .map(|result| result.into_complete().unwrap().theorems)
}

#[test]
fn quotation_section_capture_cannot_fall_back_to_a_shadowed_global() {
    for body in ["x", "Nat.add x 1"] {
        let source = format!(
            "def x : Nat := 1\nsection\nvariable (x : Nat)\nnotation \"capturedValue!\" => {body}\nend\ntheorem escaped : capturedValue! = 1 := rfl\n"
        );
        let error = check(&source).expect_err("section capture must not become global x");
        assert!(error.contains("UnknownMemberConstant"), "{error}");
    }
    // The refusal is about a captured lexical identity, not the presence of a
    // section or an unrelated variable. Explicit root qualification is global.
    for variables in ["variable (y : Nat)", "variable (x : Nat)"] {
        let source = format!(
            "def x : Nat := 1\nsection\n{variables}\nnotation \"globalValue!\" => _root_.x\nend\ntheorem globalMeaning : globalValue! = 1 := rfl\n"
        );
        assert_eq!(check(&source).unwrap(), 1);
    }
}

#[test]
fn quotation_section_capture_survives_shadowing_and_closes_definitions() {
    let source = r#"
def x : Nat := 1
section
variable (x : Nat)
notation "capturedValue!" => x
def fromSection : Nat := capturedValue!
def fromBinder : Nat := (fun x : Nat => Nat.add capturedValue! x) 0
section
variable (x : Nat)
def fromShadowedSection : Nat := capturedValue!
end
end
theorem sectionIdentity (n : Nat) : fromSection n = n := rfl
theorem binderIdentity (n : Nat) : fromBinder n = n := rfl
theorem shadowedIdentity (n : Nat) : fromShadowedSection n = n := rfl
"#;
    assert_eq!(check(source).unwrap(), 3);
    // If the fresh binder or same-spelled global were selected, one of these
    // definitions would lose the captured parameter and this statement could
    // not elaborate. A wrong result also remains a semantic rejection.
    assert!(check(&source.replace("fromSection n = n", "fromSection n = 1")).is_err());
}

#[test]
fn later_sections_cannot_reuse_an_escaped_quotation_identity() {
    for tail in [
        "section\nvariable (x : Nat)\ntheorem escaped : capturedValue! = x := rfl\nend\n",
        "section\nvariable (x : Nat)\nsection\nvariable (x : Nat)\ntheorem escaped : capturedValue! = x := rfl\nend\nend\n",
    ] {
        let source = format!(
            "def x : Nat := 1\nsection\nvariable (x : Nat)\nnotation \"capturedValue!\" => x\nend\n{tail}"
        );
        let error = check(&source).expect_err("a later binder cannot revive an old capture");
        assert!(error.contains("UnknownMemberConstant"), "{error}");
    }
}

#[test]
fn local_notation_and_macro_quotations_capture_section_only_names() {
    let source = r#"
section
variable (secret : Nat)
local notation "localValue!" => secret
macro "macroValue!" : term => `(secret)
def fromLocal : Nat := localValue!
def fromMacro : Nat := macroValue!
end
theorem localIdentity (n : Nat) : fromLocal n = n := rfl
theorem macroIdentity (n : Nat) : fromMacro n = n := rfl
"#;
    assert_eq!(check(source).unwrap(), 2);
    let escaped = format!("{source}theorem escaped : macroValue! = 1 := rfl\n");
    let error = check(&escaped).expect_err("macro capture must expire with the section");
    assert!(error.contains("UnknownMemberConstant"), "{error}");
    let nonlocal = "section\nvariable (secret : Nat)\nnotation \"nonlocalValue!\" => secret\nend\n";
    let error = check(nonlocal).expect_err("nonlocal notation still requires quotation precheck");
    assert!(error.contains("quotation precheck"), "{error}");
}

#[test]
fn captured_section_identities_survive_binder_annotation_replay() {
    let source = r#"
section
variable (A : Type) (a : A)
local notation "sectionValue!" => a
def beforeUpdate := sectionValue!
variable {A}
def afterUpdate := sectionValue!
variable (b : A)
local notation "secondValue!" => b
def afterNewVariable := secondValue!
end
theorem beforeIdentity : beforeUpdate Nat 7 = 7 := rfl
theorem afterIdentity : afterUpdate 8 = 8 := rfl
theorem afterNewIdentity : afterNewVariable 9 = 9 := rfl
"#;
    assert_eq!(check(source).unwrap(), 3);
}

#[test]
fn theorem_quotation_captures_respect_explicitly_included_assumptions() {
    let source = r#"
section
variable (P : Prop) (h : P)
local notation "sectionProof!" => h
include h
theorem localProof : P := by exact sectionProof!
end
"#;
    assert_eq!(check(source).unwrap(), 1);
    let excluded = source.replace("include h\n", "");
    let error = check(&excluded).expect_err(
        "a captured proof cannot reintroduce a section assumption omitted by the theorem",
    );
    assert!(error.contains("UnknownConstant"), "{error}");
}

#[test]
fn quotation_section_fields_keep_the_captured_receiver_and_complete_path() {
    let source = r#"
structure Box where
  val : Nat
structure Container where
  inner : Box
namespace box
def val : Nat := 1
end box
section
variable (box : Box) (container : Container)
notation "capturedField!" => box.val
local notation "nestedField!" => container.inner.val
def fromField : Nat := capturedField!
def fromNestedField : Nat := nestedField!
def fromFieldBinder : Nat := (fun box : Nat => Nat.add capturedField! box) 0
section
variable (box : Nat)
def fromShadowedField : Nat := capturedField!
end
end
theorem fieldValue : fromField { val := 2 } = 2 := rfl
theorem nestedFieldValue : fromNestedField { inner := { val := 3 } } = 3 := rfl
theorem fieldBinderValue : fromFieldBinder { val := 4 } = 4 := rfl
theorem shadowedFieldValue : fromShadowedField { val := 5 } = 5 := rfl
"#;
    assert_eq!(check(source).unwrap(), 4);
    assert!(
        check(&source.replace("fromField { val := 2 } = 2", "fromField { val := 2 } = 1")).is_err()
    );
}

#[test]
fn an_expired_dotted_capture_cannot_fall_back_to_a_global_receiver() {
    let source = r#"
structure Box where
  val : Nat
def box : Box := { val := 1 }
section
variable (box : Box)
notation "receiverField!" => box.val
def readReceiver : Nat := receiverField!
end
theorem receiverValue : readReceiver { val := 2 } = 2 := rfl
"#;
    assert_eq!(check(source).unwrap(), 1);
    let escaped = format!("{source}theorem escaped : receiverField! = 1 := rfl\n");
    let error = check(&escaped).expect_err("the global receiver cannot replace an expired capture");
    assert!(error.contains("UnknownMemberConstant"), "{error}");
}

#[test]
fn quotation_field_captures_do_not_fall_back_to_a_shadowed_namespace() {
    let head = "structure Box where\n  val : Nat\nnamespace box\ndef val : Nat := 1\nend box\n";
    let cases = [
        (
            "section variable",
            "section\nvariable (box : Box)\nnotation \"fieldSection!\" => box.val\nend\ntheorem escaped : fieldSection! = 1 := rfl\n",
            "UnknownMemberConstant",
        ),
        (
            "quotation binder",
            "notation \"fieldFn!\" => fun box : Box => box.val\ntheorem escaped : fieldFn! ({ val := 2 } : Box) = 1 := rfl\n",
            // The pin's first error: "Not a definitional equality" (`validateDefEqAttr`).
            "NotDefEq",
        ),
        (
            "notation parameter",
            "notation \"fieldArg!\" box => box.val\ntheorem escaped : fieldArg! ({ val := 2 } : Box) = 2 := rfl\n",
            "",
        ),
    ];
    let results: Vec<_> = cases
        .iter()
        .map(|(label, source, feature)| (*label, check(&format!("{head}{source}")), *feature))
        .collect();
    for (label, result, feature) in &results {
        let error = result.as_ref().expect_err(&format!(
            "{label} must not accept the pin-refused quotation: {results:?}"
        ));
        if !feature.is_empty() {
            assert!(error.contains(feature), "{label}: {error}");
        }
    }
    // A quotation binder and its dotted use now share a hygienic identity.
    // The same function proves the actual field value, while the original
    // wrong equality above must still fail elaboration despite `box.val = 1`.
    let source = format!(
        "{head}notation \"fieldFn!\" => fun box : Box => box.val\ntheorem selected : fieldFn! ({{ val := 2 }} : Box) = 2 := rfl\n"
    );
    assert_eq!(check(&source).unwrap(), 1);
    for (body, expected) in [("_root_.box.val", 1), ("boxcar.val", 3), ("«box.val»", 4)] {
        let source = format!(
            "{head}namespace boxcar\ndef val : Nat := 3\nend boxcar\ndef «box.val» : Nat := 4\nsection\nvariable (box : Box)\nnotation \"globalField!\" => {body}\nend\ntheorem globalMeaning : globalField! = {expected} := rfl\n"
        );
        assert_eq!(check(&source).unwrap(), 1, "{body}");
    }
}

#[test]
fn numeric_captures_do_not_match_identifiers_or_parenthesized_terms() {
    let source = r#"
syntax "numeric! " term:max : term
macro_rules
  | `(numeric! $x:num) => `((10 : Nat))
  | `(numeric! $_) => `((20 : Nat))
theorem a : numeric! 4 = (10 : Nat) := rfl
theorem b : numeric! Nat.zero = (20 : Nat) := rfl
theorem c : numeric! (4) = (20 : Nat) := rfl
"#;
    assert_eq!(check(source).unwrap(), 3);
    assert!(check(&source.replace("numeric! Nat.zero = (20", "numeric! Nat.zero = (10")).is_err());
}

#[test]
fn identifier_captures_do_not_match_numeric_or_string_literals() {
    let source = r#"
syntax "identifier! " term:max : term
macro_rules
  | `(identifier! $x:ident) => `((10 : Nat))
  | `(identifier! $_) => `((20 : Nat))
theorem a : identifier! Nat.zero = (10 : Nat) := rfl
theorem b : identifier! 4 = (20 : Nat) := rfl
theorem c : identifier! "value" = (20 : Nat) := rfl
"#;
    assert_eq!(check(source).unwrap(), 3);
    assert!(check(&source.replace("identifier! 4 = (20", "identifier! 4 = (10")).is_err());
}

#[test]
fn string_captures_do_not_match_identifiers_or_numeric_literals() {
    let source = r#"
syntax "stringKind! " term:max : term
macro_rules
  | `(stringKind! $x:str) => `((10 : Nat))
  | `(stringKind! $_) => `((20 : Nat))
theorem a : stringKind! "value" = (10 : Nat) := rfl
theorem b : stringKind! Nat.zero = (20 : Nat) := rfl
theorem c : stringKind! 4 = (20 : Nat) := rfl
"#;
    assert_eq!(check(source).unwrap(), 3);
    assert!(check(&source.replace("stringKind! 4 = (20", "stringKind! 4 = (10")).is_err());
}

#[test]
fn anonymous_annotated_captures_still_check_their_kind() {
    let source = r#"
syntax "wildKind! " term:max : term
macro_rules
  | `(wildKind! $_:num) => `((10 : Nat))
  | `(wildKind! $_:ident) => `((20 : Nat))
  | `(wildKind! $_) => `((30 : Nat))
theorem a : wildKind! 4 = (10 : Nat) := rfl
theorem b : wildKind! Nat.zero = (20 : Nat) := rfl
theorem c : wildKind! (4) = (30 : Nat) := rfl
"#;
    assert_eq!(check(source).unwrap(), 3);
}

#[test]
fn pseudo_term_annotations_remain_unconditional_captures() {
    let source = r#"
syntax "anyTerm! " term:max : term
macro_rules | `(anyTerm! $x:term) => `((10 : Nat))
theorem a : anyTerm! 4 = (10 : Nat) := rfl
theorem b : anyTerm! Nat.zero = (10 : Nat) := rfl
theorem c : anyTerm! "value" = (10 : Nat) := rfl
theorem d : anyTerm! (Nat.add 2 3) = (10 : Nat) := rfl
"#;
    assert_eq!(check(source).unwrap(), 4);
}

#[test]
fn nested_capture_kinds_guard_the_exact_child_before_binding() {
    let source = r#"
syntax "nestedKind! " term:max : term
macro_rules
  | `(nestedKind! (Nat.add $x:num $y)) => `($x)
  | `(nestedKind! $_) => `((20 : Nat))
theorem a : nestedKind! (Nat.add 4 5) = (4 : Nat) := rfl
theorem b : nestedKind! (Nat.add Nat.zero 5) = (20 : Nat) := rfl
"#;
    assert_eq!(check(source).unwrap(), 2);
    assert!(
        check(&source.replace(
            "nestedKind! (Nat.add Nat.zero 5) = (20",
            "nestedKind! (Nat.add Nat.zero 5) = (0"
        ))
        .is_err()
    );
}

#[test]
fn a_kind_mismatch_without_a_fallback_refuses_instead_of_expanding() {
    let source = r#"
syntax "onlyNumber! " term:max : term
macro_rules | `(onlyNumber! $x:num) => `((10 : Nat))
theorem a : onlyNumber! 4 = (10 : Nat) := rfl
"#;
    assert_eq!(check(source).unwrap(), 1);
    assert!(check(&source.replace("onlyNumber! 4 =", "onlyNumber! Nat.zero =")).is_err());
}

#[test]
fn imported_and_replayed_rules_keep_explicit_capture_kind_guards() {
    use fln::source_check::modules::SourceModuleCheckLimits;
    use fln::{Name, SourceModuleInput};
    let admission = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let source_limits = SourceCheckLimits::new(admission);
    let engine = Engine::with_source_seed(admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let library = Name::from_components(["Lib"]);
    let main = Name::from_components(["Main"]);
    let result = engine
        .check_source_modules(
            &[
                SourceModuleInput {
                    name: &library,
                    source: br#"
syntax "fromModule! " term:max : term
macro_rules
  | `(fromModule! $x:num) => `((10 : Nat))
  | `(fromModule! $_) => `((20 : Nat))
"#,
                },
                SourceModuleInput {
                    name: &main,
                    source: b"import Lib\ntheorem t : fromModule! Nat.zero = (20 : Nat) := rfl",
                },
            ],
            &main,
            &KVMap::new(),
            SourceModuleCheckLimits::new(source_limits),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let resumed = result.checked.engine;
    assert_eq!(
        resumed
            .check_source_files(
                &[b"theorem t2 : fromModule! 4 = (10 : Nat) := rfl\ntheorem t3 : fromModule! Nat.zero = (20 : Nat) := rfl"],
                &KVMap::new(),
                source_limits,
            )
            .unwrap()
            .into_complete()
            .unwrap()
            .theorems,
        2
    );
    assert!(
        resumed
            .check_source_files(
                &[b"theorem wrong : fromModule! Nat.zero = (10 : Nat) := rfl"],
                &KVMap::new(),
                source_limits,
            )
            .is_err()
    );
}

#[test]
fn a_rule_over_an_atom_kind_expands_the_whole_literal() {
    for registration in [
        "macro_rules (kind := num)\n  | `($n:num) => `(\"number\")\n",
        "macro_rules\n  | `($n:num) => `(\"number\")\n",
        "macro_rules (kind := num)\n  | n => `(\"number\")\n",
    ] {
        let source = format!("{registration}theorem t : (2 : String) = \"number\" := rfl\n");
        assert_eq!(check(&source).unwrap(), 1, "{registration}");
        assert!(check(&source.replace("= \"number\"", "= \"wrong\"")).is_err());
    }
    assert_eq!(check("theorem t : 2 = (2 : Nat) := rfl\n").unwrap(), 1);
}

#[test]
fn atom_clauses_keep_order_and_fall_back_to_the_builtin_elaborator() {
    let source = r#"
macro_rules
  | `(num| 2) => `("two")
  | `(num| 4) => `("four")
theorem first : (2 : String) = "two" := rfl
theorem builtin : (3 : Nat) = 3 := rfl
macro_rules | `(num| 2) => `("newest")
theorem newer : (2 : String) = "newest" := rfl
section
local macro_rules
  | `(num| 2) => `("first clause")
  | `($_:num) => `("fallback clause")
theorem overlappingFirst : (2 : String) = "first clause" := rfl
theorem overlappingFallback : (5 : String) = "fallback clause" := rfl
end
macro_rules | `(str| "marked") => `(7)
theorem strings : ("marked" : Nat) = 7 := rfl
def untouched : String := "not marked"
"#;
    assert_eq!(check(source).unwrap(), 6);
    assert!(check(&source.replace("= \"newest\"", "= \"two\"")).is_err());
}

#[test]
fn identifier_rules_preserve_binder_declaration_and_field_names() {
    let source = r#"
inductive Exists.{u} {A : Sort u} (P : A -> Prop) : Prop where | intro (w : A) (h : P w)
macro_rules | `(magic) => `(7)
def magic : Nat := 9
def binder (magic : Nat) : Nat := 3
theorem expandedIdentifier : (magic : Nat) = 7 := rfl
theorem localValue : (let magic : Nat := 9; magic) = 7 := rfl
theorem parameter : (fun (magic : Nat) => magic) 9 = 7 := rfl
structure Box where
  magic : Nat
def boxed : Box := { magic := 9 }
theorem fieldLabel : boxed.magic = 9 := rfl
def punned : Box := { magic }
theorem pun : punned.magic = 7 := rfl
theorem existsBinder : (∃ magic : Nat, magic = 7) := ⟨0, rfl⟩
theorem forallBinder : ∀ magic : Nat, magic = 7 := by
  intro magic
  rfl
"#;
    assert_eq!(check(source).unwrap(), 7);
}

#[test]
fn atomic_rules_restore_lexical_scope_and_keep_global_updates() {
    let source = r#"
macro_rules | `(num| 2) => `("global")
section
local macro_rules | `(num| 2) => `("local")
theorem inside : (2 : String) = "local" := rfl
macro_rules | `(num| 3) => `("survives")
end
theorem outside : (2 : String) = "global" := rfl
theorem globalUpdate : (3 : String) = "survives" := rfl
namespace Atomic
scoped macro_rules | `(num| 4) => `("scoped")
theorem active : (4 : String) = "scoped" := rfl
end Atomic
theorem inactive : (4 : Nat) = 4 := rfl
open scoped Atomic
theorem reactivated : (4 : String) = "scoped" := rfl
"#;
    assert_eq!(check(source).unwrap(), 6);
}

#[test]
fn numeral_macros_do_not_rewrite_universes_or_quotation_data() {
    let source = r#"
syntax "quotedNumber!" : term
macro_rules | `(quotedNumber!) => `(3)
macro_rules | `($n:num) => `("number")
def universeValue : Type 1 := Type 0
theorem translated : (2 : String) = "number" := rfl
theorem nestedQuotation : (quotedNumber! : String) = "number" := rfl
"#;
    assert_eq!(check(source).unwrap(), 2);
}

#[test]
fn nested_quotations_match_and_construct_syntax_without_capturing_caller_binders() {
    let source = r#"
syntax "unquoteNow " term : term
macro_rules | `(unquoteNow `($x)) => `($x)
macro "quoteRoundtrip " x:term : term => `(unquoteNow `($x))
macro "quoteConst " v:term : term => `(unquoteNow `(fun x => $v))
theorem direct {p : Prop} (h : p) : p := unquoteNow `(h)
theorem constructed {p : Prop} (h : p) : p := quoteRoundtrip h
theorem nestedBinder (x : Nat) : quoteRoundtrip (let x := x + 1; x) = x + 1 := rfl
theorem preserved {p q : Prop} (x : p) (hq : q) : p := (quoteConst x) hq
"#;
    assert_eq!(check(source).unwrap(), 4);
    assert!(check(&source.replace("= x + 1 := rfl", "= x + 2 := rfl")).is_err());
}

#[test]
fn escaped_pattern_identifiers_do_not_bind_template_captures() {
    for pattern in ["$$x", "`($$x)", "`($$x:ident)"] {
        let source =
            format!("syntax \"h \" term : term\nmacro_rules | `(h {pattern}) => `(g $x)\n");
        let error = check(&source).expect_err("escaped x is syntax, not a bound macro variable");
        assert!(
            error.contains("an antiquotation of no macro variable"),
            "{error}"
        );
    }
}

#[test]
fn escaped_pattern_antiquotations_match_one_stage_without_binding_the_literal_name() {
    let source = r#"
syntax "quoteStage " term:max : term
macro_rules
  | `(quoteStage `($$x)) => `((1 : Nat))
  | `(quoteStage `($$$x)) => `((2 : Nat))
  | `(quoteStage $_) => `((3 : Nat))
macro "produceEscaped" : term => `(quoteStage `($$x))
theorem firstStage : quoteStage `($x) = 1 := rfl
theorem secondStage : quoteStage `($$x) = 2 := rfl
theorem differentName : quoteStage `($y) = 3 := rfl
theorem ordinaryIdentifier : quoteStage `(x) = 3 := rfl
theorem escapedTemplate : produceEscaped = 1 := rfl
"#;
    assert_eq!(check(source).unwrap(), 5);
    assert!(check(&source.replace("= 2 := rfl", "= 1 := rfl")).is_err());
}

#[test]
fn escaped_annotations_and_nested_expressions_keep_their_quotation_stage() {
    let source = r#"
syntax "quoteTypedStage " term:max : term
macro_rules
  | `(quoteTypedStage `($$x:ident)) => `((1 : Nat))
  | `(quoteTypedStage $_) => `((2 : Nat))
macro "produceTypedEscaped" : term => `(quoteTypedStage `($$x:ident))
syntax "quoteNestedExpr " term:max : term
macro_rules | `(quoteNestedExpr `($$($captured))) => `($captured)
macro "produceNestedExpr " x:term:max : term => `(quoteNestedExpr `($$($x)))
theorem typedPattern : quoteTypedStage `($x:ident) = 1 := rfl
theorem typedTemplate : produceTypedEscaped = 1 := rfl
theorem typedOther : quoteTypedStage `($y:ident) = 2 := rfl
theorem otherKind : quoteTypedStage `($x:term) = 2 := rfl
theorem nestedPattern : quoteNestedExpr `($(3)) = 3 := rfl
theorem nestedTemplate : produceNestedExpr 4 = 4 := rfl
"#;
    assert_eq!(check(source).unwrap(), 6);
    assert!(check(&source.replace("= 4 := rfl", "= 5 := rfl")).is_err());
    assert!(check(&source.replace("= 2 := rfl", "= 1 := rfl")).is_err());
}

#[test]
fn atomic_templates_keep_definition_site_globals_and_hygienic_binders() {
    let source = r#"
def amount : Nat := 42
macro_rules | `(str| "value") => `(amount)
macro_rules | `(str| "function") => `(fun amount : Nat => amount)
namespace Client
def amount : Nat := 99
theorem original : ("value" : Nat) = 42 := rfl
theorem underBinder : (fun amount : Nat => ("value" : Nat)) 7 = 42 := rfl
theorem bound : ("function" : Nat -> Nat) 7 = 7 := rfl
end Client
"#;
    assert_eq!(check(source).unwrap(), 3);
    assert!(check(&source.replace("(\"value\" : Nat) = 42", "(\"value\" : Nat) = 99")).is_err());
}

#[test]
fn identifier_patterns_match_original_template_names_before_global_resolution() {
    let source = r#"
def magic : Nat := 9
syntax "quotedMagic!" : term
macro_rules | `(quotedMagic!) => `(magic)
syntax "qualifiedMagic!" : term
macro_rules | `(qualifiedMagic!) => `(_root_.magic)
syntax "captureMagic! " term:max : term
macro_rules | `(captureMagic! $value) => `($value)
syntax "nestedMagic!" : term
macro_rules | `(nestedMagic!) => `(captureMagic! magic)
namespace Definition
def magic : Nat := 11
syntax "namespacedMagic!" : term
macro_rules | `(namespacedMagic!) => `(magic)
end Definition
macro_rules | `(magic) => `(7)
theorem direct : (magic : Nat) = 7 := rfl
theorem quoted : (quotedMagic! : Nat) = 7 := rfl
theorem captured : (nestedMagic! : Nat) = 7 := rfl
theorem namespaceSpelling : (namespacedMagic! : Nat) = 7 := rfl
namespace Client
def magic : Nat := 99
theorem shadowed : (quotedMagic! : Nat) = 7 := rfl
theorem qualified : (qualifiedMagic! : Nat) = 9 := rfl
end Client
"#;
    assert_eq!(check(source).unwrap(), 6);
    assert!(
        check(&source.replace("(quotedMagic! : Nat) = 7", "(quotedMagic! : Nat) = 9")).is_err()
    );
    assert!(
        check(&source.replace(
            "(qualifiedMagic! : Nat) = 9",
            "(qualifiedMagic! : Nat) = 99"
        ))
        .is_err()
    );
}

#[test]
fn literal_macros_leave_tactic_data_in_its_original_kind() {
    let source = r#"
macro_rules | `(str| "diagnostic") => `(7)
theorem traced : True := by
  trace "diagnostic"
  exact True.intro
macro_rules | `($n:num) => `("number")
theorem congruent : "number" = "number" := by
  congr 1
"#;
    let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
    let engine = Engine::with_source_seed(EngineAdmissionLimits::new(budget))
        .unwrap()
        .into_complete()
        .unwrap();
    // A raw trace needs an observation owner. Declaration-only checking
    // deliberately refuses it instead of silently discarding the diagnostic.
    let result = engine
        .execute_source_commands_with_checks(
            source.as_bytes(),
            &KVMap::new(),
            EngineExecutionLimits::new(budget),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let theorems = ["traced", "congruent"]
        .into_iter()
        .filter(|name| {
            matches!(
                result
                    .batch
                    .engine
                    .environment()
                    .find(&Name::from_components([*name])),
                Some(ConstantInfo::Thm(_))
            )
        })
        .count();
    assert_eq!(theorems, 2);
    assert_eq!(result.traces.len(), 1);
    assert_eq!(result.traces[0].message, "diagnostic");
    assert_eq!(
        result.traces[0].at.0,
        source.find("trace \"diagnostic\"").unwrap()
    );
    assert!(!result.traces[0].is_goal_state);
    assert!(!result.traces[0].is_info);
}

#[test]
fn identifier_application_heads_are_resolved_before_term_macros() {
    let source = r#"
def functionMacroTarget (x : Nat) := x
macro_rules | `(functionMacroTarget) => `(fun _ : Nat => 7)
theorem directHead : functionMacroTarget 3 = 3 := rfl
theorem parenthesizedHead : (functionMacroTarget) 3 = 7 := rfl
theorem explicitHead : @functionMacroTarget 3 = 3 := rfl
"#;
    assert_eq!(check(source).unwrap(), 3);
    assert!(
        check(&source.replace("functionMacroTarget 3 = 3", "functionMacroTarget 3 = 7")).is_err()
    );
}

#[test]
fn a_check_of_an_existing_global_retains_the_signature_fast_path() {
    let admission = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 << 20));
    let engine = Engine::with_source_seed(admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let result = engine
        .execute_source_commands_with_checks(
            br#"
def queryMacroTarget : Nat := 9
macro_rules
  | `(queryMacroTarget) => `(7)
  | `(undeclaredMacroTarget) => `(7)
#check queryMacroTarget
#check (queryMacroTarget)
#check undeclaredMacroTarget
"#,
            &KVMap::new(),
            fln::EngineExecutionLimits::new(admission.kernel),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(result.checks.len(), 3);
    let value = |index: usize| match &result.checks[index].declaration {
        fln::Declaration::Defn(definition) => &definition.value,
        _ => panic!("a checked query must have a definition candidate"),
    };
    assert!(matches!(
        value(0).node(),
        fln::ExprNode::Const { name, .. }
            if *name == fln::Name::from_components(["queryMacroTarget"])
    ));
    assert_eq!(value(1), value(2));
    assert_ne!(value(0), value(1));
}

#[test]
fn unsupported_atomic_registrations_do_not_fall_through_to_old_rules() {
    for registration in [
        "macro_rules | `(num| 2) => do pure `(\"unsupported\")",
        "local macro_rules | `(num| 2) => Macro.throwUnsupported",
        "macro_rules | `(num| 2) => `(notDeclaredHere)",
        "macro_rules (kind := ident) | `(num| 2) => `(\"wrong kind\")",
    ] {
        let source = format!(
            "macro_rules | `(num| 2) => `(\"old\")\n{registration}\ntheorem stale : (2 : String) = \"old\" := rfl"
        );
        assert!(check(&source).is_err(), "{registration}");
    }
    for source in [
        "macro_rules | `($n:num) => `(\"number\")\nsyntax \"late!\" : term",
        "macro_rules | `($i:ident) => `(7)\nmacro_rules | `($n:num) => `(\"number\")",
    ] {
        assert!(check(source).is_err(), "{source}");
    }
}

#[test]
fn recursive_atomic_expansion_and_pseudo_category_registration_refuse() {
    for source in [
        "macro_rules | `($n:num) => `($n)\ndef loop : Nat := 2",
        "macro_rules | `($x) => `(7)\ndef unchanged : Nat := 2",
        "macro_rules | `($x:term) => `(7)\ndef unchanged : Nat := 2",
    ] {
        assert!(check(source).is_err(), "{source}");
    }
}

#[test]
fn atomic_rules_export_owned_clauses_and_replay_the_native_module_journal() {
    use fln::source_check::modules::SourceModuleCheckLimits;
    use fln::{Name, SourceModuleInput};
    let admission = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let limits = SourceCheckLimits::new(admission);
    let engine = Engine::with_source_seed(admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let library = Name::from_components(["AtomLibrary"]);
    let main = Name::from_components(["AtomConsumer"]);
    let built = engine
        .check_source_modules(
            &[
                SourceModuleInput {
                    name: &library,
                    source: br#"
macro_rules | `(num| 2) => `("library")
local macro_rules | `(num| 2) => `("not exported")
namespace Atoms
scoped macro_rules | `(num| 4) => `("scoped")
end Atoms
"#,
                },
                SourceModuleInput {
                    name: &main,
                    source: br#"
import AtomLibrary
theorem exported : (2 : String) = "library" := rfl
theorem dormant : (4 : Nat) = 4 := rfl
open scoped Atoms
theorem activated : (4 : String) = "scoped" := rfl
macro_rules | `(num| 2) => `("consumer")
theorem newer : (2 : String) = "consumer" := rfl
"#,
                },
            ],
            &main,
            &KVMap::new(),
            SourceModuleCheckLimits::new(limits),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let resumed = built.checked.engine;
    let root = resumed.logical_root(&KVMap::new());
    let checked = resumed
        .check_source_files(
            &[br#"
theorem replayed : (2 : String) = "consumer" := rfl
theorem inactiveAgain : (4 : Nat) = 4 := rfl
open scoped Atoms
theorem scopedAgain : (4 : String) = "scoped" := rfl
"#],
            &KVMap::new(),
            limits,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(checked.theorems, 3);
    assert!(
        resumed
            .check_source_files(
                &[br#"theorem staleMeaning : (2 : String) = "library" := rfl"#],
                &KVMap::new(),
                limits,
            )
            .is_err()
    );
    assert_eq!(resumed.logical_root(&KVMap::new()), root);
}

#[test]
fn nested_quotation_templates_replay_without_consuming_another_escape() {
    use fln::source_check::modules::SourceModuleCheckLimits;
    use fln::{Name, SourceModuleInput};
    let admission = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let limits = SourceCheckLimits::new(admission);
    let engine = Engine::with_source_seed(admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let library = Name::from_components(["QuoteLibrary"]);
    let main = Name::from_components(["QuoteConsumer"]);
    let built = engine
        .check_source_modules(
            &[
                SourceModuleInput {
                    name: &library,
                    source: br#"
syntax "journalUnquote " term : term
macro_rules | `(journalUnquote `($x)) => `($x)
macro "journalRoundtrip " x:term : term => `(journalUnquote `($x))
syntax "journalStage " term:max : term
macro_rules
  | `(journalStage `($$x)) => `((1 : Nat))
  | `(journalStage `($$$x)) => `((2 : Nat))
  | `(journalStage $_) => `((3 : Nat))
macro "journalEscaped" : term => `(journalStage `($$x))
macro "journalDoublyEscaped" : term => `(journalStage `($$$x))
"#,
                },
                SourceModuleInput {
                    name: &main,
                    source: br#"
import QuoteLibrary
theorem quoted (n : Nat) : journalRoundtrip n = n := rfl
theorem escaped : journalEscaped = 1 := rfl
theorem doublyEscaped : journalDoublyEscaped = 2 := rfl
"#,
                },
            ],
            &main,
            &KVMap::new(),
            SourceModuleCheckLimits::new(limits),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let resumed = built.checked.engine;
    let root = resumed.logical_root(&KVMap::new());
    let checked = resumed
        .check_source_files(
            &[br#"
theorem quotedAgain (n : Nat) : journalRoundtrip n = n := rfl
theorem escapedAgain : journalEscaped = 1 := rfl
theorem doublyEscapedAgain : journalDoublyEscaped = 2 := rfl
theorem literalNameAgain : journalStage `($y) = 3 := rfl
"#],
            &KVMap::new(),
            limits,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(checked.theorems, 4);
    assert!(
        resumed
            .check_source_files(
                &[b"theorem wrongStage : journalDoublyEscaped = 1 := rfl"],
                &KVMap::new(),
                limits,
            )
            .is_err()
    );
    assert_eq!(resumed.logical_root(&KVMap::new()), root);
}
