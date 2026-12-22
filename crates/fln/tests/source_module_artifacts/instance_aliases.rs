//! Instance indices retain the reducibility world in which they were registered.
#![forbid(unsafe_code)]
use super::*;
use source_extensions::DiscrTreeKey as Key;

const CARRIER: &str = r#"prelude
axiom lcAny : Type
axiom lcErased : Type
inductive Token where
  | left
  | right
class Supply (A : Type) where
  value : A
def Carrier : Type := Token
abbrev VisibleCarrier := Carrier
instance (priority := 2000) before : Supply VisibleCarrier := Supply.mk Token.left
"#;

#[test]
fn alias_instance_indices_remain_frozen_across_reducibility_and_physical_imports() {
    let source = format!(
        r#"{CARRIER}
def selectedBefore : Carrier := Supply.value
theorem beforeCorrect (P : Token -> Prop) (h : P Token.left) : P selectedBefore := h
attribute [reducible] Carrier
instance (priority := 1000) after : Supply VisibleCarrier := Supply.mk Token.right
namespace Regional
scoped instance (priority := 3000) regional : Supply VisibleCarrier := Supply.mk Token.left
end Regional
"#
    );
    let mut built = compiled(&[("Main", &source)]);
    // This legacy file has executable instances. Its downstream compiler
    // needs the signatures and bodies that Lake embeds in the same olean.
    built.artifacts[0]
        .compile_embedded_ir(executable::executable_ir_limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let ir = executable::decode_executable_ir(&built.artifacts[0].bytes);
    for (entry, expected) in [
        ("before", 0),
        ("after", 1),
        ("Regional.regional", 0),
        ("selectedBefore", 0),
    ] {
        assert!(ir.decls.iter().any(|decl| matches!(
            decl,
            fln_olean::ir::IrDecl::Function {
                name: owner, params, result: fln_olean::ir::IrType::UInt8, ..
            } if owner == &name(entry) && params.is_empty()
        )));
        assert_eq!(
            executable::execute_native_ir(&ir, &name(entry), &[]),
            fln::ClosedVmValue::Scalar(expected),
            "{entry}",
        );
    }
    let rows = metadata(&built.artifacts[0].bytes).instances;
    assert_eq!(rows.len(), 3);
    for (row, declaration, priority, carrier, scope) in [
        (&rows[0], "before", 2000, "Carrier", None),
        (&rows[1], "after", 1000, "Token", None),
        (
            &rows[2],
            "Regional.regional",
            3000,
            "Token",
            Some("Regional"),
        ),
    ] {
        assert_eq!(row.declaration, name(declaration));
        assert_eq!(row.priority, priority);
        assert_eq!(row.scope, scope.map(name));
        assert!(row.synth_order.is_empty());
        assert_eq!(
            row.keys,
            [Key::Const(name("Supply"), 1), Key::Const(name(carrier), 0)]
        );
    }
    let receipt = imported(&built);
    assert_eq!(receipt.modules[0].instances, 3);
    for engine in [&built.checked.checked.engine, &receipt.engine] {
        let root = engine.logical_root(&KVMap::new());
        for (scope, selected, wrong) in [
            ("", "right", "left"),
            ("open scoped Regional\n", "left", "right"),
        ] {
            let consumer = format!(
                "{scope}def chosen : Carrier := Supply.value\ntheorem correct (P : Token -> Prop) (h : P Token.{selected}) : P chosen := h"
            );
            engine
                .check_source_files(&[consumer.as_bytes()], &KVMap::new(), limits().source)
                .unwrap()
                .into_complete()
                .unwrap();
            let refused = format!(
                "{scope}def chosen : Carrier := Supply.value\ntheorem wrong (P : Token -> Prop) (h : P Token.{wrong}) : P chosen := h"
            );
            assert!(
                engine
                    .check_source_files(&[refused.as_bytes()], &KVMap::new(), limits().source)
                    .is_err()
            );
            assert_eq!(engine.logical_root(&KVMap::new()), root);
        }
    }
    aliases::reference_import(
        &built,
        "prelude\nimport Main\nnoncomputable section\ndef chosen : Carrier := Supply.value\ntheorem correct (P : Token -> Prop) (h : P Token.right) : P chosen := h\nopen scoped Regional\ndef scopedChoice : Carrier := Supply.value\ntheorem scopedCorrect (P : Token -> Prop) (h : P Token.left) : P scopedChoice := h",
        true,
    );
}

#[test]
fn applied_wrapper_exports_use_the_actual_field_and_keep_ordinary_helpers() {
    let source = r#"module
prelude
public section
axiom lcAny : Type
axiom lcErased : Type
inductive Shade where | light | dark
axiom Other : Type
structure Holder (A B : Type) where
  item : A
abbrev Tone := Shade
def sample : Holder Tone Other := Holder.mk Shade.dark
def Shade.light._flat_ctor : Shade := Shade.light
"#;
    let mut built = compiled(&[("Main", source)]);
    let artifact = &mut built.artifacts[0];
    let encoded = artifact
        .compile_ir(executable::executable_ir_limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let ir = executable::decode_executable_ir(&encoded.bytes);
    for helper in ["Holder.item", "Holder.mk._flat_ctor"] {
        assert!(!ir.decls.iter().any(|d| d.name() == &name(helper)));
    }
    for (entry, expected) in [("sample", 1), ("Shade.light._flat_ctor", 0)] {
        assert_eq!(
            executable::execute_native_ir(&ir, &name(entry), &[]),
            fln::ClosedVmValue::Scalar(expected),
        );
    }
}

#[test]
fn multiple_runtime_fields_cannot_be_exported_as_a_single_scalar() {
    let source = r#"prelude
axiom lcAny : Type
axiom lcErased : Type
inductive Shade where | light | dark
structure Pair (A : Type) where
  first : A
  second : A
def pair : Pair Shade := Pair.mk Shade.light Shade.dark
"#;
    let mut built = compiled(&[("Main", source)]);
    let artifact = &mut built.artifacts[0];
    let original = artifact.bytes.clone();
    let mut exhausted = executable::executable_ir_limits();
    exhausted.compiler.max_work = 0;
    let err = artifact.compile_embedded_ir(exhausted).unwrap_err();
    assert_eq!(err.disposition().0, "resource");
    assert_eq!(artifact.bytes, original);
    let err = artifact
        .compile_embedded_ir(executable::executable_ir_limits())
        .unwrap_err();
    assert_eq!(err.disposition().0, "unsupported");
    assert!(err.to_string().contains("source export carrier"), "{err}");
    assert_eq!(artifact.bytes, original);
}

#[test]
fn aliases_can_hide_instance_telescopes_targets_and_dependent_prerequisites() {
    let source = r#"prelude
axiom lcAny : Type
axiom lcErased : Type
universe u
inductive Token where
  | left
  | right
class Answer {A : Type u} (a : A) where
  value : Token
class Result (A : Type u) where
  apply : A -> Token
abbrev Family (A : Type u) := (a : A) -> Answer a
abbrev HaveResult (A : Type u) := Result A
instance tokenAnswer : Family Token := fun a => @Answer.mk Token a Token.right
instance viaAlias {A : Type u} [dict : Family A] : HaveResult A :=
  Result.mk (fun a => @Answer.value A a (dict a))
"#;
    let built = compiled(&[("Main", source)]);
    let rows = metadata(&built.artifacts[0].bytes).instances;
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0].declaration, name("tokenAnswer"));
    assert_eq!(
        rows[0].keys,
        [
            Key::Const(name("Answer"), 2),
            Key::Const(name("Token"), 0),
            Key::Star,
        ]
    );
    assert!(rows[0].synth_order.is_empty());
    assert_eq!(rows[1].declaration, name("viaAlias"));
    assert_eq!(rows[1].keys, [Key::Const(name("Result"), 1), Key::Star]);
    assert_eq!(rows[1].synth_order, [1]);
    let receipt = imported(&built);
    let consumer = "def chosen : Token := Result.apply Token.left\ntheorem selectedRight (P : Token -> Prop) (h : P Token.right) : P chosen := h";
    for engine in [&built.checked.checked.engine, &receipt.engine] {
        let root = engine.logical_root(&KVMap::new());
        engine
            .check_source_files(&[consumer.as_bytes()], &KVMap::new(), limits().source)
            .unwrap()
            .into_complete()
            .unwrap();
        assert!(
            engine
                .check_source_files(
                    &[b"def chosen : Token := Result.apply Token.left\ntheorem wrong (P : Token -> Prop) (h : P Token.left) : P chosen := h"],
                    &KVMap::new(),
                    limits().source,
                )
                .is_err()
        );
        assert_eq!(engine.logical_root(&KVMap::new()), root);
    }
    aliases::reference_import(
        &built,
        &format!("prelude\nimport Main\nnoncomputable section\n{consumer}"),
        true,
    );
}

#[test]
fn an_irreducible_instance_telescope_falls_through_without_corrupting_its_saved_order() {
    let prefix = r#"prelude
inductive Token where
  | left
  | right
class Need where
  value : Token
class Goal where
  value : Token
instance need : Need := Need.mk Token.left
instance (priority := 500) fallback : Goal := Goal.mk Token.right
abbrev Candidate := [n : Need] -> Goal
instance (priority := 2000) hidden : Candidate := fun [n : Need] => Goal.mk Need.value
"#;
    for (change, selected, wrong) in [
        ("", "left", "right"),
        (
            "set_option allowUnsafeReducibility true\nattribute [irreducible] Candidate\n",
            "right",
            "left",
        ),
    ] {
        let source = format!("{prefix}{change}");
        let built = compiled(&[("Main", &source)]);
        let rows = metadata(&built.artifacts[0].bytes).instances;
        let hidden = rows
            .iter()
            .find(|row| row.declaration == name("hidden"))
            .unwrap();
        assert_eq!(hidden.keys, [Key::Const(name("Goal"), 0)]);
        assert_eq!(hidden.synth_order, [0]);
        assert_eq!(hidden.priority, 2000);
        let receipt = imported(&built);
        for engine in [&built.checked.checked.engine, &receipt.engine] {
            let root = engine.logical_root(&KVMap::new());
            let consumer = format!(
                "def chosen : Token := Goal.value\ntheorem correct (P : Token -> Prop) (h : P Token.{selected}) : P chosen := h"
            );
            engine
                .check_source_files(&[consumer.as_bytes()], &KVMap::new(), limits().source)
                .unwrap_or_else(|error| panic!("{change}{consumer}: {error:?}"))
                .into_complete()
                .unwrap();
            let refused = format!(
                "def chosen : Token := Goal.value\ntheorem wrong (P : Token -> Prop) (h : P Token.{wrong}) : P chosen := h"
            );
            assert!(
                engine
                    .check_source_files(&[refused.as_bytes()], &KVMap::new(), limits().source)
                    .is_err(),
                "{change}{refused}"
            );
            assert_eq!(engine.logical_root(&KVMap::new()), root);
            assert!(!engine.environment().contains(&name("chosen")));
        }
    }
}

#[test]
fn path_changing_instance_reregistration_is_an_atomic_capability_refusal() {
    let checked = Engine::builder()
        .build_empty()
        .check_source_files(
            &[CARRIER.strip_prefix("prelude\n").unwrap().as_bytes()],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let engine = checked.engine;
    for (declaration, expected) in [
        (
            "Carrier",
            fln_elab::reducibility::Reducibility::Semireducible,
        ),
        (
            "VisibleCarrier",
            fln_elab::reducibility::Reducibility::Reducible,
        ),
        (
            "before",
            fln_elab::reducibility::Reducibility::InstanceReducible,
        ),
    ] {
        assert_eq!(
            fln_elab::reducibility::known_status(engine.environment(), &name(declaration)).unwrap(),
            Some(expected),
            "{declaration}"
        );
    }
    let root = engine.logical_root(&KVMap::new());
    let error = engine
        .check_source_files(
            &[b"set_option allowUnsafeReducibility true\nattribute [reducible] Carrier\ndef uncommitted : Token := Token.right\nattribute [instance 3000] before"],
            &KVMap::new(),
            limits().source,
        )
        .unwrap_err();
    assert_eq!(error.disposition(), ("capability", false, 5), "{error:?}");
    let fln::SourceCheckError::Command { error, .. } = error else {
        panic!("expected the unsupported registration update")
    };
    assert!(matches!(
        error.as_ref(),
        fln::EngineExecutionError::Frontend(fln::DefinitionFrontendError::Elaborate(
            fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::InstanceRegistry(
                    fln_elab::instances::InstanceRegistryError::UnsupportedIndexUpdate(declaration)
                )
            )
        )) if *declaration == name("before")
    ));
    assert_eq!(engine.logical_root(&KVMap::new()), root);
    assert!(!engine.environment().contains(&name("uncommitted")));
    engine
        .check_source_files(
            &[b"attribute [instance 3000] before\ndef recovered : Carrier := Supply.value\ntheorem correct (P : Token -> Prop) (h : P Token.left) : P recovered := h"],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(engine.logical_root(&KVMap::new()), root);
}

const HIGHER: &str = r#"prelude
inductive Token where
  | left
  | right
class Higher (F : Type -> Type) where
  value : Token
"#;
const HIGHER_INSTANCE: &str = "instance higher : Higher IdentityType := Higher.mk Token.right\n";
const FOLD_IDENTITY: &str = "attribute [irreducible] IdentityType\n";

#[test]
fn lambda_alias_indices_keep_the_registration_time_key_after_import() {
    // The pin indexes an unapplied lambda as Other. If the alias was already
    // irreducible at registration, its constant is the key instead.
    let prefix = format!(
        "{HIGHER}abbrev IdentityType (A : Type) := A\nset_option allowUnsafeReducibility true\n"
    );
    let query = "theorem correct (P : Token -> Prop) (h : P Token.right) : P (Higher.value (F := IdentityType)) := h";
    let unfold = "set_option allowUnsafeReducibility true\nattribute [reducible] IdentityType\n";
    for (suffix, key, registered_folded) in [
        (
            format!("{HIGHER_INSTANCE}{FOLD_IDENTITY}"),
            Key::Other,
            false,
        ),
        (
            format!("{FOLD_IDENTITY}{HIGHER_INSTANCE}"),
            Key::Const(name("IdentityType"), 0),
            true,
        ),
    ] {
        let source = format!("{prefix}{suffix}");
        let built = compiled(&[("Main", &source)]);
        let rows = metadata(&built.artifacts[0].bytes).instances;
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].keys, [Key::Const(name("Higher"), 1), key]);
        let receipt = imported(&built);
        let root = receipt.engine.logical_root(&KVMap::new());
        for (change, folded) in [("", true), (unfold, false)] {
            let consumer = format!("{change}{query}");
            let result = receipt.engine.check_source_files(
                &[consumer.as_bytes()],
                &KVMap::new(),
                limits().source,
            );
            let matches = folded == registered_folded;
            if matches {
                result.unwrap().into_complete().unwrap();
            } else {
                let fln::SourceCheckError::Command { error, .. } = result.unwrap_err() else {
                    panic!("expected a failed instance lookup")
                };
                assert!(matches!(
                    error.lean_diagnostic(),
                    Some(("error(lean.synthInstanceFailed)", message))
                        if message.contains("Higher IdentityType")
                ));
            }
            assert_eq!(receipt.engine.logical_root(&KVMap::new()), root);
            aliases::reference_import(
                &built,
                &format!("prelude\nimport Main\n{consumer}"),
                matches,
            );
        }
    }
}

/// `Init/Grind/Module/Envelope.lean` registers `Std.Associative (· + · : α → α → α)`. The operator
/// is an eta expansion of `HAdd.hAdd`, whose result type is an `outParam` of its class.
const OPERATORS: &str = r#"prelude
axiom lcAny : Type
axiom lcErased : Type
axiom lcVoid : Type
universe u v w
inductive Token where
  | left
  | right
@[reducible] def outParam (A : Sort u) : Sort u := A
class HPlus (A : Type u) (B : Type v) (C : outParam (Type w)) where
  hPlus : A -> B -> C
class Plus (A : Type u) where
  plus : A -> A -> A
instance instHPlus {A : Type u} [Plus A] : HPlus A A A := HPlus.mk Plus.plus
class C (A : Type u) extends Plus A where
  unit : A
class Combines {A : Type u} (op : A -> A -> A) where
  value : Token
inductive Box (A : Type) : Type where
  | box
def pick {A : Type} {x : Box A} (a b : A) : A := a
def apply {A : Type} {f : A -> A} (a b : A) : A := a
"#;

#[test]
fn an_instance_over_an_eta_expanded_operator_is_keyed_and_found_by_the_operator() {
    let source = format!(
        "{OPERATORS}\
         instance summed {{A : Type u}} [C A] : Combines (fun a b : A => HPlus.hPlus a b) := Combines.mk Token.right\n\
         instance added {{A : Type u}} [C A] : Combines (fun a b : A => Plus.plus a b) := Combines.mk Token.left\n\
         instance flipped {{A : Type u}} [C A] : Combines (fun a b : A => HPlus.hPlus b a) := Combines.mk Token.left\n\
         instance picked (x : Box Token) : Combines (fun a b : Token => pick (x := x) a b) := Combines.mk Token.right\n\
         instance applied (f : Token -> Token) : Combines (fun a b : Token => apply (f := f) a b) := Combines.mk Token.left\n"
    );
    let built = compiled(&[("Main", &source)]);
    let rows = metadata(&built.artifacts[0].bytes).instances;
    let of = |text: &str, arity| Key::Const(name(text), arity);
    let star = || Key::Star;
    for (declaration, carrier, operator, order) in [
        (
            "summed",
            star(),
            vec![of("HPlus.hPlus", 4), star(), star(), star(), star()],
            vec![1],
        ),
        (
            "added",
            star(),
            vec![of("Plus.plus", 2), star(), star()],
            vec![1],
        ),
        // Its arguments are exchanged, so this one is not an eta expansion.
        ("flipped", star(), vec![Key::Other], vec![1]),
        // An implicit argument that is not a type is a wildcard.
        (
            "picked",
            of("Token", 0),
            vec![of("pick", 2), of("Token", 0), star()],
            vec![],
        ),
        (
            "applied",
            of("Token", 0),
            vec![of("apply", 2), of("Token", 0), star()],
            vec![],
        ),
    ] {
        let row = rows
            .iter()
            .find(|row| row.declaration == name(declaration))
            .unwrap();
        assert_eq!(
            row.keys,
            [vec![of("Combines", 2), carrier], operator].concat(),
            "{declaration}"
        );
        assert_eq!(row.synth_order, order, "{declaration}");
    }
    if let Some(pin) = aliases::pinned_lean() {
        let root = fln_core::scratch::ScratchRoot::suite("operator-instances").unwrap();
        std::fs::write(root.join("Main.lean"), &source).unwrap();
        let run = std::process::Command::new(pin)
            .current_dir(root.path())
            .args(["-o", "Main.olean", "Main.lean"])
            .output()
            .unwrap();
        assert!(run.status.success(), "{run:?}");
        let reference = metadata(&std::fs::read(root.join("Main.olean")).unwrap()).instances;
        assert_eq!(
            rows, reference,
            "stored instance rows differ from the pin's"
        );
    }
    let receipt = imported(&built);
    for (operator, selected, wrong) in [
        ("(fun a b : A => HPlus.hPlus a b)", "right", "left"),
        ("(HPlus.hPlus : A -> A -> A)", "right", "left"),
        ("(fun a b : A => Plus.plus a b)", "left", "right"),
        ("(fun a b : A => HPlus.hPlus b a)", "left", "right"),
        ("(pick (x := Box.box (A := Token)))", "right", "left"),
        ("(apply (f := fun t : Token => t))", "left", "right"),
    ] {
        for (token, accepted) in [(selected, true), (wrong, false)] {
            let consumer = format!(
                "theorem found (A : Type) [C A] (P : Token -> Prop) (h : P Token.{token}) : P (Combines.value {operator}) := h"
            );
            for engine in [&built.checked.checked.engine, &receipt.engine] {
                let result = engine.check_source_files(
                    &[consumer.as_bytes()],
                    &KVMap::new(),
                    limits().source,
                );
                assert_eq!(
                    result.is_ok_and(|outcome| outcome.into_complete().is_ok()),
                    accepted,
                    "{consumer}"
                );
            }
            aliases::reference_import(
                &built,
                &format!("prelude\nimport Main\n{consumer}"),
                accepted,
            );
        }
    }
}

#[test]
fn a_local_instance_over_an_eta_expanded_operator_is_found_until_its_section_ends() {
    let section = "section\nvariable (A : Type u)\nvariable [C A]\n\
         local instance summed : Combines (fun a b : A => HPlus.hPlus a b) := Combines.mk Token.right\n\
         local instance added : Combines (fun a b : A => Plus.plus a b) := Combines.mk Token.left\n\
         theorem lambda (P : Token -> Prop) (h : P Token.right) : P (Combines.value (fun a b : A => HPlus.hPlus a b)) := h\n\
         theorem folded (P : Token -> Prop) (h : P Token.right) : P (Combines.value (HPlus.hPlus : A -> A -> A)) := h\n\
         theorem other (P : Token -> Prop) (h : P Token.left) : P (Combines.value (fun a b : A => Plus.plus a b)) := h\n\
         end\n";
    let after = "theorem ended (A : Type) [C A] (P : Token -> Prop) (h : P Token.right) : P (Combines.value (fun a b : A => HPlus.hPlus a b)) := h";
    let initial = Engine::builder().build_empty();
    let root = initial.logical_root(&KVMap::new());
    let scratch = fln_core::scratch::ScratchRoot::suite("local-operator-instances").unwrap();
    for (source, accepted) in [
        (format!("{OPERATORS}{section}"), true),
        (format!("{OPERATORS}{section}{after}"), false),
    ] {
        let result = initial.check_source_files(
            &[source.strip_prefix("prelude\n").unwrap().as_bytes()],
            &KVMap::new(),
            limits().source,
        );
        if accepted {
            result.unwrap().into_complete().unwrap();
        } else {
            let fln::SourceCheckError::Command { error, .. } = result.unwrap_err() else {
                panic!("expected a failed instance lookup")
            };
            assert!(
                matches!(
                    error.lean_diagnostic(),
                    Some(("error(lean.synthInstanceFailed)", message))
                        if message.contains("Combines fun a b => HPlus.hPlus a b")
                ),
                "{error:?}"
            );
        }
        assert_eq!(initial.logical_root(&KVMap::new()), root);
        if let Some(pin) = aliases::pinned_lean() {
            std::fs::write(scratch.join("Main.lean"), &source).unwrap();
            let run = std::process::Command::new(pin)
                .current_dir(scratch.path())
                .arg("Main.lean")
                .output()
                .unwrap();
            assert_eq!(run.status.success(), accepted, "{run:?}");
            assert_eq!(
                String::from_utf8_lossy(&run.stdout).contains(
                    "error(lean.synthInstanceFailed): failed to synthesize instance of type class\n  Combines fun a b => HPlus.hPlus a b\n"
                ),
                !accepted,
                "{run:?}"
            );
        }
    }
}

#[test]
fn an_unsupported_alias_index_cannot_be_repaired_by_later_reducibility() {
    let prefix = format!(
        "{HIGHER}opaque Hidden : Type -> Type := fun A => A\nabbrev IdentityType := Hidden\n\
         set_option allowUnsafeReducibility true\n"
    );
    let initial = Engine::builder().build_empty();
    let root = initial.logical_root(&KVMap::new());
    // The unfolded head is opaque, outside the indexer's supported fragment.
    // A later folded shape cannot rewrite the unsupported registration.
    let unsupported = format!("{prefix}{HIGHER_INSTANCE}{FOLD_IDENTITY}");
    initial
        .check_source_files(
            &[unsupported.strip_prefix("prelude\n").unwrap().as_bytes()],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let error = build(
        &initial,
        &[("Main", &unsupported)],
        OleanWriteBudget::default(),
    )
    .unwrap_err();
    assert!(matches!(
        error,
        SourceModuleBuildError::Check(SourceModuleCheckError::Extension { extension, .. })
            if extension == name("FrankenLean.sourceInstances.v1")
    ));
    assert_eq!(initial.logical_root(&KVMap::new()), root);
    let supported = format!("{prefix}{FOLD_IDENTITY}{HIGHER_INSTANCE}");
    let built = compiled(&[("Main", &supported)]);
    let rows = metadata(&built.artifacts[0].bytes).instances;
    assert_eq!(rows.len(), 1);
    assert_eq!(
        rows[0].keys,
        [
            Key::Const(name("Higher"), 1),
            Key::Const(name("IdentityType"), 0),
        ]
    );
    let receipt = imported(&built);
    receipt
        .engine
        .check_source_files(
            &[b"def chosen : Token := Higher.value (F := IdentityType)\ntheorem correct (P : Token -> Prop) (h : P Token.right) : P chosen := h"],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();
}
