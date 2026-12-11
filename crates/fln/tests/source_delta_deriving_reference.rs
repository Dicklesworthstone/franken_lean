//! Exact pinned-Lean differential for bare multiparameter delta deriving.
//! The source, oracle output and errors remain in the printed temporary directory.
#![forbid(unsafe_code)]

use fln::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name, SourceCheckLimits,
    VmExit,
};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}

fn reference() -> Option<PathBuf> {
    let configured = std::env::var_os("FLN_REFERENCE_LEAN")
        .map(PathBuf::from)
        .or_else(|| {
            let library = PathBuf::from(std::env::var_os("FLN_REFERENCE_LIB")?);
            Some(library.parent()?.parent()?.join("bin/lean"))
        });
    let Some(reference) = configured else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference is required; set FLN_REFERENCE_LEAN or FLN_REFERENCE_LIB"
        );
        eprintln!("SKIP: no pinned Reference configured for multiparameter delta deriving");
        return None;
    };
    assert!(
        reference.is_file(),
        "configured Reference is absent: {reference:?}"
    );
    let reference = reference.canonicalize().expect("absolute Reference path");
    let identity = Command::new(&reference)
        .args(["--threads=1", "--githash"])
        .output()
        .expect("run pinned Reference identity");
    assert!(identity.status.success(), "{identity:?}");
    let expected = include_str!("../../../SUITE.lock")
        .lines()
        .find(|line| line.starts_with("reference "))
        .and_then(|line| {
            line.split_whitespace()
                .find_map(|part| part.strip_prefix("commit="))
        })
        .expect("SUITE.lock Reference commit");
    assert_eq!(
        String::from_utf8_lossy(&identity.stdout).trim(),
        expected,
        "the differential must use the exact pinned Reference"
    );
    Some(reference)
}

fn oracle(reference: &Path, directory: &Path, label: &str, source: &str) -> Output {
    let path = directory.join(format!("{label}.lean"));
    std::fs::write(&path, source).expect("retain exact source");
    let output = Command::new(reference)
        .arg("--threads=1")
        .arg(&path)
        .current_dir(directory)
        .output()
        .expect("run pinned Reference source");
    std::fs::write(directory.join(format!("{label}.stdout")), &output.stdout).unwrap();
    std::fs::write(directory.join(format!("{label}.stderr")), &output.stderr).unwrap();
    std::fs::write(
        directory.join(format!("{label}.status")),
        output.status.to_string(),
    )
    .unwrap();
    output
}

const DECLARATIONS: &str = r#"
namespace FirstSlot
class Pair (A B : Type) where
  value : Nat
instance (B : Type) : Pair Nat B := ⟨11⟩
instance (A : Type) : Pair A Nat := ⟨22⟩
def Alias := Nat deriving Pair
theorem selected (B : Type) :
  @Pair.value Alias B (inferInstance : Pair Alias B) = 11 := rfl
end FirstSlot

namespace LaterSlot
class Pair (A B : Type) where
  value : Nat
instance (A : Type) : Pair A Nat := ⟨22⟩
def Alias := Nat deriving Pair
theorem selected (A : Type) :
  @Pair.value A Alias (inferInstance : Pair A Alias) = 22 := rfl
end LaterSlot

namespace DependentSlot
class C (A : Sort u) (a : A) where
  value : Nat
instance : C Type Prop := ⟨31⟩
def Alias := Prop deriving C
theorem selected : @C.value Type Alias (inferInstance : C Type Alias) = 31 := rfl
end DependentSlot

namespace OutputSlot
class C (A : outParam Type) (B : Type) where
  value : Nat
instance : C Bool Nat := ⟨41⟩
def Alias := Nat deriving C
theorem selected : @C.value Bool Alias (inferInstance : C Bool Alias) = 41 := rfl
end OutputSlot

namespace Numbers
class Indexed (number : Nat) (A : Type) where
  value : Nat
instance (number : Nat) : Indexed number Nat := ⟨number⟩
def Alias := Nat deriving Indexed, OfNat, HAdd
theorem indexed (number : Nat) :
  @Indexed.value number Alias (inferInstance : Indexed number Alias) = number := rfl
theorem numeral (number : Nat) :
  @OfNat.ofNat Alias number (inferInstance : OfNat Alias number) = number := rfl
theorem addition :
  @HAdd.hAdd Alias Nat Nat (inferInstance : HAdd Alias Nat Nat) (4 : Nat) 5 = 9 := rfl
end Numbers

namespace GenericUniverse
universe u
class Pair (A : Type) (B : Type u) where
  value : Nat
instance generic (B : Type u) : Pair Nat B := ⟨71⟩
def Alias := Nat deriving Pair
theorem selected (B : Type u) :
  @Pair.value Alias B (inferInstance : Pair Alias B) = 71 := rfl
end GenericUniverse

namespace DefaultChoice
class Pair (A B : Type) where
  value : Nat
instance generic (B : Type) : Pair Nat B := ⟨71⟩
@[default_instance] instance chosen : Pair Nat Nat := ⟨73⟩
def Alias := Nat deriving Pair
theorem selected :
  @Pair.value Alias Nat (inferInstance : Pair Alias Nat) = 73 := rfl
end DefaultChoice

namespace GenericHigh
class Pair (A B : Type) where
  value : Nat
instance (priority := 2000) generic (B : Type) : Pair Nat B := ⟨74⟩
@[default_instance] instance chosen : Pair Nat Nat := ⟨73⟩
def Alias := Nat deriving Pair
theorem selected (B : Type) :
  @Pair.value Alias B (inferInstance : Pair Alias B) = 74 := rfl
end GenericHigh

namespace GenericDefault
class Pair (A B : Type) where
  value : Nat
@[default_instance] instance generic (B : Type) : Pair Nat B := ⟨86⟩
instance concrete : Pair Nat Nat := ⟨73⟩
def Alias := Nat deriving Pair
theorem selected (B : Type) :
  @Pair.value Alias B (inferInstance : Pair Alias B) = 86 := rfl
end GenericDefault

namespace ImplicitMixin
def FamilyBase (_n : Nat) : Type := Nat
class C {A : Type} [Inhabited A] (F : A → Type) where
  value : Nat
instance : C FamilyBase := ⟨52⟩
def Alias := FamilyBase deriving C
theorem selected :
  @C.value Nat (inferInstance : Inhabited Nat) Alias (inferInstance : C Alias) = 52 := rfl
end ImplicitMixin

namespace InferredInput
class Choice (A : outParam Type) (B : Type) where
  value : Nat
instance : Choice Bool Nat := ⟨84⟩
class Needs (A : Type) [Choice A Nat] (B : Type) where
  value : Nat
instance : Needs Bool Nat := ⟨85⟩
def Alias := Nat deriving Needs
theorem selected :
  @Needs.value Bool (inferInstance : Choice Bool Nat) Alias (inferInstance : Needs Bool Alias) = 85 := rfl
end InferredInput

namespace GenericSemi
class Indexed (A : semiOutParam Type) (value : A) (B : Type) where
  serial : Nat
instance (A : Type) (value : A) : Indexed A value Bool := ⟨83⟩
def Alias := Bool deriving Indexed
theorem selected (A : Type) (value : A) :
  @Indexed.serial A value Alias (inferInstance : Indexed A value Alias) = 83 := rfl
end GenericSemi

namespace Abbreviation
class Twin (A B : Type) where
  value : Nat
instance : Twin Nat Nat := ⟨72⟩
abbrev Duplicate (A : Type) := Twin A A
def Alias := Nat deriving Duplicate
theorem selected :
  @Twin.value Alias Alias (inferInstance : Twin Alias Alias) = 72 := rfl
end Abbreviation

namespace CompatibleMixin
class Parent (A : Type) where
  tag : Nat
instance parentNat : Parent Nat := ⟨61⟩
class Child (A : Type) [Parent A] where
  value : Nat
instance : Child Nat := ⟨62⟩
def Alias := Nat
instance parentAlias : Parent Alias := ⟨61⟩
deriving instance Child for Alias
theorem selected :
  @Child.value Alias parentAlias (inferInstance : Child Alias) = 62 := rfl
end CompatibleMixin
"#;

const EVALUATIONS: &str = r#"
#eval @FirstSlot.Pair.value FirstSlot.Alias Bool (inferInstance : FirstSlot.Pair FirstSlot.Alias Bool)
#eval @LaterSlot.Pair.value Bool LaterSlot.Alias (inferInstance : LaterSlot.Pair Bool LaterSlot.Alias)
#eval @DependentSlot.C.value Type DependentSlot.Alias (inferInstance : DependentSlot.C Type DependentSlot.Alias)
#eval @OutputSlot.C.value Bool OutputSlot.Alias (inferInstance : OutputSlot.C Bool OutputSlot.Alias)
#eval @Numbers.Indexed.value 28 Numbers.Alias (inferInstance : Numbers.Indexed 28 Numbers.Alias)
#eval @OfNat.ofNat Numbers.Alias 37 (inferInstance : OfNat Numbers.Alias 37)
#eval @HAdd.hAdd Numbers.Alias Nat Nat (inferInstance : HAdd Numbers.Alias Nat Nat) (4 : Nat) 5
#eval @GenericUniverse.Pair.value GenericUniverse.Alias Bool (inferInstance : GenericUniverse.Pair GenericUniverse.Alias Bool)
#eval @DefaultChoice.Pair.value DefaultChoice.Alias Nat (inferInstance : DefaultChoice.Pair DefaultChoice.Alias Nat)
#eval @GenericHigh.Pair.value GenericHigh.Alias Bool (inferInstance : GenericHigh.Pair GenericHigh.Alias Bool)
#eval @GenericDefault.Pair.value GenericDefault.Alias Bool (inferInstance : GenericDefault.Pair GenericDefault.Alias Bool)
#eval @ImplicitMixin.C.value Nat (inferInstance : Inhabited Nat) ImplicitMixin.Alias (inferInstance : ImplicitMixin.C ImplicitMixin.Alias)
#eval @InferredInput.Needs.value Bool (inferInstance : InferredInput.Choice Bool Nat) InferredInput.Alias (inferInstance : InferredInput.Needs Bool InferredInput.Alias)
#eval @GenericSemi.Indexed.serial Nat 19 GenericSemi.Alias (inferInstance : GenericSemi.Indexed Nat 19 GenericSemi.Alias)
#eval @Abbreviation.Twin.value Abbreviation.Alias Abbreviation.Alias (inferInstance : Abbreviation.Twin Abbreviation.Alias Abbreviation.Alias)
#eval @CompatibleMixin.Child.value CompatibleMixin.Alias CompatibleMixin.parentAlias (inferInstance : CompatibleMixin.Child CompatibleMixin.Alias)
"#;

const EXPECTED: &str = "11\n22\n31\n41\n28\n37\n9\n71\n73\n74\n86\n52\n85\n83\n72\n62\n";

const CONCRETE_INPUT: &str = r#"
class Binary (A B : Type) where
  value : Nat
instance : Binary Nat Nat := ⟨1⟩
def Alias := Nat
"#;

const CONCRETE_BEFORE_GENERIC: &str = r#"
class Binary (A B : Type) where
  value : Nat
instance (B : Type) : Binary Nat B := ⟨1⟩
instance : Binary Nat Nat := ⟨2⟩
def Alias := Nat
"#;

const DEPENDENT_SEMI: &str = r#"
class Indexed (A : semiOutParam Type) (value : A) (B : Type) where
  serial : Nat
instance (value : Nat) : Indexed Nat value Bool := ⟨value⟩
def Alias := Bool
"#;

const INCOMPATIBLE_MIXIN: &str = r#"
class Parent (A : Type) where
  tag : Nat
instance : Parent Nat := ⟨61⟩
class Child (A : Type) [Parent A] where
  value : Nat
instance : Child Nat := ⟨62⟩
def Alias := Nat
instance : Parent Alias := ⟨63⟩
"#;

#[test]
fn multiparameter_delta_deriving_matches_the_exact_pin_and_replayed_bytecode() {
    let Some(reference) = reference() else {
        return;
    };
    let root = std::env::var_os("FLN_IR_REFERENCE_ARTIFACTS")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let directory = root.join(format!(
        "fln-delta-multiparam-reference-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&directory).unwrap();
    eprintln!("retained multiparameter delta differential: {directory:?}");
    let base = Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap();

    let source = format!("{DECLARATIONS}\n{EVALUATIONS}");
    let expected = oracle(&reference, &directory, "accepted", &source);
    assert!(expected.status.success(), "{directory:?}\n{expected:?}");
    assert_eq!(expected.stdout, EXPECTED.as_bytes(), "{directory:?}");
    let checked = base
        .check_source_files(
            &[DECLARATIONS.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap_or_else(|error| panic!("{directory:?}: {error:?}"))
        .into_complete()
        .expect("the complete declarations must pass both checkers");
    assert!(
        checked
            .engine
            .environment()
            .contains(&Name::from_components(["GenericSemi", "selected"]))
    );

    let executed = base
        .execute_source_definitions(
            &[source.as_bytes()],
            &KVMap::new(),
            EngineExecutionLimits::new(limits().kernel),
        )
        .unwrap_or_else(|error| panic!("{directory:?}: {error:?}"))
        .into_complete()
        .expect("the complete source must execute");
    let mut native = String::new();
    let mut replayed = String::new();
    for execution in &executed.executions {
        let VmExit::Returned(value) = &execution.exit else {
            panic!("{directory:?}: native execution did not return");
        };
        native.push_str(
            &fln_vm::interpreter::nat_decimal(&value.value)
                .expect("the observed derived method returns Nat"),
        );
        native.push('\n');
        let replay =
            fln::execute_flbc_artifact(&execution.flbc_artifact, &KVMap::new(), Default::default())
                .unwrap()
                .into_complete()
                .expect("persisted bytecode must replay completely");
        let VmExit::Returned(value) = replay else {
            panic!("{directory:?}: replay did not return");
        };
        replayed.push_str(
            &fln_vm::interpreter::nat_decimal(&value.value)
                .expect("the replayed derived method returns Nat"),
        );
        replayed.push('\n');
    }
    std::fs::write(directory.join("accepted.native"), &native).unwrap();
    std::fs::write(directory.join("accepted.replayed"), &replayed).unwrap();
    assert_eq!(native.as_bytes(), expected.stdout, "{directory:?}");
    assert_eq!(replayed, native, "{directory:?}");

    for (label, prefix, command, refusal) in [
        (
            "concrete-input",
            CONCRETE_INPUT,
            "deriving instance Binary for Alias\n",
            "InstanceSynthesisRequired",
        ),
        (
            "concrete-before-generic",
            CONCRETE_BEFORE_GENERIC,
            "deriving instance Binary for Alias\n",
            "InstanceSynthesisRequired",
        ),
        (
            "dependent-semi",
            DEPENDENT_SEMI,
            "deriving instance Indexed for Alias\n",
            "InstanceSynthesisRequired",
        ),
        (
            "incompatible-mixin",
            INCOMPATIBLE_MIXIN,
            "deriving instance Child for Alias\n",
            "InstanceDiamond",
        ),
    ] {
        let prefix_output = oracle(&reference, &directory, &format!("{label}-prefix"), prefix);
        assert!(prefix_output.status.success(), "{label}: {prefix_output:?}");
        let prepared = base
            .check_source_files(
                &[prefix.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .unwrap_or_else(|error| panic!("{label} prefix: {error:?}"))
            .into_complete()
            .expect("the refusal prefix must pass both checkers");
        let refused = oracle(
            &reference,
            &directory,
            label,
            &format!("{prefix}\n{command}"),
        );
        assert_eq!(refused.status.code(), Some(1), "{label}: {refused:?}");
        let error = prepared
            .engine
            .check_source_files(
                &[command.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .expect_err("a typed resource nonanswer is not a semantic refusal");
        let error = format!("{error:?}");
        std::fs::write(directory.join(format!("{label}.native")), &error).unwrap();
        assert!(error.contains(refusal), "{label}: {error}");
    }
}
