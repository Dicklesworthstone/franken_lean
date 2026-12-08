//! Supplied delta-deriving class arguments against the exact pinned compiler.
//! Successful declarations pass both checkers, execute natively, and replay FLBC.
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
            "the pinned Reference is required for supplied-class delta deriving"
        );
        eprintln!("SKIP: supplied-class delta deriving requires FLN_REFERENCE_LEAN");
        return None;
    };
    let reference = reference
        .canonicalize()
        .expect("the configured Reference exists");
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
    assert_eq!(String::from_utf8_lossy(&identity.stdout).trim(), expected);
    Some(reference)
}

fn oracle(reference: &Path, directory: &Path, label: &str, source: &str) -> Output {
    let path = directory.join(format!("{label}.lean"));
    std::fs::write(&path, source).expect("retain exact oracle source");
    let output = Command::new(reference)
        .args(["--threads=1", "-Dlinter.unusedVariables=false"])
        .arg(path)
        .current_dir(directory)
        .output()
        .expect("run exact pinned Reference source");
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
namespace SuffixNumeral
def Alias := Nat deriving OfNat _ 7
theorem selected : @OfNat.ofNat Alias 7 (inferInstance : OfNat Alias 7) = 7 := rfl
end SuffixNumeral

namespace StandaloneNumeral
def Alias := Nat
deriving instance OfNat _ 11 for Alias
theorem selected : @OfNat.ofNat Alias 11 (inferInstance : OfNat Alias 11) = 11 := rfl
end StandaloneNumeral

namespace LeftInput
def Alias := Nat
deriving instance HAdd _ Nat for Alias
theorem selected :
  @HAdd.hAdd Alias Nat Nat (inferInstance : HAdd Alias Nat Nat) (4 : Nat) 5 = 9 := rfl
end LeftInput

namespace RightInput
def Alias := Nat deriving HAdd Nat
theorem selected :
  @HAdd.hAdd Nat Alias Nat (inferInstance : HAdd Nat Alias Nat) 6 (7 : Nat) = 13 := rfl
end RightInput

namespace SuppliedOutput
def Alias := Nat
deriving instance HAdd Nat _ Alias for Alias
theorem selected :
  @HAdd.hAdd Nat Alias Alias (inferInstance : HAdd Nat Alias Alias) 8 (9 : Nat) = (17 : Nat) := rfl
end SuppliedOutput

namespace FixedIndex
class Indexed (number : Nat) (A : Type) where
  value : Nat
instance (number : Nat) : Indexed number Nat := ⟨number + 10⟩
def Alias := Nat deriving Indexed 5
theorem selected : @Indexed.value 5 Alias (inferInstance : Indexed 5 Alias) = 15 := rfl
end FixedIndex

namespace ResidualInput
class Triple (A B C : Type) where
  value : Nat
instance (C : Type) : Triple Bool Nat C := ⟨79⟩
def Alias := Nat deriving Triple Bool
theorem selected (C : Type) :
  @Triple.value Bool Alias C (inferInstance : Triple Bool Alias C) = 79 := rfl
end ResidualInput

namespace NestedInput
def Family (A : Type) := A
class Pick (A B : Type) where
  value : Nat
instance : Pick (Family Nat) Nat := ⟨69⟩
def Alias := Nat deriving Pick (Family Nat)
theorem selected :
  @Pick.value (Family Nat) Alias (inferInstance : Pick (Family Nat) Alias) = 69 := rfl
end NestedInput

namespace Parenthesized
def Alias := Nat
deriving instance (HAdd _ (Nat)) for Alias
theorem selected :
  @HAdd.hAdd Alias Nat Nat (inferInstance : HAdd Alias Nat Nat) (11 : Nat) 12 = 23 := rfl
end Parenthesized

namespace GlobalName
def Number := Nat
class Pick (A B : Type) where
  value : Nat
instance : Pick Number Nat := ⟨66⟩
def Alias (Number : Type) := Nat deriving Pick _root_.GlobalName.Number
theorem selected (A : Type) :
  @Pick.value Number (Alias A) (inferInstance : Pick Number (Alias A)) = 66 := rfl
end GlobalName

namespace SignatureBinder
class Pick (A B : Type) where
  value : Nat
instance (A : Type) : Pick A Nat := ⟨87⟩
def Alias (A : Type) := Nat deriving Pick A
theorem selected (A : Type) :
  @Pick.value A (Alias A) (inferInstance : Pick A (Alias A)) = 87 := rfl
end SignatureBinder

namespace StandaloneGlobal
def Number := Nat
class Pick (A B : Type) where
  value : Nat
instance : Pick Number Nat := ⟨88⟩
def Alias (Number : Type) := Nat
deriving instance Pick Number for Alias
theorem selected (A : Type) :
  @Pick.value Number (Alias A) (inferInstance : Pick Number (Alias A)) = 88 := rfl
end StandaloneGlobal

namespace LambdaBinder
class Pick (A B : Type) where
  value : Nat
instance (A : Type) : Pick A Nat := ⟨89⟩
def Alias := fun (A : Type) => Nat deriving Pick A
theorem selected (A : Type) :
  @Pick.value A (Alias A) (inferInstance : Pick A (Alias A)) = 89 := rfl
end LambdaBinder

namespace AppliedAbbreviation
class Pair (A B : Type) where
  value : Nat
instance : Pair Nat Bool := ⟨81⟩
abbrev Fixed (B : Type) := Pair Nat B
def Alias := Bool deriving Fixed _
theorem selected : @Pair.value Nat Alias instFixedAlias = 81 := rfl
end AppliedAbbreviation
"#;

const EVALUATIONS: &str = r#"
#eval @OfNat.ofNat SuffixNumeral.Alias 7 (inferInstance : OfNat SuffixNumeral.Alias 7)
#eval @OfNat.ofNat StandaloneNumeral.Alias 11 (inferInstance : OfNat StandaloneNumeral.Alias 11)
#eval @HAdd.hAdd LeftInput.Alias Nat Nat (inferInstance : HAdd LeftInput.Alias Nat Nat) (4 : Nat) 5
#eval @HAdd.hAdd Nat RightInput.Alias Nat (inferInstance : HAdd Nat RightInput.Alias Nat) 6 (7 : Nat)
#eval @HAdd.hAdd Nat SuppliedOutput.Alias SuppliedOutput.Alias (inferInstance : HAdd Nat SuppliedOutput.Alias SuppliedOutput.Alias) 8 (9 : Nat)
#eval @FixedIndex.Indexed.value 5 FixedIndex.Alias (inferInstance : FixedIndex.Indexed 5 FixedIndex.Alias)
#eval @ResidualInput.Triple.value Bool ResidualInput.Alias Nat (inferInstance : ResidualInput.Triple Bool ResidualInput.Alias Nat)
#eval @ResidualInput.Triple.value Bool ResidualInput.Alias Bool (inferInstance : ResidualInput.Triple Bool ResidualInput.Alias Bool)
#eval @NestedInput.Pick.value (NestedInput.Family Nat) NestedInput.Alias (inferInstance : NestedInput.Pick (NestedInput.Family Nat) NestedInput.Alias)
#eval @HAdd.hAdd Parenthesized.Alias Nat Nat (inferInstance : HAdd Parenthesized.Alias Nat Nat) (11 : Nat) 12
#eval @GlobalName.Pick.value GlobalName.Number (GlobalName.Alias Bool) (inferInstance : GlobalName.Pick GlobalName.Number (GlobalName.Alias Bool))
#eval @SignatureBinder.Pick.value Bool (SignatureBinder.Alias Bool) (inferInstance : SignatureBinder.Pick Bool (SignatureBinder.Alias Bool))
#eval @StandaloneGlobal.Pick.value StandaloneGlobal.Number (StandaloneGlobal.Alias Bool) (inferInstance : StandaloneGlobal.Pick StandaloneGlobal.Number (StandaloneGlobal.Alias Bool))
#eval @LambdaBinder.Pick.value Bool (LambdaBinder.Alias Bool) (inferInstance : LambdaBinder.Pick Bool (LambdaBinder.Alias Bool))
#eval @AppliedAbbreviation.Pair.value Nat AppliedAbbreviation.Alias AppliedAbbreviation.instFixedAlias
"#;

const EXPECTED: &str = "7\n11\n9\n13\n17\n15\n79\n79\n69\n23\n66\n87\n88\n89\n81\n";

const FULLY_SUPPLIED: &str = r#"
class Mark (A : Type) where
  value : Nat
instance : Mark Nat := ⟨1⟩
def Alias := Nat
"#;

const BINDER_SCOPE: &str = r#"
class Indexed (number : Nat) (A : Type) where
  value : Nat
instance (number : Nat) : Indexed number Nat := ⟨number⟩
def Alias (number : Nat) := Nat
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

const CLOSURES: &str = r#"
namespace SectionCarrier
class Pick (A B : Type) where
  value : Nat
instance (A : Type) : Pick A Nat := ⟨73⟩
def Alias := Nat
section
variable (A : Type) (unused : Nat)
deriving instance Pick A for Alias
end
theorem selected (A : Type) : @Pick.value A Alias (inferInstance : Pick A Alias) = 73 := rfl
def result : Nat := @Pick.value Bool Alias (inferInstance : Pick Bool Alias)
end SectionCarrier

namespace SectionDictionary
class Token where
  value : Nat
instance : Token := ⟨75⟩
class Pick (A B : Type) where
  value : Nat
instance [Token] : Pick Bool Nat := ⟨Token.value⟩
def Alias := Nat
section
variable [Token] (unused : Nat)
deriving instance Pick Bool for Alias
end
theorem selected [Token] : @Pick.value Bool Alias (inferInstance : Pick Bool Alias) = Token.value := rfl
def result : Nat := @Pick.value Bool Alias (@instPickBoolAliasOfToken ⟨83⟩)
end SectionDictionary

namespace ForallDictionary
class Token where
  value : Nat
class Unused where
  value : Nat
class Pick (A B : Type) where
  value : Nat
instance [Token] : Pick Bool Nat := ⟨Token.value⟩
def Alias := Nat
deriving instance (∀ [Token] [Unused] (unused : Nat), Pick Bool _) for Alias
theorem selected [Token] : @Pick.value Bool Alias (inferInstance : Pick Bool Alias) = Token.value := rfl
def result : Nat := @Pick.value Bool Alias (@instPickBoolAliasOfToken ⟨89⟩)
end ForallDictionary

namespace DependentSection
class Indexed (A : Type) (value : A) (B : Type) where
  number : Nat
instance (A : Type) (value : A) : Indexed A value Nat := ⟨97⟩
def Alias := Nat
section
variable (A : Type) (value : A) (unused : Nat)
deriving instance Indexed A value for Alias
end
theorem selected (A : Type) (value : A) :
    @Indexed.number A value Alias (inferInstance : Indexed A value Alias) = 97 := rfl
def result : Nat := @Indexed.number Nat 5 Alias (inferInstance : Indexed Nat 5 Alias)
end DependentSection

namespace DependentForall
class Indexed (A : Type) (value : A) (B : Type) where
  number : Nat
instance (A : Type) (value : A) : Indexed A value Nat := ⟨99⟩
def Alias := Nat
deriving instance (∀ {A : Type} (value : A) (unused : Nat), Indexed A value _) for Alias
theorem selected (A : Type) (value : A) :
    @Indexed.number A value Alias (inferInstance : Indexed A value Alias) = 99 := rfl
def result : Nat := @Indexed.number Nat 5 Alias (inferInstance : Indexed Nat 5 Alias)
end DependentForall

namespace ClosureUniverses
universe u v
class Pick (A : Type u) (B : Type v) where
  value : Nat
instance (A : Type u) : Pick A Nat := ⟨101⟩
def Alias (B : Type v) := Nat
section
variable (A : Type u)
deriving instance Pick A for Alias
end
theorem selected (A : Type u) (B : Type v) :
    @Pick.value A (Alias B) (inferInstance : Pick A (Alias B)) = 101 := rfl
def result : Nat := @Pick.value Type (Alias Bool) (inferInstance : Pick Type (Alias Bool))
def reverse : Nat := @Pick.value Nat (Alias Type) (inferInstance : Pick Nat (Alias Type))
end ClosureUniverses

namespace ProviderDependency
class Token (A : outParam Type) where
  value : Nat
class Pick (B : Type) where
  value : Nat
instance (A : Type) [Token A] : Pick Nat := ⟨Token.value (A := A)⟩
def Alias := Nat
section
variable (A : Type) [Token A]
deriving instance Pick for Alias
end
def result : Nat := @Pick.value Alias (@instPickAliasOfToken Bool ⟨103⟩)
end ProviderDependency

namespace SuffixHypothesis
class Token where
  value : Nat
class Pick (A : Type) where
  value : Nat
instance [Token] : Pick Nat := ⟨Token.value⟩
def Alias := Nat deriving (∀ [Token], Pick _)
def result : Nat := @Pick.value Alias (@instPickAliasOfToken ⟨107⟩)
end SuffixHypothesis

namespace QualifiedSection
def Number := Nat
class Pick (A B : Type) where
  value : Nat
instance : Pick Number Nat := ⟨109⟩
def Alias := Nat
section
variable (Number : Type)
deriving instance Pick _root_.QualifiedSection.Number for Alias
end
def result : Nat := @Pick.value Number Alias (inferInstance : Pick Number Alias)
end QualifiedSection

namespace LocalHeadExpression
class Pick (A B : Type) where
  value : Nat
instance (A : Type) : Pick A Nat := ⟨113⟩
def Alias := Nat
section
variable (A : Type)
deriving instance (let family := Pick A; family _) for Alias
end
def result : Nat := @Pick.value Bool Alias (inferInstance : Pick Bool Alias)
end LocalHeadExpression

namespace ExplicitUniverses
universe u v
class Pick (A : Type u) (B : Type v) where
  value : Nat
instance (A : Type u) : Pick A Nat := ⟨117⟩
def Alias (B : Type u) := Nat
section
variable (A : Type v)
deriving instance Pick A for Alias
end
def result : Nat := @Pick.value Type (Alias Bool) (instPickAlias.{1, 0} Type Bool)
theorem selected : result = 117 := rfl
end ExplicitUniverses
"#;

const CLOSURE_EVALUATIONS: &str = r#"
#eval SectionCarrier.result
#eval SectionDictionary.result
#eval ForallDictionary.result
#eval DependentSection.result
#eval DependentForall.result
#eval ClosureUniverses.result
#eval ClosureUniverses.reverse
#eval ProviderDependency.result
#eval SuffixHypothesis.result
#eval QualifiedSection.result
#eval LocalHeadExpression.result
#eval ExplicitUniverses.result
"#;

const CLOSURE_PROVIDER: &str = r#"
class Token where
  value : Nat
class Pick (A B : Type) where
  value : Nat
instance [Token] : Pick Bool Nat := ⟨Token.value⟩
def Alias := Nat
"#;

#[test]
fn section_and_forall_closures_match_the_pin_and_replayed_bytecode() {
    let Some(reference) = reference() else {
        return;
    };
    let root = std::env::var_os("FLN_IR_REFERENCE_ARTIFACTS")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let directory = root.join(format!(
        "fln-delta-closures-reference-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&directory).unwrap();
    eprintln!("retained section/forall delta differential: {directory:?}");
    let source = format!("{CLOSURES}\n{CLOSURE_EVALUATIONS}");
    let expected = oracle(&reference, &directory, "accepted", &source);
    assert!(expected.status.success(), "{directory:?}: {expected:?}");
    assert_eq!(
        expected.stdout,
        b"73\n83\n89\n97\n99\n101\n101\n103\n107\n109\n113\n117\n"
    );
    let base = Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let checked = base
        .check_source_files(
            &[CLOSURES.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap_or_else(|error| panic!("{directory:?}: {error:?}"))
        .into_complete()
        .expect("complete dependent closures must pass both checkers");
    let executed = checked
        .engine
        .execute_source_definitions(
            &[CLOSURE_EVALUATIONS.as_bytes()],
            &KVMap::new(),
            EngineExecutionLimits::new(limits().kernel),
        )
        .unwrap_or_else(|error| panic!("{directory:?}: {error:?}"))
        .into_complete()
        .expect("all closed dictionaries must execute");
    let mut native = String::new();
    let mut replayed = String::new();
    for execution in &executed.executions {
        let VmExit::Returned(value) = &execution.exit else {
            panic!("{directory:?}: native execution did not return");
        };
        native.push_str(&fln_vm::interpreter::nat_decimal(&value.value).expect("Nat result"));
        native.push('\n');
        let replay =
            fln::execute_flbc_artifact(&execution.flbc_artifact, &KVMap::new(), Default::default())
                .unwrap()
                .into_complete()
                .expect("dependent closure bytecode must replay");
        let VmExit::Returned(value) = replay else {
            panic!("{directory:?}: replay did not return");
        };
        replayed.push_str(&fln_vm::interpreter::nat_decimal(&value.value).expect("replayed Nat"));
        replayed.push('\n');
    }
    std::fs::write(directory.join("accepted.native"), &native).unwrap();
    std::fs::write(directory.join("accepted.replayed"), &replayed).unwrap();
    assert_eq!(native.as_bytes(), expected.stdout, "{directory:?}");
    assert_eq!(replayed, native, "{directory:?}");

    for (label, prefix, command, diagnostic) in [
        (
            "uninferable-value-capture",
            CLOSURE_PROVIDER,
            "section\nvariable (provider : Token)\nderiving instance Pick Bool for Alias\nend\n",
            "UninferableParameter",
        ),
        (
            "suffix-does-not-capture-ambient-instance",
            CLOSURE_PROVIDER,
            "section\nvariable [Token]\ndef Bad := Nat deriving Pick Bool\nend\n",
            "InstanceSynthesisRequired",
        ),
        (
            "late-handler-rolls-back-closure",
            CLOSURE_PROVIDER,
            "deriving instance (∀ [Token], Pick Bool _), Pick Bool Nat for Alias\n",
            "UnsupportedHandler",
        ),
        (
            "section-head-cannot-select-global",
            "class Pick (A B : Type) where\n  value : Nat\ninstance (A : Type) : Pick A Nat := ⟨1⟩\ndef Alias := Nat\n",
            "section\nvariable (Pick : Type → Type)\nderiving instance Pick _ for Alias\nend\n",
            "registered class application",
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
            .expect("every negative control starts with valid checked declarations");
        let refused = oracle(
            &reference,
            &directory,
            label,
            &format!("{prefix}\n{command}"),
        );
        assert_eq!(refused.status.code(), Some(1), "{label}: {refused:?}");
        let root = prepared.engine.logical_root(&KVMap::new());
        let error = prepared
            .engine
            .check_source_files(
                &[command.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .expect_err("resource exhaustion cannot substitute for the semantic refusal");
        let error = format!("{error:?}");
        std::fs::write(directory.join(format!("{label}.native")), &error).unwrap();
        assert!(error.contains(diagnostic), "{label}: {error}");
        assert_eq!(prepared.engine.logical_root(&KVMap::new()), root);
        assert!(
            !prepared
                .engine
                .environment()
                .contains(&Name::from_components(["instPickBoolAliasOfToken"]))
        );
    }
}

#[test]
fn supplied_class_arguments_match_the_exact_pin_and_replayed_bytecode() {
    let Some(reference) = reference() else {
        return;
    };
    let root = std::env::var_os("FLN_IR_REFERENCE_ARTIFACTS")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let directory = root.join(format!(
        "fln-delta-applications-reference-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&directory).unwrap();
    eprintln!("retained supplied-class delta differential: {directory:?}");
    let base = Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let source = format!("{DECLARATIONS}\n{EVALUATIONS}");
    let expected = oracle(&reference, &directory, "accepted", &source);
    assert!(expected.status.success(), "{directory:?}: {expected:?}");
    assert_eq!(expected.stdout, EXPECTED.as_bytes(), "{directory:?}");
    let checked = base
        .check_source_files(
            &[DECLARATIONS.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap_or_else(|error| panic!("{directory:?}: {error:?}"))
        .into_complete()
        .expect("supplied class applications must pass both checkers");
    assert!(
        checked
            .engine
            .environment()
            .contains(&Name::from_components(["GlobalName", "selected"]))
    );
    let executed = base
        .execute_source_definitions(
            &[source.as_bytes()],
            &KVMap::new(),
            EngineExecutionLimits::new(limits().kernel),
        )
        .unwrap_or_else(|error| panic!("{directory:?}: {error:?}"))
        .into_complete()
        .expect("the complete supplied-class source must execute");
    let mut native = String::new();
    let mut replayed = String::new();
    for execution in &executed.executions {
        let VmExit::Returned(value) = &execution.exit else {
            panic!("{directory:?}: native execution did not return");
        };
        native.push_str(&fln_vm::interpreter::nat_decimal(&value.value).expect("Nat result"));
        native.push('\n');
        let replay =
            fln::execute_flbc_artifact(&execution.flbc_artifact, &KVMap::new(), Default::default())
                .unwrap()
                .into_complete()
                .expect("persisted bytecode must replay completely");
        let VmExit::Returned(value) = replay else {
            panic!("{directory:?}: replay did not return");
        };
        replayed.push_str(&fln_vm::interpreter::nat_decimal(&value.value).expect("replayed Nat"));
        replayed.push('\n');
    }
    std::fs::write(directory.join("accepted.native"), &native).unwrap();
    std::fs::write(directory.join("accepted.replayed"), &replayed).unwrap();
    assert_eq!(native.as_bytes(), expected.stdout, "{directory:?}");
    assert_eq!(replayed, native, "{directory:?}");

    for (label, prefix, command) in [
        (
            "fully-supplied-class",
            FULLY_SUPPLIED,
            "deriving instance Mark Nat for Alias\n",
        ),
        (
            "fully-supplied-operator",
            "def Alias := Nat\n",
            "deriving instance HAdd Nat Nat Nat for Alias\n",
        ),
        (
            "inaccessible-alias-binder",
            BINDER_SCOPE,
            "deriving instance Indexed number for Alias\n",
        ),
        (
            "incompatible-supplied-mixin",
            INCOMPATIBLE_MIXIN,
            "deriving instance Child _ for Alias\n",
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
            .expect("negative controls must first pass ordinary admission");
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
        if label == "incompatible-supplied-mixin" {
            assert!(error.contains("InstanceDiamond"), "{label}: {error}");
        }
    }
}
