//! Source modules import real `.olean` modules that the base engine admitted
//! through the council (bead `franken_lean-z8j.1.8`).
//!
//! The pinned Reference's `Init.Prelude` is read as data and admitted by K1 and
//! the independent checker; user source importing it then elaborates against
//! those real declarations instead of the hand-built seed. Typed SKIP without
//! the pin; `FLN_REQUIRE_REFERENCE=1` makes absence fail.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};

use fln::source_check::modules::{SourceModuleCheckError, SourceModuleCheckLimits};
use fln::{
    Budget, Engine, EngineAdmissionLimits, Environment, KVMap, Name, OleanCheckLimits,
    OleanModuleInput, Outcome, SourceCheckLimits, SourceModuleInput,
};

const STACK: usize = 256 * 1024 * 1024;

fn pinned_lib() -> Option<PathBuf> {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.36.0/lib/lean")
            })
        })
        .filter(|lib| lib.is_dir());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "FLN_REQUIRE_REFERENCE is set but the pinned Reference lib/lean is absent"
    );
    lib
}

fn read_parts(lib: &Path, module: &str) -> [Vec<u8>; 3] {
    let base = module
        .split('.')
        .fold(lib.to_path_buf(), |path, part| path.join(part))
        .with_extension("olean");
    let read = |path: PathBuf| std::fs::read(&path).expect("pinned olean part");
    [
        read(base.clone()),
        read(base.with_extension("olean.server")),
        read(base.with_extension("olean.private")),
    ]
}

fn admit_modules(lib: &Path, modules: &[&str]) -> Engine {
    let names: Vec<Name> = modules
        .iter()
        .map(|module| Name::from_components(module.split('.')))
        .collect();
    let parts: Vec<[Vec<u8>; 3]> = modules
        .iter()
        .map(|module| read_parts(lib, module))
        .collect();
    let inputs: Vec<OleanModuleInput<'_>> = names
        .iter()
        .zip(&parts)
        .map(|(name, [exported, server, private])| OleanModuleInput {
            name,
            artifact: exported,
            server_artifact: Some(server),
            private_artifact: Some(private),
        })
        .collect();
    let limits = OleanCheckLimits::new(256 * 1024 * 1024, Budget::for_stack_bytes(STACK));
    match Engine::from_environment(Environment::new()).check_olean_modules(
        &inputs,
        &KVMap::new(),
        limits,
    ) {
        Ok(Outcome::Complete(checked)) => Some(checked.engine),
        _ => None,
    }
    .expect("the pinned modules pass the council")
}

fn check(
    engine: &Engine,
    source: &str,
) -> Result<Outcome<fln::source_check::modules::SourceModuleCheck>, SourceModuleCheckError> {
    let entry = Name::from_components(["Main"]);
    let inputs = [SourceModuleInput {
        name: &entry,
        source: source.as_bytes(),
    }];
    let admission = EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK));
    engine.check_source_modules(
        &inputs,
        &entry,
        &KVMap::new(),
        SourceModuleCheckLimits::new(SourceCheckLimits::new(admission)),
    )
}

fn on_a_big_stack<T: Send + 'static>(work: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(work)
        .expect("spawn the checking thread")
        .join()
        .expect("the checking thread completes")
}

#[test]
fn source_importing_the_real_prelude_checks_against_council_admitted_declarations() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent (set FLN_REQUIRE_REFERENCE=1 to fail)");
        return;
    };
    on_a_big_stack(move || {
        let prelude = admit_modules(&lib, &["Init.Prelude"]);
        assert!(
            prelude
                .imported_modules()
                .contains(&Name::from_components(["Init", "Prelude"]))
        );
        assert!(
            prelude.environment().len() > 2000,
            "the real Prelude, not a seed"
        );

        let source = "import Init.Prelude\n\ntheorem two_plus_two : 2 + 2 = 4 := rfl\n";
        let checked = match check(&prelude, source) {
            Ok(Outcome::Complete(checked)) => Some(checked),
            other => {
                eprintln!("unexpected: {other:?}");
                None
            }
        }
        .expect("the source checks against the imported Prelude");
        assert_eq!(checked.checked.theorems, 1);

        // fln-snv7: the exact programs are accepted/refused by Lean 4.36.0
        // with this explicit import. Reuse the real admitted Prelude rather
        // than relying on the source seed's Nat and numeral dictionaries.
        let predicates = "prelude
import Init.Prelude
mutual
  inductive Even : Nat -> Prop where
    | zero : Even 0
    | succ (n : Nat) (h : Odd n) : Even (Nat.succ n)
  inductive Odd : Nat -> Prop where
    | succ (n : Nat) (h : Even n) : Odd (Nat.succ n)
end
";
        let positive = format!(
            "{predicates}
theorem evenTwo : Even 2 := Even.succ 1 (Odd.succ 0 Even.zero)
theorem preserve (n : Nat) (h : Even n) : Even n :=
  @Even.rec (fun n _ => Even n) (fun n _ => Odd n)
    Even.zero (fun n h ih => Even.succ n ih) (fun n h ih => Odd.succ n ih) n h"
        );
        let root = prelude.logical_root(&KVMap::new());
        let predicate_checked = check(&prelude, &positive)
            .unwrap_or_else(|error| panic!("real-Prelude mutual predicates: {error:?}"))
            .into_complete()
            .expect("both checkers admit the mutual predicate proofs");
        // The count includes generated admissions. Lean 4.36 prints one
        // brecOn theorem for each predicate alongside the two source proofs.
        let env = predicate_checked.checked.engine.environment();
        let mut theorems = env
            .constants()
            .filter(|(name, info)| {
                !prelude.environment().contains(name)
                    && matches!(info, fln_env::constants::ConstantInfo::Thm(_))
            })
            .map(|(name, _)| name.to_display_string())
            .collect::<Vec<_>>();
        theorems.sort_unstable();
        assert_eq!(
            theorems,
            ["Even.brecOn", "Odd.brecOn", "evenTwo", "preserve"]
        );
        assert_eq!(predicate_checked.checked.theorems, theorems.len());
        for name in ["Even.rec", "Odd.rec"] {
            assert!(
                env.contains(&Name::from_components(name.split('.'))),
                "{name}"
            );
        }
        let forbidden = format!(
            "{predicates}
def reveal (n : Nat) (h : Even n) : Nat :=
  @Even.rec (fun _ _ => Nat) (fun _ _ => Nat)
    0 (fun n h ih => ih) (fun n h ih => ih) n h"
        );
        match check(&prelude, &forbidden) {
            Err(SourceModuleCheckError::Source { error, .. }) => {
                assert_eq!(error.disposition(), ("elaboration", false, 1), "{error:?}");
            }
            other => panic!("forbidden large elimination must be refused: {other:?}"),
        }
        assert_eq!(prelude.logical_root(&KVMap::new()), root);
        for name in ["Even", "Odd", "reveal"] {
            assert!(
                !prelude
                    .environment()
                    .contains(&Name::from_components([name]))
            );
        }

        // The same source against a base that never admitted the module: the
        // import is unsatisfied, not silently served by whatever is present.
        let empty = Engine::from_environment(Environment::new());
        assert!(matches!(
            check(&empty, source),
            Err(SourceModuleCheckError::MissingModule { .. })
        ));
    });
}

#[test]
fn class_projection_index_works_over_the_real_prelude() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent (set FLN_REQUIRE_REFERENCE=1 to fail)");
        return;
    };
    on_a_big_stack(move || {
        let prelude = admit_modules(&lib, &["Init.Prelude"]);
        // fln-vpfi: accepted by the v4.32.0 oracle. This must work with the
        // imported Nat/OfNat/instance metadata, not only the source seed.
        let source = "prelude\nimport Init.Prelude\n\
            class C (n : Nat) where\n  val : Nat\n\
            instance instC1 : C 1 := C.mk 5\n\
            def t : Nat := C.val 1\n\
            theorem value : Eq t 5 := Eq.refl t";
        let checked = check(&prelude, source)
            .unwrap()
            .into_complete()
            .expect("class projection with an explicit index must pass the council");
        assert_eq!(checked.checked.theorems, 1);
        assert!(
            checked
                .checked
                .engine
                .environment()
                .contains(&Name::from_components(["t"]))
        );
    });
}
