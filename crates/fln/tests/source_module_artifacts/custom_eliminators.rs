//! Custom `cases_eliminator` and `induction_eliminator` registrations survive
//! compiled `.olean` boundaries, scope isolation, and readmission.
#![forbid(unsafe_code)]
use super::*;

const LIBRARY: &str = r#"prelude
inductive Bit where | zero | one
noncomputable def globalElim {m : Bit → Sort u} (hi : m Bit.one) (lo : m Bit.zero) (b : Bit) : m b :=
  @Bit.rec m lo hi b
noncomputable def localElim {m : Bit → Sort u} (l1 : m Bit.one) (l0 : m Bit.zero) (b : Bit) : m b :=
  @Bit.rec m l0 l1 b
namespace Group
noncomputable def scopedElim {m : Bit → Sort u} (s0 : m Bit.zero) (s1 : m Bit.one) (b : Bit) : m b :=
  @Bit.rec m s0 s1 b
attribute [scoped cases_eliminator] scopedElim
end Group
"#;

const CONSUMER: &str = r#"prelude
import Lib
attribute [cases_eliminator, induction_eliminator] globalElim
noncomputable def globalCases (b : Bit) : Bit := by
  cases b with
  | hi => exact Bit.one
  | lo => exact Bit.zero
noncomputable def globalInd (b : Bit) : Bit := by
  induction b with
  | hi => exact Bit.one
  | lo => exact Bit.zero
section
open scoped Group
noncomputable def scopedCases (b : Bit) : Bit := by
  cases b with
  | s0 => exact Bit.zero
  | s1 => exact Bit.one
end
section
attribute [local cases_eliminator] localElim
noncomputable def localCases (b : Bit) : Bit := by
  cases b with
  | l1 => exact Bit.one
  | l0 => exact Bit.zero
end
"#;

#[test]
fn custom_eliminators_survive_olean_export_and_reimport_with_scope_and_closure_checks() {
    let built = compiled(&[("Lib", LIBRARY), ("Main", CONSUMER)]);
    assert_eq!(built.artifacts.len(), 2);
    for artifact in &built.artifacts {
        let rows = metadata(&artifact.bytes).custom_eliminators;
        if artifact.name == name("Lib") {
            assert_eq!(rows.len(), 1);
            assert!(!rows[0].induction);
            assert_eq!(rows[0].type_names, [name("Bit")]);
            assert_eq!(rows[0].elim_name, name("Group.scopedElim"));
            assert_eq!(rows[0].scope, Some(name("Group")));
        } else {
            assert_eq!(
                rows.len(),
                2,
                "global cases/induction registrations export; local rows must not export"
            );
            assert_eq!(rows[0].elim_name, name("globalElim"));
            assert_eq!(rows[1].elim_name, name("globalElim"));
            assert_eq!(rows[0].scope, None);
            assert_eq!(rows[1].scope, None);
            assert_ne!(rows[0].induction, rows[1].induction);
        }
    }

    let receipt = imported(&built);
    assert_eq!(
        receipt
            .modules
            .iter()
            .map(|report| report.custom_eliminators)
            .sum::<usize>(),
        3
    );
    let rows = fln_elab::custom_eliminators::read(receipt.engine.environment()).unwrap();
    assert_eq!(
        rows.iter()
            .map(|row| (row.eliminator.elim_name.clone(), row.eliminator.induction))
            .collect::<Vec<_>>(),
        [
            (name("Group.scopedElim"), false),
            (name("globalElim"), false),
            (name("globalElim"), true),
        ]
    );

    // Imported global cases & induction eliminators fire in downstream source;
    // scoped eliminator activates only under `open scoped Group`.
    receipt
        .engine
        .check_source_files(
            &[br#"
noncomputable def importedGlobalCases (b : Bit) : Bit := by
  cases b with
  | hi => exact Bit.one
  | lo => exact Bit.zero
noncomputable def importedGlobalInd (b : Bit) : Bit := by
  induction b with
  | hi => exact Bit.one
  | lo => exact Bit.zero
open scoped Group
noncomputable def importedScopedCases (b : Bit) : Bit := by
  cases b with
  | s0 => exact Bit.zero
  | s1 => exact Bit.one
"#],
            &KVMap::new(),
            limits().source,
        )
        .unwrap()
        .into_complete()
        .unwrap();

    // Without `open scoped Group`, `s0`/`s1` branch names from `Group.scopedElim` must fail.
    assert!(
        receipt
            .engine
            .check_source_files(
                &[br#"
noncomputable def dormantScoped (b : Bit) : Bit := by
  cases b with
  | s0 => exact Bit.zero
  | s1 => exact Bit.one
"#],
                &KVMap::new(),
                limits().source,
            )
            .is_err()
    );
}
