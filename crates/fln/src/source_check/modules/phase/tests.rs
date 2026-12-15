use super::*;
use fln_core::expr::Expr;
use fln_core::level::Level;
use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal};

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn environment(names: &[Name]) -> Environment {
    names.iter().fold(Environment::new(), |environment, name| {
        environment
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: name.clone(),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }))
            .expect("distinct phase fixture declarations")
    })
}

fn append(env: &Environment, owner: &Name, names: &[Name]) -> Environment {
    register_checked(env, owner, names, 1_000_000, MAX_BYTES)
        .unwrap()
        .environment
}

#[test]
fn phase_receipts_preserve_structural_names_without_promoting_type_matches() {
    let flat = Name::str(Name::anonymous(), "Library.marked");
    let qualified = name("Library.marked");
    let ordinary = name("Library.ordinary");
    let env = environment(&[flat.clone(), qualified.clone(), ordinary.clone()]);
    let marked = append(&env, &name("Library"), &[flat.clone(), qualified.clone()]);
    let read = read_metered(&marked, 1_000_000, MAX_BYTES).unwrap();
    assert_eq!(read.names, BTreeSet::from([flat, qualified]));
    assert!(!read.names.contains(&ordinary));
    assert!(read.work > 0 && read.bytes > 0);
    assert!(
        read_metered(&env, 1_000_000, MAX_BYTES)
            .unwrap()
            .names
            .is_empty()
    );
}

#[test]
fn source_meta_exports_require_a_fresh_owned_suffix() {
    let owner = name("Main");
    let imported = name("Base.other");
    let local = name("Main.here");
    let before = append(
        &environment(std::slice::from_ref(&imported)),
        &name("Base"),
        std::slice::from_ref(&imported),
    );
    let after = append(
        &environment(&[imported.clone(), local.clone()]),
        &name("Base"),
        std::slice::from_ref(&imported),
    );
    let checked = append(&after, &owner, std::slice::from_ref(&local));
    let read = read_with_local(&checked, Some((&owner, &before)), 1_000_000, MAX_BYTES).unwrap();
    assert_eq!(read.local, std::slice::from_ref(&local));
    assert_eq!(read.names, BTreeSet::from([local, imported]));
    assert!(
        read_with_local(
            &checked,
            Some((&name("Other"), &before)),
            1_000_000,
            MAX_BYTES
        )
        .is_err()
    );
    assert!(read_with_local(&checked, Some((&owner, &after)), 1_000_000, MAX_BYTES).is_err());
}

#[test]
fn hidden_meta_names_survive_public_projection_only_with_checked_validation() {
    let visible = name("Library.runtime");
    let hidden = Name::str(Name::num(name("_private.Library"), 0), "hiddenMeta");
    let private = environment(&[visible.clone(), hidden.clone()]);
    let private = append(&private, &name("Library"), std::slice::from_ref(&hidden));
    let state = private.extension(&journal_name()).unwrap();
    let mut public = environment(&[visible])
        .register_extension(state.descriptor.clone())
        .unwrap();
    for entry in state.entries() {
        public = public
            .push_extension_entry(&journal_name(), entry.payload.clone())
            .unwrap();
    }
    assert!(!public.contains(&hidden));
    assert!(matches!(
        read_metered(&public, 1_000_000, MAX_BYTES),
        Err(EngineExecutionError::NotImplemented { .. })
    ));
    let projected = public.with_imported_metadata_validation(&private);
    assert!(!projected.contains(&hidden));
    assert_eq!(
        read_metered(&projected, 1_000_000, MAX_BYTES)
            .unwrap()
            .names,
        BTreeSet::from([hidden])
    );
}

#[test]
fn corrupt_duplicate_and_exhausted_phase_receipts_do_not_become_empty() {
    let marked = name("Library.marked");
    let env = environment(std::slice::from_ref(&marked));
    let registered = append(&env, &name("Library"), std::slice::from_ref(&marked));
    let duplicate = append(&registered, &name("Library"), &[marked]);
    assert!(matches!(
        read_metered(&duplicate, 1_000_000, MAX_BYTES),
        Err(EngineExecutionError::NotImplemented { .. })
    ));
    let corrupt = registered
        .push_extension_entry(&journal_name(), b"not a phase receipt".to_vec())
        .unwrap();
    assert!(matches!(
        read_metered(&corrupt, 1_000_000, MAX_BYTES),
        Err(EngineExecutionError::NotImplemented { .. })
    ));
    assert!(matches!(
        read_metered(&registered, 0, MAX_BYTES),
        Err(EngineExecutionError::SourceScopeLimit { .. })
    ));
    assert!(matches!(
        read_metered(&registered, 1_000_000, 0),
        Err(EngineExecutionError::SourceScopeLimit { .. })
    ));
    assert!(matches!(
        register_checked(
            &env,
            &name("Library"),
            &[name("Missing")],
            1_000_000,
            MAX_BYTES
        ),
        Err(EngineExecutionError::NotImplemented { .. })
    ));
}
