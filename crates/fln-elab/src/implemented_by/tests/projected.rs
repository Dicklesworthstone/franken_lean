use super::*;

fn with_hidden(environment: &Environment, label: &str) -> Environment {
    environment
        .add_decl(axiom(n(label), vec![], Expr::sort(Level::one())))
        .unwrap()
}

#[test]
fn projected_registration_requires_the_same_public_header() {
    let public = Environment::new()
        .add_decl(axiom(n("owner"), vec![], Expr::sort(Level::one())))
        .unwrap();
    for (params, type_) in [
        (vec![], Expr::sort(Level::zero())),
        (vec![n("u")], Expr::sort(Level::one())),
    ] {
        let complete = Environment::new()
            .add_decl(axiom(n("owner"), params.clone(), type_.clone()))
            .unwrap()
            .add_decl(axiom(n("hidden"), params, type_))
            .unwrap();
        // The replacement itself is compatible; only the public projection is
        // wrong. Omitting that check must not make either case succeed.
        assert!(register(&complete, &n("owner"), &n("hidden")).is_ok());
        assert_eq!(
            register_projected(&public, &complete, &n("owner"), &n("hidden")),
            Err(ImplementedByError::InvalidSignature {
                declaration: n("owner"),
                implementation: n("owner"),
            })
        );
    }
    assert!(public.extension(&journal_name()).is_none());
}

#[test]
fn projected_registration_retains_edges_without_exposing_private_declarations() {
    let public = simple();
    let complete = with_hidden(&public, "hidden");
    let projected = register_projected(&public, &complete, &n("a"), &n("hidden")).unwrap();

    assert_eq!(
        ImplementedByTable::read(&projected)
            .unwrap()
            .implementation(&n("a")),
        Some(&n("hidden"))
    );
    assert_eq!(projected.len(), public.len());
    assert!(!projected.contains(&n("hidden")));
    assert!(projected.find(&n("hidden")).is_none());
    for (name, declaration) in public.constants() {
        assert!(std::ptr::eq(projected.find(name).unwrap(), declaration));
    }
}

#[test]
fn projected_witness_does_not_authorize_later_private_rows() {
    let public = simple();
    let complete = with_hidden(&public, "hidden");
    let projected = register_projected(&public, &complete, &n("a"), &n("hidden")).unwrap();
    assert_eq!(
        register(&projected, &n("b"), &n("hidden")),
        Err(ImplementedByError::UnknownDeclaration(n("hidden")))
    );

    // An ordinary visible registration still validates the inherited private
    // row, even though that row is now overwritten in the final map.
    let ordinary = register(&projected, &n("a"), &n("b")).unwrap();
    assert_eq!(
        ImplementedByTable::read(&ordinary).unwrap().get(&n("a")),
        Some(&n("b"))
    );
    let copied = projected
        .extension(&journal_name())
        .unwrap()
        .entries()
        .next()
        .unwrap()
        .payload
        .to_vec();
    let appended = ordinary
        .push_extension_entry(&journal_name(), copied)
        .unwrap();
    // Byte-identical copied metadata is a new row, outside the bound prefix.
    assert_eq!(
        ImplementedByTable::read(&appended),
        Err(ImplementedByError::UnknownDeclaration(n("hidden")))
    );
}

#[test]
fn projected_registration_preserves_inherited_private_targets_with_the_full_world() {
    let public = simple();
    let first_complete = with_hidden(&public, "firstHidden");
    let first = register_projected(&public, &first_complete, &n("a"), &n("firstHidden")).unwrap();

    // A module's current source world need not contain hidden imported names.
    // Rebinding all rows to just that map would lose the earlier witness.
    let incomplete = with_hidden(&first, "secondHidden");
    let lost = register_projected(&first, &incomplete, &n("b"), &n("secondHidden")).unwrap();
    assert_eq!(
        ImplementedByTable::read(&lost),
        Err(ImplementedByError::UnknownDeclaration(n("firstHidden")))
    );

    let complete = with_hidden(&first_complete, "secondHidden");
    let preserved = register_projected(&first, &complete, &n("b"), &n("secondHidden")).unwrap();
    let table = ImplementedByTable::read(&preserved).unwrap();
    assert_eq!(table.len(), 2);
    assert_eq!(table.implementation(&n("a")), Some(&n("firstHidden")));
    assert_eq!(table.implementation(&n("b")), Some(&n("secondHidden")));
    assert!(!preserved.contains(&n("firstHidden")));
    assert!(!preserved.contains(&n("secondHidden")));
}

#[test]
fn projected_cycles_are_rejected_before_private_owners_are_filtered() {
    let public = simple();
    let complete = with_hidden(&public, "hidden");
    let complete = register(&complete, &n("hidden"), &n("a")).unwrap();
    assert_eq!(
        ImplementedByTable::read(&complete)
            .unwrap()
            .implementation(&n("hidden")),
        Some(&n("a"))
    );
    let private_row = complete
        .extension(&journal_name())
        .unwrap()
        .entries()
        .next()
        .unwrap()
        .payload
        .to_vec();
    let public = public
        .register_extension(descriptor())
        .unwrap()
        .push_extension_entry(&journal_name(), private_row)
        .unwrap();
    let projected = register_projected(&public, &complete, &n("a"), &n("hidden")).unwrap();

    // Individual edges have compatible signatures. Only the complete map
    // exposes the cycle; dropping the invisible owner first would hide it.
    assert!(!projected.contains(&n("hidden")));
    assert_eq!(
        ImplementedByTable::read(&projected),
        Err(ImplementedByError::Cycle(n("a")))
    );
}
