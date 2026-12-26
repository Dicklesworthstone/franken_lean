//! The walks agree with each other, around cycles and across erased declarations.
use super::*;
use fln_core::level::Level;
use fln_env::constants::{
    AxiomVal, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal, InductiveVal,
    ReducibilityHints, TheoremVal,
};

fn n(name: &str) -> Name {
    Name::from_components(name.split('.'))
}

fn base(name: &str, type_: Expr) -> ConstantVal {
    ConstantVal {
        name: n(name),
        level_params: Vec::new(),
        type_,
    }
}

/// A term that mentions each of `names`.
fn of(names: &[&str]) -> Expr {
    names.iter().fold(Expr::sort(Level::zero()), |term, name| {
        Expr::app(term, Expr::const_(n(name), Vec::new()))
    })
}

fn axiom(name: &str, mentions: &[&str]) -> ConstantInfo {
    ConstantInfo::Axiom(AxiomVal {
        base: base(name, of(mentions)),
        is_unsafe: false,
    })
}

fn theorem(name: &str, type_: Expr, value: Expr) -> ConstantInfo {
    ConstantInfo::Thm(TheoremVal {
        base: base(name, type_),
        value,
        all: vec![n(name)],
    })
}

fn definition(name: &str, value: Expr) -> ConstantInfo {
    ConstantInfo::Defn(DefinitionVal {
        base: base(name, of(&[])),
        value,
        hints: ReducibilityHints::Opaque,
        safety: DefinitionSafety::Safe,
        all: vec![n(name)],
    })
}

/// These declarations are only walked; none of them has to be admissible.
fn world() -> HashMap<Name, ConstantInfo> {
    let shared = of(&["z.axiom", "missing"]);
    [
        axiom("z.axiom", &[]),
        // The type of an axiom can depend on another one.
        axiom("a.axiom", &["z.axiom"]),
        axiom("erased", &["a.axiom"]),
        axiom("erased.free", &["a.axiom"]),
        // Both hold the same term. The second must not lose what the first has read.
        theorem("first", shared.clone(), of(&[])),
        theorem("second", of(&[]), shared),
        theorem("free", of(&["I"]), of(&["free"])),
        theorem(
            "all",
            of(&["second"]),
            of(&["erased", "erased.free", "I.b"]),
        ),
        definition("even", of(&["odd", "a.axiom"])),
        definition("odd", of(&["even"])),
        ConstantInfo::Induct(InductiveVal {
            base: base("I", of(&[])),
            num_params: 0,
            num_indices: 0,
            all: vec![n("I")],
            ctors: vec![n("I.a"), n("I.b")],
            num_nested: 0,
            is_rec: true,
            is_unsafe: false,
            is_reflexive: false,
        }),
        constructor("I.a", &["I"]),
        constructor("I.b", &["I", "I.a"]),
        ConstantInfo::Induct(InductiveVal {
            base: base("J", of(&["z.axiom"])),
            num_params: 0,
            num_indices: 0,
            all: vec![n("J")],
            ctors: vec![n("J.a")],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }),
        constructor("J.a", &["J"]),
    ]
    .into_iter()
    .map(|info| (info.name().clone(), info))
    .collect()
}

fn constructor(name: &str, mentions: &[&str]) -> ConstantInfo {
    ConstantInfo::Ctor(ConstructorVal {
        base: base(name, of(mentions)),
        induct: n(name).parent(),
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    })
}

#[test]
fn each_declaration_of_a_module_gets_the_list_that_it_has_alone() {
    let world = world();
    let listed = [n("propext"), n("z.axiom")];
    let behind = |name: &Name| -> Option<&[Name]> {
        match name.to_display_string().as_str() {
            "erased" => Some(&listed),
            "erased.free" => Some(&[]),
            _ => None,
        }
    };
    let expected: &[(&str, &[&str])] = &[
        ("z.axiom", &["z.axiom"]),
        ("a.axiom", &["a.axiom", "z.axiom"]),
        ("erased", &["propext", "z.axiom"]),
        ("erased.free", &[]),
        ("first", &["z.axiom"]),
        ("second", &["z.axiom"]),
        ("free", &[]),
        ("all", &["propext", "z.axiom"]),
        ("even", &["a.axiom", "z.axiom"]),
        ("odd", &["a.axiom", "z.axiom"]),
        ("I", &[]),
        ("I.a", &[]),
        ("I.b", &[]),
        ("J", &["z.axiom"]),
        ("J.a", &["z.axiom"]),
        ("missing", &[]),
    ];
    let mut roots: Vec<Name> = expected.iter().map(|(name, _)| n(name)).collect();
    let mut lists: Vec<Vec<Name>> = expected
        .iter()
        .map(|(_, axioms)| axioms.iter().map(|axiom| n(axiom)).collect())
        .collect();
    // The order of the roots decides where the walk enters a cycle, not what it finds.
    for _ in 0..roots.len() {
        let mut work = 0;
        let each = collect_each::<()>(
            &roots,
            |name| world.get(name),
            behind,
            |amount| {
                work += amount;
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(each.len(), roots.len());
        for ((root, each), list) in roots.iter().zip(&each).zip(&lists) {
            assert_eq!(**each, **list, "{root:?}");
            let alone = collect(root, |name| world.get(name), behind, usize::MAX, 1 << 20);
            let mut axioms = alone.axioms;
            axioms.sort();
            assert_eq!(axioms, *list, "{root:?}");
            assert!(!alone.truncated);
        }
        // Whoever charges for it can stop the walk before its last step.
        let stopped = collect_each(
            &roots,
            |name| world.get(name),
            behind,
            |amount| {
                work = work.checked_sub(amount + 1).ok_or("too much")?;
                Ok(())
            },
        );
        assert_eq!(stopped, Err("too much"));
        roots.rotate_left(1);
        lists.rotate_left(1);
    }
}

#[test]
fn a_walk_that_is_cut_short_says_so() {
    let world = world();
    let walk = |constants, terms| {
        collect(
            &n("all"),
            |name| world.get(name),
            |_| None,
            constants,
            terms,
        )
    };
    let whole = walk(usize::MAX, usize::MAX);
    assert!(!whole.truncated);
    assert_eq!(whole.unresolved, [n("missing")]);
    let mut axioms = whole.axioms;
    axioms.sort();
    // Without the table, a declaration whose proof is missing counts as an axiom. A name with
    // fewer components is less (vendored `Lean/Data/Name.lean:67-80`).
    assert_eq!(
        axioms,
        [n("erased"), n("a.axiom"), n("erased.free"), n("z.axiom")]
    );
    assert!(!walk(whole.visited, usize::MAX).truncated);
    assert!(walk(whole.visited - 1, usize::MAX).truncated);
    let enough = (1..).find(|terms| !walk(usize::MAX, *terms).truncated);
    assert!(enough.is_some_and(|terms| terms > whole.visited));
}
