//! `{a, b}` in a pattern is the structure instance, never the set.
//!
//! The two notations share their text, so the parser keeps both readings in a `choice` node. The
//! pin's pattern collector takes the `Term.structInst` alternative wherever such a node stands in a
//! pattern (vendored `Lean/Elab/PatternVar.lean:289-298`); in a term the choice stays, and
//! elaboration decides. Commands get the same rule here, once, before elaboration reads them.
use super::*;

/// The child of a `kind` node that is a pattern, or a list of patterns.
fn pattern_child(kind: &Name) -> Option<usize> {
    const TERMS: [(&str, usize); 7] = [
        ("matchAlt", 1),
        ("letPatDecl", 0),
        ("basicFun", 0),
        ("doPatDecl", 0),
        ("doForDecl", 1),
        ("doLetElse", 3),
        ("doIfLet", 1),
    ];
    let LeafView::Str(leaf) = kind.leaf_view() else {
        return None;
    };
    if leaf == "termIfLet" && kind.parent().is_anonymous() {
        return Some(2);
    }
    if leaf == "term_Matches_|" {
        return Some(2);
    }
    TERMS
        .iter()
        .find(|(term, _)| *term == leaf && *kind == crate::parser_kind(&["Term", term]))
        .map(|(_, child)| *child)
}

/// Whether child `index` of a `kind` node inside a pattern is no pattern: a type, or the term of an
/// inaccessible pattern.
fn leaves_pattern(kind: &Name, index: usize) -> bool {
    let LeafView::Str(leaf) = kind.leaf_view() else {
        return false;
    };
    match leaf {
        "typeAscription" => index != 1,
        "explicitBinder"
        | "implicitBinder"
        | "strictImplicitBinder"
        | "instBinder"
        | "inaccessible" => true,
        _ => false,
    }
}

/// The structure-instance reading of a `choice` node.
fn structure_reading<'a>(kind: &Name, args: &'a [Syntax]) -> Option<&'a Syntax> {
    (*kind == Name::from_components(["choice"]))
        .then(|| {
            let instance = crate::parser_kind(&["Term", "structInst"]);
            args.iter()
                .find(|reading| reading.kind() == Some(&instance))
        })
        .flatten()
}

/// Whether child `index` of a `kind` node is in a pattern, given whether the node is.
fn child_in_pattern(kind: &Name, index: usize, pattern: bool) -> bool {
    if pattern {
        !leaves_pattern(kind, index)
    } else {
        pattern_child(kind) == Some(index)
    }
}

pub(super) fn contains(syntax: &Syntax) -> bool {
    let mut pending = vec![(syntax, false)];
    while let Some((node, pattern)) = pending.pop() {
        let Syntax::Node { kind, args, .. } = node else {
            continue;
        };
        // Quoted code is elaborated, and resolved, where its macro expands.
        if is_quotation_node(kind) {
            continue;
        }
        if pattern && structure_reading(kind, args).is_some() {
            return true;
        }
        pending.extend(
            args.iter()
                .enumerate()
                .map(|(index, child)| (child, child_in_pattern(kind, index, pattern))),
        );
    }
    false
}

/// `syntax` with every such choice replaced by its structure instance. The tree is rebuilt with an
/// explicit stack, children before their node.
pub(super) fn resolve(syntax: &Syntax) -> Syntax {
    enum Task<'a> {
        Visit(&'a Syntax, bool),
        Build(&'a Syntax, usize),
    }
    let mut tasks = vec![Task::Visit(syntax, false)];
    let mut built: Vec<Syntax> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(node @ Syntax::Node { kind, args, .. }, pattern) => {
                if is_quotation_node(kind) {
                    built.push(node.clone());
                    continue;
                }
                if pattern && let Some(instance) = structure_reading(kind, args) {
                    tasks.push(Task::Visit(instance, true));
                    continue;
                }
                tasks.push(Task::Build(node, built.len()));
                tasks.extend(args.iter().enumerate().rev().map(|(index, child)| {
                    Task::Visit(child, child_in_pattern(kind, index, pattern))
                }));
            }
            Task::Visit(leaf, _) => built.push(leaf.clone()),
            Task::Build(Syntax::Node { info, kind, .. }, start) => {
                let args = built.split_off(start);
                built.push(Syntax::Node {
                    info: *info,
                    kind: kind.clone(),
                    args,
                });
            }
            Task::Build(..) => unreachable!("only nodes are built"),
        }
    }
    built.pop().expect("one root")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn choices(syntax: &Syntax) -> usize {
        let choice = Name::from_components(["choice"]);
        let mut count = 0;
        let mut pending = vec![syntax];
        while let Some(node) = pending.pop() {
            count += usize::from(node.kind() == Some(&choice));
            if let Syntax::Node { args, .. } = node {
                pending.extend(args);
            }
        }
        count
    }

    #[test]
    fn every_pattern_position_takes_the_structure_and_a_term_keeps_both_readings() {
        for (source, terms) in [
            ("def f : P → Nat | {x, y} => 0", 0),
            ("def f (p : P) : Nat := match p with | {x, y} => 0", 0),
            ("def f (p : P) : Nat := let {x, y} := p; 0", 0),
            ("def f : P → Nat := fun {x, y} => 0", 0),
            ("def f (p : P) : Nat := if let {x, y} := p then 0 else 1", 0),
            ("def f (p : P) : Bool := p matches {x, y}", 0),
            ("def f (p : P) : IO Nat := do let {x, y} := p; return 0", 0),
            (
                "def f (p : P) : IO Nat := do let {x, y} ← pure p; return 0",
                0,
            ),
            (
                "def f (p : P) : IO Nat := do let some {x, y} := p | return 1; return 0",
                0,
            ),
            (
                "def f (p : P) : IO Nat := do if let {x, y} := p then return 0; return 1",
                0,
            ),
            (
                "def f (p : P) : IO Unit := do for {x, y} in p do pure ()",
                0,
            ),
            ("def f : P → P | ({x, y} : P) => {x, y}", 1),
            ("def f (x y : Nat) : P := {x, y}", 1),
            ("def f (x y : Nat) := fun (z : T {x, y}) => z", 1),
            (
                "def f (x y : Nat) (p : P) := match p with | (z : T {x, y}) => z",
                1,
            ),
        ] {
            let parsed = crate::parse_source_command(source.as_bytes())
                .unwrap_or_else(|error| panic!("{source}: {error:?}"));
            let before = choices(parsed.syntax());
            assert!(before > 0, "{source}: the parser kept one reading");
            assert_eq!(contains(parsed.syntax()), before > terms, "{source}");
            let resolved = resolve(parsed.syntax());
            assert_eq!(choices(&resolved), terms, "{source}");
            assert!(!contains(&resolved), "{source}");
        }
    }
}
