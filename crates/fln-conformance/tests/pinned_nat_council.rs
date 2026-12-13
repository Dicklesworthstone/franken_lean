//! Real-artifact regression for the first recursive `Init.Prelude` family.
//!
//! `fln-checker/tests/init_nat.rs` proves the generic direct-recursion machinery
//! against an independently constructed Nat-shaped fixture. That is necessary
//! but not sufficient: a fixture can accidentally preserve the same mistaken
//! binder style, recursor metadata, or de Bruijn convention as the code it is
//! testing. This test moves exactly one variable. It decodes the pinned
//! Reference's own `Nat`, `Nat.zero`, `Nat.succ`, and `Nat.rec` rows and sends
//! those exact values through the product facade's ordinary K1 + independent
//! checker council.
//!
//! The Reference remains an oracle/fixture source only. No upstream
//! implementation code executes as a FrankenLean component.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use fln::{
    Budget, Declaration, Engine, EngineAdmissionLimits, Environment, KVMap, OleanCheckLimits,
    Outcome,
};
use fln_core::name::Name;
use fln_env::constants::ConstantInfo;
use fln_olean::decl::DeclDecoder;
use fln_olean::region::{OleanView, WalkBudget};

/// A module name with its exported, server and private `.olean` parts.
type RawModule = (fln_core::name::Name, Vec<u8>, Vec<u8>, Vec<u8>);

// Recorded by scripts/tribunal/council_inventory.lean from the 63 original
// roots, followed by their additional imports in first-seen order. Never
// derive expected membership from the decoder under test.
struct Inventory {
    path: &'static str,
    imports: Vec<Name>,
    declarations: BTreeMap<Name, &'static str>,
}

fn module_name(path: &str) -> Name {
    Name::from_components(path.split('/'))
}

const ARCHIVE: &str = include_str!("../fixtures/council-v4.32.0.tsv");
const CURRENT: &str = include_str!("../fixtures/council-v4.36.0.tsv");

fn read_inventory(
    text: &'static str,
    commit: &str,
    expected_modules: usize,
) -> Result<BTreeMap<Name, Inventory>, &'static str> {
    let mut lines = text.lines().peekable();
    let reference = lines
        .next()
        .and_then(|line| line.strip_prefix("reference\t"));
    if reference != Some(commit) {
        return Err("wrong Reference commit");
    }
    let mut modules = BTreeMap::new();
    while let Some(header) = lines.next() {
        let (path, count) = header
            .strip_prefix("module\t")
            .and_then(|line| line.split_once('\t'))
            .ok_or("invalid module header")?;
        let mut row = Inventory {
            path,
            imports: Vec::new(),
            declarations: BTreeMap::new(),
        };
        while let Some(line) = lines.next_if(|line| line.starts_with("import\t")) {
            row.imports
                .push(module_name(line.strip_prefix("import\t").unwrap()));
        }
        for _ in 0..count.parse::<usize>().map_err(|_| "invalid count")? {
            let (kind, key) = lines
                .next()
                .ok_or("incomplete declaration list")?
                .split_once('\t')
                .ok_or("invalid declaration")?;
            let name = fln_olean::ir_archive::parse_name_key(key, 65536, 256)
                .map_err(|_| "invalid declaration key")?;
            if row.declarations.insert(name, kind).is_some() {
                return Err("duplicate declaration");
            }
        }
        if modules.insert(module_name(path), row).is_some() {
            return Err("duplicate module");
        }
    }
    if modules.len() != expected_modules {
        return Err("wrong module count");
    }
    Ok(modules)
}

fn inventory() -> &'static BTreeMap<Name, Inventory> {
    static TABLE: std::sync::OnceLock<BTreeMap<Name, Inventory>> = std::sync::OnceLock::new();
    TABLE.get_or_init(|| {
        read_inventory(CURRENT, fln_olean::format::PIN_COMMIT, 78).expect("pinned inventory")
    })
}

fn historical_inventory() -> &'static BTreeMap<Name, Inventory> {
    static TABLE: std::sync::OnceLock<BTreeMap<Name, Inventory>> = std::sync::OnceLock::new();
    TABLE.get_or_init(|| {
        read_inventory(ARCHIVE, "8c9756b28d64dab099da31a4c09229a9e6a2ef35", 63)
            .expect("archived inventory")
    })
}

fn historical_total(specs: &[(&str, usize)]) -> usize {
    specs
        .iter()
        .map(|&(path, expected)| {
            let original = &historical_inventory()[&module_name(path)];
            assert_eq!(original.declarations.len(), expected, "v4.32.0 {path}");
            original.declarations.len()
        })
        .sum()
}

fn verify_decoded(name: &Name, decoded: &fln::DecodedOlean) {
    let expected = &inventory()[name];
    assert_eq!(decoded.header.githash, fln_olean::format::PIN_COMMIT);
    assert!(decoded.companion_parts_loaded);
    assert!(
        decoded
            .module
            .imports
            .iter()
            .map(|dep| &dep.module)
            .eq(&expected.imports),
        "ordered imports differ for {}",
        expected.path
    );
    let mut seen = BTreeSet::new();
    for declaration in &decoded.constants {
        let key = declaration.name();
        assert!(seen.insert(key), "duplicate declaration {key:?}");
        assert_eq!(
            expected.declarations.get(key),
            Some(&declaration.kind_name()),
            "wrong name or kind in {}: {key:?}",
            expected.path
        );
    }
    assert_eq!(
        seen.len(),
        expected.declarations.len(),
        "incomplete inventory for {}",
        expected.path
    );
}

fn verify_checked(
    name: &Name,
    decoded: &fln::DecodedOlean,
    checked: &[fln::OleanCheckedDeclaration],
) {
    verify_decoded(name, decoded);
    assert!(
        same_members(&inventory()[name], checked.iter().map(|entry| &entry.name)),
        "checked membership differs for {name:?}"
    );
}

fn same_members<'a>(expected: &Inventory, names: impl Iterator<Item = &'a Name>) -> bool {
    let mut seen = BTreeSet::new();
    for name in names {
        if !expected.declarations.contains_key(name) || !seen.insert(name) {
            return false;
        }
    }
    seen.len() == expected.declarations.len()
}

#[test]
fn council_inventory_refuses_wrong_epochs_and_interrupted_enumeration() {
    let pin = fln_olean::format::PIN_COMMIT;
    assert_eq!(
        read_inventory(ARCHIVE, pin, 63).err(),
        Some("wrong Reference commit")
    );
    let cut = CURRENT.trim_end().rsplit_once('\n').unwrap().0;
    assert_eq!(
        read_inventory(cut, pin, 78).err(),
        Some("incomplete declaration list")
    );
    let first_only = CURRENT.split_once("\nmodule\tInit/Coe\t").unwrap().0;
    assert_eq!(
        read_inventory(first_only, pin, 78).err(),
        Some("wrong module count")
    );
    assert_eq!(read_inventory(CURRENT, pin, 78).unwrap().len(), 78);
}

#[test]
fn council_reference_delta_is_scoped_to_the_original_roots() {
    let mut added = 0;
    let mut removed = 0;
    let mut changed = 0;
    let mut changed_imports = BTreeSet::new();
    for (name, old) in historical_inventory() {
        let new = &inventory()[name];
        if old.imports != new.imports {
            changed_imports.insert(old.path);
        }
        for (key, kind) in &old.declarations {
            match new.declarations.get(key) {
                None => removed += 1,
                Some(new_kind) if kind != new_kind => changed += 1,
                Some(_) => {}
            }
        }
        added += new
            .declarations
            .keys()
            .filter(|key| !old.declarations.contains_key(*key))
            .count();
    }
    assert_eq!((added, removed, changed), (196, 175, 3));
    assert_eq!(
        changed_imports,
        BTreeSet::from(["Init/Data/BitVec/BasicAux", "Init/Data/Function"])
    );
}

#[test]
fn council_inventory_distinguishes_replacements_duplicates_and_structural_names() {
    let row = &inventory()[&module_name("Init/Notation")];
    // There are 284 rows at both epochs. The old name was replaced at
    // constant cardinality, which a numerical assertion alone cannot see.
    let mut keys: Vec<_> = row.declarations.keys().cloned().collect();
    assert_eq!(keys.len(), 284);
    assert!(same_members(row, keys.iter().rev()));
    let changed = keys
        .iter()
        .position(|n| n == &module_name("Lean/deprecatedTypeChanged"))
        .unwrap();
    keys[changed] = module_name("Lean/Parser/Category/toCtorIdx");
    assert!(!same_members(row, keys.iter()));
    keys[changed] = Name::from_components(["Lean.deprecatedTypeChanged"]);
    assert!(!same_members(row, keys.iter()));
    assert!(!same_members(
        row,
        row.declarations
            .keys()
            .chain(row.declarations.keys().take(1))
    ));
    assert!(!same_members(row, row.declarations.keys().skip(1)));
}

fn verify_modules(inputs: &[fln::OleanModuleInput<'_>], checked: &[fln::CheckedOleanModule]) {
    let mut expected: BTreeSet<_> = inputs.iter().map(|input| input.name).collect();
    assert_eq!(expected.len(), inputs.len(), "duplicate module input");
    for module in checked {
        assert!(
            expected.remove(&module.name),
            "unexpected module {:?}",
            module.name
        );
        verify_checked(&module.name, &module.decoded, &module.declarations);
    }
    assert!(expected.is_empty(), "missing checked modules: {expected:?}");
}

fn verify_candidate(path: &str, checked: &fln::CheckedOlean) {
    verify_checked(&module_name(path), &checked.decoded, &checked.declarations);
}

fn complete_base(base: &[&str], candidates: &[&str]) -> Vec<&'static str> {
    let mut roots = base.to_vec();
    roots.extend_from_slice(candidates);
    let mut modules = closure(&roots);
    modules.retain(|module| !candidates.contains(module));
    modules
}

/// Imports before importers, each exactly once. Keep the seed list separate
/// so the historical 63-module question cannot silently lose a root.
fn closure(roots: &[&str]) -> Vec<&'static str> {
    fn visit(
        name: &Name,
        active: &mut BTreeSet<Name>,
        seen: &mut BTreeSet<Name>,
        out: &mut Vec<&'static str>,
    ) {
        if seen.contains(name) {
            return;
        }
        assert!(active.insert(name.clone()), "cycle at {name:?}");
        let row = inventory()
            .get(name)
            .unwrap_or_else(|| panic!("missing module {name:?}"));
        for import in &row.imports {
            visit(import, active, seen, out);
        }
        active.remove(name);
        seen.insert(name.clone());
        out.push(row.path);
    }
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut active = BTreeSet::new();
    let mut seeds = BTreeSet::new();
    for root in roots {
        assert!(seeds.insert(root), "duplicate root {root}");
        visit(&module_name(root), &mut active, &mut seen, &mut out);
    }
    out
}

fn reference_lib() -> Option<PathBuf> {
    let tag = fln_olean::format::PIN_TAG;
    let is_valid = |p: &Path| p.join("Init/Prelude.olean").is_file();
    if let Some(path) = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from)
        && is_valid(&path)
    {
        return Some(path);
    }
    if let Some(lean_bin) = std::env::var_os("FLN_REFERENCE_LEAN").map(PathBuf::from)
        && let Some(lib) = lean_bin
            .parent()
            .and_then(Path::parent)
            .map(|root| root.join("lib/lean"))
        && is_valid(&lib)
    {
        return Some(lib);
    }
    if let Some(elan_home) = std::env::var_os("ELAN_HOME").map(PathBuf::from) {
        let path = elan_home
            .join("toolchains")
            .join(format!("leanprover--lean4---{tag}"))
            .join("lib/lean");
        if is_valid(&path) {
            return Some(path);
        }
    }
    if let Some(home) = std::env::var_os("HOME").map(PathBuf::from) {
        let path = home
            .join(".elan/toolchains")
            .join(format!("leanprover--lean4---{tag}"))
            .join("lib/lean");
        if is_valid(&path) {
            return Some(path);
        }
    }
    assert!(
        std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "FLN_REQUIRE_REFERENCE is set but pinned Reference stdlib {tag} (Init/Prelude.olean) is absent"
    );
    eprintln!(
        "SKIP: pinned Reference stdlib {tag} not installed (set FLN_REQUIRE_REFERENCE=1 to fail)"
    );
    None
}

fn pinned_nat_block(lib: &Path) -> fln_kernel::InductiveBlock {
    let base = lib.join("Init/Prelude.olean");
    let exported = std::fs::read(&base)
        .unwrap_or_else(|error| panic!("read pinned exported Prelude {base:?}: {error}"));
    let server_path = base.with_extension("olean.server");
    let server = std::fs::read(&server_path)
        .unwrap_or_else(|error| panic!("read pinned Prelude server part {server_path:?}: {error}"));
    let private_path = base.with_extension("olean.private");
    let private = std::fs::read(&private_path).unwrap_or_else(|error| {
        panic!("read pinned Prelude private part {private_path:?}: {error}")
    });
    let view = OleanView::parse_with_dependencies(&private, &[&exported, &server])
        .expect("parse pinned Prelude private part against exported + server dependencies");
    let infos = DeclDecoder::new(&view, WalkBudget::default())
        .decode_module_constants()
        .expect("decode pinned Prelude private constant array");

    let mut nat = None;
    let mut zero = None;
    let mut succ = None;
    let mut rec = None;
    for info in infos {
        let name = info.name().to_display_string();
        match (name.as_str(), info) {
            ("Nat", ConstantInfo::Induct(value)) => nat = Some(value),
            ("Nat.zero", ConstantInfo::Ctor(value)) => zero = Some(value),
            ("Nat.succ", ConstantInfo::Ctor(value)) => succ = Some(value),
            ("Nat.rec", ConstantInfo::Rec(value)) => rec = Some(value),
            ("Nat" | "Nat.zero" | "Nat.succ" | "Nat.rec", other) => {
                panic!("{name} decoded with unexpected ConstantInfo kind: {other:?}")
            }
            _ => {}
        }
    }

    fln_kernel::InductiveBlock {
        types: vec![nat.expect("pinned Prelude contains Nat inductive row")],
        ctors: vec![
            zero.expect("pinned Prelude contains Nat.zero constructor row"),
            succ.expect("pinned Prelude contains Nat.succ constructor row"),
        ],
        recursors: vec![rec.expect("pinned Prelude contains Nat.rec recursor row")],
    }
}

#[test]
fn pinned_init_nat_completes_the_two_checker_council() {
    let Some(lib) = reference_lib() else {
        return;
    };
    let block = pinned_nat_block(&lib);

    assert_eq!(block.types.len(), 1, "Nat is one inductive type");
    assert!(block.types[0].is_rec, "the pin marks Nat recursive");
    assert_eq!(
        block.types[0]
            .ctors
            .iter()
            .map(|name| name.to_display_string())
            .collect::<Vec<_>>(),
        ["Nat.zero", "Nat.succ"],
        "constructor order is index-visible and must come from the pin"
    );
    assert_eq!(block.recursors.len(), 1, "Nat has one primary recursor row");
    assert_eq!(
        block.recursors[0].base.name.to_display_string(),
        "Nat.rec",
        "the block must carry the pin's actual Nat.rec"
    );

    let engine = Engine::from_environment(Environment::new());
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    let outcome = engine
        .admit_declaration(Declaration::Inductive(block), &KVMap::new(), limits)
        .expect("the pinned Nat block must reach the two-checker council without rejection");

    match outcome {
        Outcome::Complete(_) => {}
        Outcome::Inconclusive(reason) => {
            panic!("pinned Nat council was inconclusive: {reason:?}")
        }
        Outcome::InternalFault(fault) => {
            panic!("pinned Nat council faulted: {fault:?}")
        }
    }
}

#[test]
fn pinned_init_prelude_reaches_two_checker_council_frontier() {
    let Some(lib) = reference_lib() else {
        return;
    };
    let base = lib.join("Init/Prelude.olean");
    let exported = std::fs::read(&base).expect("read exported Prelude");
    let server_path = base.with_extension("olean.server");
    let server = std::fs::read(&server_path).expect("read Prelude server companion");
    let private_path = base.with_extension("olean.private");
    let private = std::fs::read(&private_path).expect("read Prelude private companion");

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(64 * 1024 * 1024, Budget::for_stack_bytes(2 * 1024 * 1024));
    let name = module_name("Init/Prelude");
    let input = fln::OleanModuleInput {
        name: &name,
        artifact: &exported,
        server_artifact: Some(&server),
        private_artifact: Some(&private),
    };
    let check = |inputs: &[fln::OleanModuleInput<'_>]| {
        engine.check_olean_modules(inputs, &KVMap::new(), limits)
    };
    assert!(
        matches!(check(&[input, input]), Err(fln::OleanCheckError::DuplicateModule { module }) if module == name)
    );
    assert!(matches!(
        check(&[fln::OleanModuleInput { private_artifact: None, ..input }]),
        Err(fln::OleanCheckError::MissingCompanionParts { module: Some(module), missing_private: true, missing_server: false }) if module == name
    ));
    assert!(matches!(
        check(&[fln::OleanModuleInput { server_artifact: Some(&private), private_artifact: Some(&server), ..input }]),
        Err(fln::OleanCheckError::ModuleDecode { module, .. }) if module == name
    ));
    let result = engine.check_olean_artifact_parts(
        &exported,
        Some(&server),
        Some(&private),
        &KVMap::new(),
        limits,
    );
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!(
                "COMPLETE: checked {} declarations!",
                checked.declarations.len()
            );
            verify_checked(
                &module_name("Init/Prelude"),
                &checked.decoded,
                &checked.declarations,
            );
            assert_eq!(checked.declarations.len(), 2352);
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}

fn check_decl_closure(target: &[&str]) -> Option<Outcome<fln::CheckedOlean>> {
    inspect_decl_closure(target, false)
}

fn inspect_decl_closure(
    target: &[&str],
    check_omission: bool,
) -> Option<Outcome<fln::CheckedOlean>> {
    let lib = reference_lib()?;
    let base = lib.join("Init/Prelude.olean");
    let exported = std::fs::read(&base).expect("read exported Prelude");
    let server_path = base.with_extension("olean.server");
    let server = std::fs::read(&server_path).expect("read Prelude server companion");
    let private_path = base.with_extension("olean.private");
    let private = std::fs::read(&private_path).expect("read Prelude private companion");
    let view = OleanView::parse_with_dependencies(&private, &[&exported, &server]).expect("parse");
    let infos = DeclDecoder::new(&view, WalkBudget::default())
        .decode_module_constants()
        .expect("decode");
    let owners: std::collections::BTreeMap<_, _> = infos
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name().clone(), i))
        .collect();
    let target = fln_core::name::Name::from_components(target.iter().copied());
    assert_eq!(owners.len(), infos.len(), "duplicate primary constant");
    assert!(
        owners.contains_key(&target),
        "absent inspection target {target:?}"
    );
    let mut needed = std::collections::BTreeSet::new();
    let mut queue = vec![target.clone()];
    loop {
        let mut added = false;
        while let Some(name) = queue.pop() {
            if !needed.insert(name.clone()) {
                continue;
            }
            added = true;
            if let Some(&idx) = owners.get(&name) {
                let info = &infos[idx];
                let mut exprs = vec![info.constant_val().type_.clone()];
                match info {
                    ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
                    ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
                    ConstantInfo::Opaque(o) => exprs.push(o.value.clone()),
                    ConstantInfo::Rec(r) => {
                        exprs.extend(r.rules.iter().map(|rule| rule.rhs.clone()));
                    }
                    _ => {}
                }
                for e in exprs {
                    let mut stack = vec![e];
                    while let Some(cur) = stack.pop() {
                        match cur.node() {
                            fln_core::expr::ExprNode::Const { name, .. } => {
                                if !needed.contains(name) {
                                    queue.push(name.clone());
                                }
                            }
                            fln_core::expr::ExprNode::App { f, a } => {
                                stack.push(f.clone());
                                stack.push(a.clone());
                            }
                            fln_core::expr::ExprNode::Lam {
                                binder_type, body, ..
                            }
                            | fln_core::expr::ExprNode::ForallE {
                                binder_type, body, ..
                            } => {
                                stack.push(binder_type.clone());
                                stack.push(body.clone());
                            }
                            fln_core::expr::ExprNode::LetE {
                                type_, value, body, ..
                            } => {
                                stack.push(type_.clone());
                                stack.push(value.clone());
                                stack.push(body.clone());
                            }
                            fln_core::expr::ExprNode::MData { expr, .. } => {
                                stack.push(expr.clone());
                            }
                            fln_core::expr::ExprNode::Proj {
                                struct_name, expr, ..
                            } => {
                                if !needed.contains(struct_name) {
                                    queue.push(struct_name.clone());
                                }
                                stack.push(expr.clone());
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        for info in &infos {
            let mut enqueue_group = |members: &[Name]| {
                if needed.contains(info.name()) || members.iter().any(|m| needed.contains(m)) {
                    queue.extend(members.iter().filter(|m| !needed.contains(*m)).cloned());
                }
            };
            match info {
                ConstantInfo::Induct(ind) => {
                    if needed.contains(&ind.base.name) || ind.all.iter().any(|m| needed.contains(m))
                    {
                        for m in &ind.all {
                            if !needed.contains(m) {
                                queue.push(m.clone());
                            }
                        }
                        for c in &ind.ctors {
                            if !needed.contains(c) {
                                queue.push(c.clone());
                            }
                        }
                    }
                }
                ConstantInfo::Ctor(ctor) => {
                    if needed.contains(&ctor.induct) || needed.contains(&ctor.base.name) {
                        if !needed.contains(&ctor.induct) {
                            queue.push(ctor.induct.clone());
                        }
                        if !needed.contains(&ctor.base.name) {
                            queue.push(ctor.base.name.clone());
                        }
                    }
                }
                ConstantInfo::Rec(rec) => {
                    if rec.all.iter().any(|m| needed.contains(m)) || needed.contains(&rec.base.name)
                    {
                        if !needed.contains(&rec.base.name) {
                            queue.push(rec.base.name.clone());
                        }
                        for m in &rec.all {
                            if !needed.contains(m) {
                                queue.push(m.clone());
                            }
                        }
                    }
                }
                ConstantInfo::Defn(d) => enqueue_group(&d.all),
                ConstantInfo::Thm(t) => enqueue_group(&t.all),
                ConstantInfo::Opaque(o) => enqueue_group(&o.all),
                ConstantInfo::Quot(_) if needed.contains(info.name()) => {
                    for q in [
                        fln_core::name::Name::from_components(["Quot"]),
                        fln_core::name::Name::from_components(["Quot", "mk"]),
                        fln_core::name::Name::from_components(["Quot", "lift"]),
                        fln_core::name::Name::from_components(["Quot", "ind"]),
                    ] {
                        if !needed.contains(&q) {
                            queue.push(q);
                        }
                    }
                }
                _ => {}
            }
        }
        if queue.is_empty() && !added {
            break;
        }
    }
    // A slice is a query about a checked artifact. Replacing the primary
    // table with that slice before checking fabricates a disagreement with
    // the independent decoder, which necessarily sees the entire module.
    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(64 * 1024 * 1024, Budget::for_stack_bytes(2 * 1024 * 1024));
    let decoded = fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
        .expect("decode");
    if check_omission {
        // Replay the old failure exactly. Removing one referenced constant
        // would stop in dependency planning before either reader is compared.
        let mut incomplete = decoded.clone();
        incomplete
            .constants
            .retain(|row| needed.contains(row.name()));
        assert!(incomplete.constants.len() < decoded.constants.len());
        let missing = fln_core::name::Name::from_components(["AndOp"]);
        assert!(owners.contains_key(&missing) && !needed.contains(&missing));
        let error = engine
            .check_decoded_olean(incomplete, &KVMap::new(), limits)
            .expect_err("the independent reader must catch a primary-only slice");
        assert!(
            matches!(
                &error,
                fln::OleanCheckError::IndependentReadingDiffers { name, detail }
                    if name == &missing && detail == "declaration is absent from the primary reader's table"
            ),
            "{error:?}"
        );
    }
    let outcome = engine
        .check_decoded_olean(decoded, &KVMap::new(), limits)
        .expect("check the intact Prelude against the independent reading");
    if let Outcome::Complete(checked) = &outcome {
        verify_candidate("Init/Prelude", checked);
        let reviewed: std::collections::BTreeSet<_> = checked
            .declarations
            .iter()
            .filter(|row| row.is_checker_reviewed())
            .map(|row| &row.name)
            .collect();
        assert!(needed.contains(&target) && needed.len() > 1);
        for name in &needed {
            assert!(reviewed.contains(name), "unreviewed dependency {name:?}");
            let expected = &infos[*owners.get(name).expect("dependency in Prelude")];
            assert_eq!(
                checked.engine.environment().find(name),
                Some(expected),
                "checked declaration differs for {name:?}"
            );
        }
        eprintln!(
            "{} has {} checked declarations in its dependency closure",
            target.to_display_string(),
            needed.len()
        );
    }
    Some(outcome)
}

#[test]
fn primary_only_omission_still_halts_the_council() {
    let Some(outcome) = inspect_decl_closure(&["Char", "ofNat", "_proof_2"], true) else {
        return;
    };
    assert!(matches!(outcome, Outcome::Complete(_)));
}

#[test]
fn inspect_char_of_nat_proof_2() {
    let Some(outcome) = check_decl_closure(&["Char", "ofNat", "_proof_2"]) else {
        return;
    };
    let Outcome::Complete(checked) = outcome else {
        panic!("Char.ofNat._proof_2 dependency closure must pass council, got: {outcome:?}");
    };
    assert!(!checked.declarations.is_empty());
}

#[test]
fn inspect_nat_mod_core_lt() {
    let Some(outcome) = check_decl_closure(&["Nat", "modCore_lt"]) else {
        return;
    };
    let Outcome::Complete(checked) = outcome else {
        panic!("Nat.modCore_lt dependency closure must pass council, got: {outcome:?}");
    };
    assert!(!checked.declarations.is_empty());
}

#[test]
fn inspect_lean_parser_descr() {
    let Some(outcome) = check_decl_closure(&["Lean", "ParserDescr"]) else {
        return;
    };
    let Outcome::Complete(checked) = outcome else {
        panic!("Lean.ParserDescr dependency closure must pass council, got: {outcome:?}");
    };
    assert!(!checked.declarations.is_empty());
}

#[test]
fn inspect_lean_syntax() {
    let Some(outcome) = check_decl_closure(&["Lean", "Syntax"]) else {
        return;
    };
    let Outcome::Complete(checked) = outcome else {
        panic!("Lean.Syntax dependency closure must pass council, got: {outcome:?}");
    };
    assert!(!checked.declarations.is_empty());
}

#[test]
fn inspect_lean_parser_descr_no_confusion() {
    let Some(outcome) = check_decl_closure(&["Lean", "ParserDescr", "noConfusion"]) else {
        return;
    };
    let Outcome::Complete(checked) = outcome else {
        panic!(
            "Lean.ParserDescr.noConfusion dependency closure must pass council, got: {outcome:?}"
        );
    };
    assert!(!checked.declarations.is_empty());
}

#[test]
fn pinned_init_coe_council_run() {
    let Some(lib) = reference_lib() else {
        return;
    };
    let prelude_base = lib.join("Init/Prelude.olean");
    let prelude_exported = std::fs::read(&prelude_base).expect("read exported Prelude");
    let prelude_server =
        std::fs::read(prelude_base.with_extension("olean.server")).expect("read Prelude server");
    let prelude_private =
        std::fs::read(prelude_base.with_extension("olean.private")).expect("read Prelude private");

    let coe_base = lib.join("Init/Coe.olean");
    let coe_exported = std::fs::read(&coe_base).expect("read exported Coe");
    let coe_server =
        std::fs::read(coe_base.with_extension("olean.server")).expect("read Coe server");
    let coe_private =
        std::fs::read(coe_base.with_extension("olean.private")).expect("read Coe private");

    let prelude_name = fln_core::name::Name::from_components(["Init", "Prelude"]);
    let coe_name = fln_core::name::Name::from_components(["Init", "Coe"]);

    let modules = [
        fln::OleanModuleInput {
            name: &prelude_name,
            artifact: &prelude_exported,
            server_artifact: Some(&prelude_server),
            private_artifact: Some(&prelude_private),
        },
        fln::OleanModuleInput {
            name: &coe_name,
            artifact: &coe_exported,
            server_artifact: Some(&coe_server),
            private_artifact: Some(&coe_private),
        },
    ];

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let result = engine.check_olean_modules(&modules, &KVMap::new(), limits);
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!("COMPLETE: checked {} modules!", checked.modules.len());
            for m in &checked.modules {
                eprintln!(
                    "  module {}: {} declarations",
                    m.name.to_display_string(),
                    m.declarations.len()
                );
            }
            assert_eq!(checked.modules.len(), 2);
            verify_modules(&modules, &checked.modules);
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}

#[test]
fn inspect_init_notation_module() {
    let Some(lib) = reference_lib() else {
        return;
    };
    let notation_base = lib.join("Init/Notation.olean");
    let exported = std::fs::read(&notation_base).expect("read exported Notation");
    let server =
        std::fs::read(notation_base.with_extension("olean.server")).expect("read Notation server");
    let private = std::fs::read(notation_base.with_extension("olean.private"))
        .expect("read Notation private");

    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let decoded = fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
        .expect("decode Notation");

    eprintln!("Init.Notation module imports:");
    for import in &decoded.module.imports {
        eprintln!("  import: {}", import.module.to_display_string());
    }
    eprintln!("Init.Notation constant count: {}", decoded.constants.len());
    let mut inducts = Vec::new();
    let mut ctors = Vec::new();
    let mut recs = Vec::new();
    let mut defs = Vec::new();
    let mut thms = Vec::new();
    let mut axioms = Vec::new();
    let mut opaques = Vec::new();
    let mut quots = Vec::new();
    for c in &decoded.constants {
        match c {
            ConstantInfo::Induct(i) => inducts.push(i.base.name.to_display_string()),
            ConstantInfo::Ctor(ctor) => ctors.push(ctor.base.name.to_display_string()),
            ConstantInfo::Rec(r) => recs.push(r.base.name.to_display_string()),
            ConstantInfo::Defn(d) => defs.push(d.base.name.to_display_string()),
            ConstantInfo::Thm(t) => thms.push(t.base.name.to_display_string()),
            ConstantInfo::Axiom(a) => axioms.push(a.base.name.to_display_string()),
            ConstantInfo::Opaque(o) => opaques.push(o.base.name.to_display_string()),
            ConstantInfo::Quot(q) => quots.push(q.base.name.to_display_string()),
        }
    }
    eprintln!("Inductives ({}): {:?}", inducts.len(), inducts);
    eprintln!("Ctors ({}): {:?}", ctors.len(), ctors);
    eprintln!("Recs ({}): {:?}", recs.len(), recs);
    eprintln!("Axioms ({}): {:?}", axioms.len(), axioms);
    eprintln!("Opaques ({}): {:?}", opaques.len(), opaques);
    eprintln!("Quots ({}): {:?}", quots.len(), quots);
    eprintln!("Defs count: {}", defs.len());
    eprintln!("Thms count: {}", thms.len());
    for c in &decoded.constants {
        if c.name()
            .to_display_string()
            .starts_with("Lean.Parser.Category")
        {
            eprintln!("  {:?}: {:?}", c.name().to_display_string(), c);
        }
    }
}

#[test]
fn preflight_init_notation_dependencies() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let prelude = load("Init/Prelude");
    let coe = load("Init/Coe");
    let notation = load("Init/Notation");

    let mut available = std::collections::BTreeSet::new();
    for c in &prelude.constants {
        available.insert(c.name().clone());
    }
    for c in &coe.constants {
        available.insert(c.name().clone());
    }
    for c in &notation.constants {
        available.insert(c.name().clone());
    }

    eprintln!(
        "Total available constants: Prelude={}, Coe={}, Notation={}",
        prelude.constants.len(),
        coe.constants.len(),
        notation.constants.len()
    );

    let mut missing = std::collections::BTreeSet::new();
    for c in &notation.constants {
        let mut exprs = vec![c.constant_val().type_.clone()];
        match c {
            ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
            ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
            ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
            _ => {}
        }
        for e in exprs {
            let mut stack = vec![e];
            while let Some(cur) = stack.pop() {
                match cur.node() {
                    fln_core::expr::ExprNode::Const { name, .. } => {
                        if !available.contains(name) {
                            missing.insert((c.name().clone(), name.clone()));
                        }
                    }
                    fln_core::expr::ExprNode::App { f, a } => {
                        stack.push(f.clone());
                        stack.push(a.clone());
                    }
                    fln_core::expr::ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | fln_core::expr::ExprNode::ForallE {
                        binder_type, body, ..
                    } => {
                        stack.push(binder_type.clone());
                        stack.push(body.clone());
                    }
                    fln_core::expr::ExprNode::LetE {
                        type_, value, body, ..
                    } => {
                        stack.push(type_.clone());
                        stack.push(value.clone());
                        stack.push(body.clone());
                    }
                    fln_core::expr::ExprNode::Proj { expr, .. } => {
                        stack.push(expr.clone());
                    }
                    _ => {}
                }
            }
        }
    }

    eprintln!("Missing constants count: {}", missing.len());
    for (caller, dep) in &missing {
        eprintln!(
            "  caller {} needs missing: {}",
            caller.to_display_string(),
            dep.to_display_string()
        );
    }
    assert!(
        missing.is_empty(),
        "all dependencies of Init.Notation must be available"
    );
}

#[test]
fn pinned_init_prelude_coe_notation_council_run() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let prelude_base = lib.join("Init/Prelude.olean");
    let prelude_exported = std::fs::read(&prelude_base).expect("read exported Prelude");
    let prelude_server =
        std::fs::read(prelude_base.with_extension("olean.server")).expect("read Prelude server");
    let prelude_private =
        std::fs::read(prelude_base.with_extension("olean.private")).expect("read Prelude private");

    let coe_base = lib.join("Init/Coe.olean");
    let coe_exported = std::fs::read(&coe_base).expect("read exported Coe");
    let coe_server =
        std::fs::read(coe_base.with_extension("olean.server")).expect("read Coe server");
    let coe_private =
        std::fs::read(coe_base.with_extension("olean.private")).expect("read Coe private");

    let notation_base = lib.join("Init/Notation.olean");
    let notation_exported = std::fs::read(&notation_base).expect("read exported Notation");
    let notation_server =
        std::fs::read(notation_base.with_extension("olean.server")).expect("read Notation server");
    let notation_private = std::fs::read(notation_base.with_extension("olean.private"))
        .expect("read Notation private");

    let prelude_name = fln_core::name::Name::from_components(["Init", "Prelude"]);
    let coe_name = fln_core::name::Name::from_components(["Init", "Coe"]);
    let notation_name = fln_core::name::Name::from_components(["Init", "Notation"]);

    let modules = [
        fln::OleanModuleInput {
            name: &prelude_name,
            artifact: &prelude_exported,
            server_artifact: Some(&prelude_server),
            private_artifact: Some(&prelude_private),
        },
        fln::OleanModuleInput {
            name: &coe_name,
            artifact: &coe_exported,
            server_artifact: Some(&coe_server),
            private_artifact: Some(&coe_private),
        },
        fln::OleanModuleInput {
            name: &notation_name,
            artifact: &notation_exported,
            server_artifact: Some(&notation_server),
            private_artifact: Some(&notation_private),
        },
    ];

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let result = engine.check_olean_modules(&modules, &KVMap::new(), limits);
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!("COMPLETE: checked {} modules!", checked.modules.len());
            for m in &checked.modules {
                eprintln!(
                    "  module {}: {} declarations",
                    m.name.to_display_string(),
                    m.declarations.len()
                );
            }
            assert_eq!(checked.modules.len(), 3);
            verify_modules(&modules, &checked.modules);
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}

#[test]
fn inspect_init_tactics_module() {
    let Some(lib) = reference_lib() else {
        return;
    };
    let tactics_base = lib.join("Init/Tactics.olean");
    let exported = std::fs::read(&tactics_base).expect("read exported Tactics");
    let server =
        std::fs::read(tactics_base.with_extension("olean.server")).expect("read Tactics server");
    let private =
        std::fs::read(tactics_base.with_extension("olean.private")).expect("read Tactics private");

    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let decoded = fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
        .expect("decode Tactics");

    eprintln!("Init.Tactics module imports:");
    for import in &decoded.module.imports {
        eprintln!("  import: {}", import.module.to_display_string());
    }
    eprintln!("Init.Tactics constant count: {}", decoded.constants.len());
    let mut inducts = Vec::new();
    let mut ctors = Vec::new();
    let mut recs = Vec::new();
    let mut defs = Vec::new();
    let mut thms = Vec::new();
    let mut axioms = Vec::new();
    let mut opaques = Vec::new();
    let mut quots = Vec::new();
    for c in &decoded.constants {
        match c {
            ConstantInfo::Induct(i) => inducts.push(i.base.name.to_display_string()),
            ConstantInfo::Ctor(ctor) => ctors.push(ctor.base.name.to_display_string()),
            ConstantInfo::Rec(r) => recs.push(r.base.name.to_display_string()),
            ConstantInfo::Defn(d) => defs.push(d.base.name.to_display_string()),
            ConstantInfo::Thm(t) => thms.push(t.base.name.to_display_string()),
            ConstantInfo::Axiom(a) => axioms.push(a.base.name.to_display_string()),
            ConstantInfo::Opaque(o) => opaques.push(o.base.name.to_display_string()),
            ConstantInfo::Quot(q) => quots.push(q.base.name.to_display_string()),
        }
    }
    eprintln!("Inductives ({}): {:?}", inducts.len(), inducts);
    eprintln!("Ctors ({}): {:?}", ctors.len(), ctors);
    eprintln!("Recs ({}): {:?}", recs.len(), recs);
    eprintln!("Axioms ({}): {:?}", axioms.len(), axioms);
    eprintln!("Opaques ({}): {:?}", opaques.len(), opaques);
    eprintln!("Quots ({}): {:?}", quots.len(), quots);
    eprintln!("Defs count: {}", defs.len());
    eprintln!("Thms count: {}", thms.len());
}

#[test]
fn preflight_init_tactics_dependencies() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let prelude = load("Init/Prelude");
    let coe = load("Init/Coe");
    let notation = load("Init/Notation");
    let tactics = load("Init/Tactics");

    let mut available = std::collections::BTreeSet::new();
    for c in &prelude.constants {
        available.insert(c.name().clone());
    }
    for c in &coe.constants {
        available.insert(c.name().clone());
    }
    for c in &notation.constants {
        available.insert(c.name().clone());
    }
    for c in &tactics.constants {
        available.insert(c.name().clone());
    }

    eprintln!(
        "Total available constants: Prelude={}, Coe={}, Notation={}, Tactics={}",
        prelude.constants.len(),
        coe.constants.len(),
        notation.constants.len(),
        tactics.constants.len()
    );

    let mut missing = std::collections::BTreeSet::new();
    for c in &tactics.constants {
        let mut exprs = vec![c.constant_val().type_.clone()];
        match c {
            ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
            ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
            ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
            _ => {}
        }
        for e in exprs {
            let mut stack = vec![e];
            while let Some(cur) = stack.pop() {
                match cur.node() {
                    fln_core::expr::ExprNode::Const { name, .. } => {
                        if !available.contains(name) {
                            missing.insert((c.name().clone(), name.clone()));
                        }
                    }
                    fln_core::expr::ExprNode::App { f, a } => {
                        stack.push(f.clone());
                        stack.push(a.clone());
                    }
                    fln_core::expr::ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | fln_core::expr::ExprNode::ForallE {
                        binder_type, body, ..
                    } => {
                        stack.push(binder_type.clone());
                        stack.push(body.clone());
                    }
                    fln_core::expr::ExprNode::LetE {
                        type_, value, body, ..
                    } => {
                        stack.push(type_.clone());
                        stack.push(value.clone());
                        stack.push(body.clone());
                    }
                    fln_core::expr::ExprNode::Proj { expr, .. } => {
                        stack.push(expr.clone());
                    }
                    _ => {}
                }
            }
        }
    }

    eprintln!("Missing constants count: {}", missing.len());
    for (caller, dep) in &missing {
        eprintln!(
            "  caller {} needs missing: {}",
            caller.to_display_string(),
            dep.to_display_string()
        );
    }
    assert!(
        missing.is_empty(),
        "all dependencies of Init.Tactics must be available"
    );
}

#[test]
fn pinned_init_prelude_coe_notation_tactics_council_run() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let prelude_base = lib.join("Init/Prelude.olean");
    let prelude_exported = std::fs::read(&prelude_base).expect("read exported Prelude");
    let prelude_server =
        std::fs::read(prelude_base.with_extension("olean.server")).expect("read Prelude server");
    let prelude_private =
        std::fs::read(prelude_base.with_extension("olean.private")).expect("read Prelude private");

    let coe_base = lib.join("Init/Coe.olean");
    let coe_exported = std::fs::read(&coe_base).expect("read exported Coe");
    let coe_server =
        std::fs::read(coe_base.with_extension("olean.server")).expect("read Coe server");
    let coe_private =
        std::fs::read(coe_base.with_extension("olean.private")).expect("read Coe private");

    let notation_base = lib.join("Init/Notation.olean");
    let notation_exported = std::fs::read(&notation_base).expect("read exported Notation");
    let notation_server =
        std::fs::read(notation_base.with_extension("olean.server")).expect("read Notation server");
    let notation_private = std::fs::read(notation_base.with_extension("olean.private"))
        .expect("read Notation private");

    let tactics_base = lib.join("Init/Tactics.olean");
    let tactics_exported = std::fs::read(&tactics_base).expect("read exported Tactics");
    let tactics_server =
        std::fs::read(tactics_base.with_extension("olean.server")).expect("read Tactics server");
    let tactics_private =
        std::fs::read(tactics_base.with_extension("olean.private")).expect("read Tactics private");

    let prelude_name = fln_core::name::Name::from_components(["Init", "Prelude"]);
    let coe_name = fln_core::name::Name::from_components(["Init", "Coe"]);
    let notation_name = fln_core::name::Name::from_components(["Init", "Notation"]);
    let tactics_name = fln_core::name::Name::from_components(["Init", "Tactics"]);

    let modules = [
        fln::OleanModuleInput {
            name: &prelude_name,
            artifact: &prelude_exported,
            server_artifact: Some(&prelude_server),
            private_artifact: Some(&prelude_private),
        },
        fln::OleanModuleInput {
            name: &coe_name,
            artifact: &coe_exported,
            server_artifact: Some(&coe_server),
            private_artifact: Some(&coe_private),
        },
        fln::OleanModuleInput {
            name: &notation_name,
            artifact: &notation_exported,
            server_artifact: Some(&notation_server),
            private_artifact: Some(&notation_private),
        },
        fln::OleanModuleInput {
            name: &tactics_name,
            artifact: &tactics_exported,
            server_artifact: Some(&tactics_server),
            private_artifact: Some(&tactics_private),
        },
    ];

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let result = engine.check_olean_modules(&modules, &KVMap::new(), limits);
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!("COMPLETE: checked {} modules!", checked.modules.len());
            for m in &checked.modules {
                eprintln!(
                    "  module {}: {} declarations",
                    m.name.to_display_string(),
                    m.declarations.len()
                );
            }
            assert_eq!(checked.modules.len(), 4);
            verify_modules(&modules, &checked.modules);
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}

#[test]
fn inspect_init_sizeof_module() {
    let Some(lib) = reference_lib() else {
        return;
    };
    let sizeof_base = lib.join("Init/SizeOf.olean");
    let exported = std::fs::read(&sizeof_base).expect("read exported SizeOf");
    let server =
        std::fs::read(sizeof_base.with_extension("olean.server")).expect("read SizeOf server");
    let private =
        std::fs::read(sizeof_base.with_extension("olean.private")).expect("read SizeOf private");

    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let decoded = fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
        .expect("decode SizeOf");

    eprintln!("Init.SizeOf module imports:");
    for import in &decoded.module.imports {
        eprintln!("  import: {}", import.module.to_display_string());
    }
    eprintln!("Init.SizeOf constant count: {}", decoded.constants.len());
    let mut inducts = Vec::new();
    let mut ctors = Vec::new();
    let mut recs = Vec::new();
    let mut defs = Vec::new();
    let mut thms = Vec::new();
    let mut axioms = Vec::new();
    let mut opaques = Vec::new();
    let mut quots = Vec::new();
    for c in &decoded.constants {
        match c {
            ConstantInfo::Induct(i) => inducts.push(i.base.name.to_display_string()),
            ConstantInfo::Ctor(ctor) => ctors.push(ctor.base.name.to_display_string()),
            ConstantInfo::Rec(r) => recs.push(r.base.name.to_display_string()),
            ConstantInfo::Defn(d) => defs.push(d.base.name.to_display_string()),
            ConstantInfo::Thm(t) => thms.push(t.base.name.to_display_string()),
            ConstantInfo::Axiom(a) => axioms.push(a.base.name.to_display_string()),
            ConstantInfo::Opaque(o) => opaques.push(o.base.name.to_display_string()),
            ConstantInfo::Quot(q) => quots.push(q.base.name.to_display_string()),
        }
    }
    eprintln!("Inductives ({}): {:?}", inducts.len(), inducts);
    eprintln!("Ctors ({}): {:?}", ctors.len(), ctors);
    eprintln!("Recs ({}): {:?}", recs.len(), recs);
    eprintln!("Axioms ({}): {:?}", axioms.len(), axioms);
    eprintln!("Opaques ({}): {:?}", opaques.len(), opaques);
    eprintln!("Quots ({}): {:?}", quots.len(), quots);
    eprintln!("Defs count: {}", defs.len());
    eprintln!("Thms count: {}", thms.len());
    for c in &decoded.constants {
        if c.name().to_display_string() == "Unit.sizeOf" {
            eprintln!("Found Unit.sizeOf:");
            eprintln!(
                "  kind: {:?}",
                match c {
                    ConstantInfo::Thm(_) => "Thm",
                    ConstantInfo::Defn(_) => "Defn",
                    _ => "Other",
                }
            );
            eprintln!("  type: {:?}", c.constant_val().type_);
            if let ConstantInfo::Thm(t) = c {
                eprintln!("  thm value: {:?}", t.value);
            } else if let ConstantInfo::Defn(d) = c {
                eprintln!("  defn value: {:?}", d.value);
            }
        }
    }
}

#[test]
fn preflight_init_sizeof_dependencies() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let prelude = load("Init/Prelude");
    let coe = load("Init/Coe");
    let notation = load("Init/Notation");
    let tactics = load("Init/Tactics");
    let sizeof = load("Init/SizeOf");

    let mut available = std::collections::BTreeSet::new();
    for c in &prelude.constants {
        available.insert(c.name().clone());
    }
    for c in &coe.constants {
        available.insert(c.name().clone());
    }
    for c in &notation.constants {
        available.insert(c.name().clone());
    }
    for c in &tactics.constants {
        available.insert(c.name().clone());
    }
    for c in &sizeof.constants {
        available.insert(c.name().clone());
    }

    eprintln!(
        "Total available constants before SizeOf: Prelude={}, Coe={}, Notation={}, Tactics={}",
        prelude.constants.len(),
        coe.constants.len(),
        notation.constants.len(),
        tactics.constants.len()
    );
    eprintln!("Init.SizeOf has {} constants", sizeof.constants.len());

    let mut missing = std::collections::BTreeSet::new();
    for c in &sizeof.constants {
        let mut exprs = vec![c.constant_val().type_.clone()];
        match c {
            ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
            ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
            ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
            _ => {}
        }
        for e in exprs {
            let mut stack = vec![e];
            while let Some(cur) = stack.pop() {
                match cur.node() {
                    fln_core::expr::ExprNode::Const { name, .. } => {
                        if !available.contains(name) {
                            missing.insert((c.name().clone(), name.clone()));
                        }
                    }
                    fln_core::expr::ExprNode::App { f, a } => {
                        stack.push(f.clone());
                        stack.push(a.clone());
                    }
                    fln_core::expr::ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | fln_core::expr::ExprNode::ForallE {
                        binder_type, body, ..
                    } => {
                        stack.push(binder_type.clone());
                        stack.push(body.clone());
                    }
                    fln_core::expr::ExprNode::LetE {
                        type_, value, body, ..
                    } => {
                        stack.push(type_.clone());
                        stack.push(value.clone());
                        stack.push(body.clone());
                    }
                    fln_core::expr::ExprNode::Proj { expr, .. } => {
                        stack.push(expr.clone());
                    }
                    _ => {}
                }
            }
        }
    }

    eprintln!("Missing constants count: {}", missing.len());
    for (caller, dep) in &missing {
        eprintln!(
            "  caller {} needs missing: {}",
            caller.to_display_string(),
            dep.to_display_string()
        );
    }
    assert!(
        missing.is_empty(),
        "all dependencies of Init.SizeOf must be available"
    );
}

#[test]
fn inspect_init_core_module() {
    let Some(lib) = reference_lib() else {
        return;
    };
    let core_base = lib.join("Init/Core.olean");
    let exported = std::fs::read(&core_base).expect("read exported Core");
    let server = std::fs::read(core_base.with_extension("olean.server")).expect("read Core server");
    let private =
        std::fs::read(core_base.with_extension("olean.private")).expect("read Core private");

    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let decoded = fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
        .expect("decode Core");

    eprintln!("Init.Core module imports:");
    for import in &decoded.module.imports {
        eprintln!("  import: {}", import.module.to_display_string());
    }
    eprintln!("Init.Core constant count: {}", decoded.constants.len());
    let mut inducts = Vec::new();
    let mut ctors = Vec::new();
    let mut recs = Vec::new();
    let mut defs = Vec::new();
    let mut thms = Vec::new();
    let mut axioms = Vec::new();
    let mut opaques = Vec::new();
    let mut quots = Vec::new();
    for c in &decoded.constants {
        match c {
            ConstantInfo::Induct(i) => inducts.push(i.base.name.to_display_string()),
            ConstantInfo::Ctor(ctor) => ctors.push(ctor.base.name.to_display_string()),
            ConstantInfo::Rec(r) => recs.push(r.base.name.to_display_string()),
            ConstantInfo::Defn(d) => defs.push(d.base.name.to_display_string()),
            ConstantInfo::Thm(t) => thms.push(t.base.name.to_display_string()),
            ConstantInfo::Axiom(a) => axioms.push(a.base.name.to_display_string()),
            ConstantInfo::Opaque(o) => opaques.push(o.base.name.to_display_string()),
            ConstantInfo::Quot(q) => quots.push(q.base.name.to_display_string()),
        }
    }
    eprintln!("Inductives ({}): {:?}", inducts.len(), inducts);
    eprintln!("Ctors ({}): {:?}", ctors.len(), ctors);
    eprintln!("Recs ({}): {:?}", recs.len(), recs);
    eprintln!("Axioms ({}): {:?}", axioms.len(), axioms);
    eprintln!("Opaques ({}): {:?}", opaques.len(), opaques);
    eprintln!("Quots ({}): {:?}", quots.len(), quots);
    eprintln!("Defs count: {}", defs.len());
    eprintln!("Thms count: {}", thms.len());
    for c in &decoded.constants {
        if c.name().to_display_string() == "Function.id_comp" {
            eprintln!("FOUND Function.id_comp: {:?}", c);
        }
    }
}

#[test]
fn inspect_init_control_modules() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let inspect = |rel_path: &str| {
        let base = lib.join(format!("{rel_path}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        let decoded =
            fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
                .expect("decode");
        eprintln!("=== Module {rel_path} ===");
        eprintln!(
            "  imports: {:?}",
            decoded
                .module
                .imports
                .iter()
                .map(|i| i.module.to_display_string())
                .collect::<Vec<_>>()
        );
        eprintln!("  total declarations: {}", decoded.constants.len());
        let mut inducts = Vec::new();
        let mut ctors = Vec::new();
        let mut recs = Vec::new();
        let mut defs = Vec::new();
        let mut thms = Vec::new();
        let mut axioms = Vec::new();
        let mut opaques = Vec::new();
        let mut quots = Vec::new();
        for c in &decoded.constants {
            match c {
                ConstantInfo::Induct(i) => inducts.push(i.base.name.to_display_string()),
                ConstantInfo::Ctor(ctor) => ctors.push(ctor.base.name.to_display_string()),
                ConstantInfo::Rec(r) => recs.push(r.base.name.to_display_string()),
                ConstantInfo::Defn(d) => defs.push(d.base.name.to_display_string()),
                ConstantInfo::Thm(t) => thms.push(t.base.name.to_display_string()),
                ConstantInfo::Axiom(a) => axioms.push(a.base.name.to_display_string()),
                ConstantInfo::Opaque(o) => opaques.push(o.base.name.to_display_string()),
                ConstantInfo::Quot(q) => quots.push(q.base.name.to_display_string()),
            }
        }
        eprintln!("  Inducts ({}): {:?}", inducts.len(), inducts);
        eprintln!("  Ctors ({}): {:?}", ctors.len(), ctors);
        eprintln!("  Recs ({}): {:?}", recs.len(), recs);
        eprintln!("  Defs count: {}", defs.len());
        eprintln!("  Thms count: {}", thms.len());
        eprintln!("  Axioms ({}): {:?}", axioms.len(), axioms);
        eprintln!("  Opaques ({}): {:?}", opaques.len(), opaques);
        eprintln!("  Quots ({}): {:?}", quots.len(), quots);
        for d in defs.iter().take(10) {
            eprintln!("    def sample: {d}");
        }
        for t in thms.iter().take(10) {
            eprintln!("    thm sample: {t}");
        }
    };

    inspect("Init/Control/MonadAttach");
    inspect("Init/Control/Basic");
    inspect("Init/Control/Id");
    inspect("Init/Control/Except");
    inspect("Init/Control/Reader");
    inspect("Init/Control/State");
    inspect("Init/Control/StateCps");
    inspect("Init/Control/ExceptCps");
    inspect("Init/Control/EState");
    inspect("Init/Control/Option");
    inspect("Init/Control/Lawful/MonadLift/Basic");
    inspect("Init/Control/Lawful/MonadLift/Instances");
    inspect("Init/Control/Lawful/MonadLift/Lemmas");
    inspect("Init/Control/Lawful/MonadLift");
    inspect("Init/Control/Lawful/MonadAttach/Instances");
    inspect("Init/Control/Lawful/MonadAttach/Lemmas");
    inspect("Init/Control/Lawful/MonadAttach");
}

#[test]
fn preflight_init_control_council_fast_admission() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
    ];

    let mut env = Environment::new();
    for name in &base_modules {
        let m = load(name);
        for c in m.constants {
            env = env.add_decl(c).expect("add decl to env");
        }
    }
    eprintln!("Preloaded base environment has {} constants", env.len());

    let engine = Engine::from_environment(env);
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));

    let monad_attach = load("Init/Control/MonadAttach");
    eprintln!(
        "Checking Init/Control/MonadAttach ({} constants)...",
        monad_attach.constants.len()
    );
    let outcome = engine
        .check_decoded_olean(monad_attach, &KVMap::new(), limits)
        .expect("check MonadAttach");
    let monad_attach_engine = match outcome {
        Outcome::Complete(checked) => {
            eprintln!(
                "SUCCESS! Checked MonadAttach with {} declarations!",
                checked.declarations.len()
            );
            verify_candidate("Init/Control/MonadAttach", &checked);
            checked.engine
        }
        Outcome::Inconclusive(reason) => panic!("INCONCLUSIVE: {reason:?}"),
        Outcome::InternalFault(fault) => panic!("FAULT: {fault:?}"),
    };

    let basic = load("Init/Control/Basic");
    eprintln!(
        "Checking Init/Control/Basic ({} constants)...",
        basic.constants.len()
    );
    let outcome = monad_attach_engine
        .check_decoded_olean(basic, &KVMap::new(), limits)
        .expect("check Basic");
    let basic_engine = match outcome {
        Outcome::Complete(checked) => {
            eprintln!(
                "SUCCESS! Checked Basic with {} declarations!",
                checked.declarations.len()
            );
            verify_candidate("Init/Control/Basic", &checked);
            checked.engine
        }
        Outcome::Inconclusive(reason) => panic!("INCONCLUSIVE: {reason:?}"),
        Outcome::InternalFault(fault) => panic!("FAULT: {fault:?}"),
    };

    let id = load("Init/Control/Id");
    eprintln!(
        "Checking Init/Control/Id ({} constants)...",
        id.constants.len()
    );
    let outcome = basic_engine
        .check_decoded_olean(id, &KVMap::new(), limits)
        .expect("check Id");
    let id_engine = match outcome {
        Outcome::Complete(checked) => {
            eprintln!(
                "SUCCESS! Checked Id with {} declarations!",
                checked.declarations.len()
            );
            verify_candidate("Init/Control/Id", &checked);
            checked.engine
        }
        Outcome::Inconclusive(reason) => panic!("INCONCLUSIVE: {reason:?}"),
        Outcome::InternalFault(fault) => panic!("FAULT: {fault:?}"),
    };

    let except = load("Init/Control/Except");
    eprintln!(
        "Checking Init/Control/Except ({} constants)...",
        except.constants.len()
    );
    let outcome = id_engine
        .check_decoded_olean(except, &KVMap::new(), limits)
        .expect("check Except");
    let except_engine = match outcome {
        Outcome::Complete(checked) => {
            eprintln!(
                "SUCCESS! Checked Except with {} declarations!",
                checked.declarations.len()
            );
            verify_candidate("Init/Control/Except", &checked);
            checked.engine
        }
        Outcome::Inconclusive(reason) => panic!("INCONCLUSIVE: {reason:?}"),
        Outcome::InternalFault(fault) => panic!("FAULT: {fault:?}"),
    };

    let reader = load("Init/Control/Reader");
    eprintln!(
        "Checking Init/Control/Reader ({} constants)...",
        reader.constants.len()
    );
    let outcome = except_engine
        .check_decoded_olean(reader, &KVMap::new(), limits)
        .expect("check Reader");
    let reader_engine = match outcome {
        Outcome::Complete(checked) => {
            eprintln!(
                "SUCCESS! Checked Reader with {} declarations!",
                checked.declarations.len()
            );
            verify_candidate("Init/Control/Reader", &checked);
            checked.engine
        }
        Outcome::Inconclusive(reason) => panic!("INCONCLUSIVE: {reason:?}"),
        Outcome::InternalFault(fault) => panic!("FAULT: {fault:?}"),
    };

    let state = load("Init/Control/State");
    eprintln!(
        "Checking Init/Control/State ({} constants)...",
        state.constants.len()
    );
    let outcome = reader_engine
        .check_decoded_olean(state, &KVMap::new(), limits)
        .expect("check State");
    match outcome {
        Outcome::Complete(checked) => {
            eprintln!(
                "SUCCESS! Checked State with {} declarations!",
                checked.declarations.len()
            );
            verify_candidate("Init/Control/State", &checked);
        }
        Outcome::Inconclusive(reason) => panic!("INCONCLUSIVE: {reason:?}"),
        Outcome::InternalFault(fault) => panic!("FAULT: {fault:?}"),
    }

    eprintln!("Checked all six control modules against their Reference inventories.");
}

#[test]
fn preflight_extended_12_modules_council_fast_admission() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
    ];

    let mut env = Environment::new();
    for name in &base_modules {
        let m = load(name);
        for c in m.constants {
            env = env.add_decl(c).expect("add decl to env");
        }
    }
    eprintln!(
        "Preloaded 13-module base environment has {} constants",
        env.len()
    );

    let mut engine = Engine::from_environment(env);
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));

    let candidates = [
        ("Init/Control/Lawful/MonadLift/Basic", 16),
        ("Init/Data/PLift", 7),
        ("Init/Data/ULift", 7),
        ("Init/Data/Zero", 13),
        ("Init/Data/Cast", 15),
        ("Init/Data/Option/Coe", 1),
        ("Init/Data/LawfulHashable", 9),
        ("Init/Data/Array/Set", 4),
        ("Init/Data/Slice/Basic", 24),
        ("Init/Data/Order/Classes", 109),
        ("Init/Dynamic", 28),
        ("Init/Try", 43),
    ];

    let mut total_new_decls = 0;
    // The seed counts document the original v4.32.0 population.
    assert_eq!(historical_total(&candidates), 276);
    for (name, _) in candidates {
        let start = std::time::Instant::now();
        let m = load(name);
        eprintln!(
            "Checking candidate {name} ({} declarations)...",
            m.constants.len()
        );
        let outcome = engine
            .check_decoded_olean(m, &KVMap::new(), limits)
            .unwrap_or_else(|err| panic!("check failed for {name}: {err}"));
        match outcome {
            Outcome::Complete(checked) => {
                let elapsed = start.elapsed();
                eprintln!(
                    "SUCCESS! Checked {name} with {} declarations in {:.2?}!",
                    checked.declarations.len(),
                    elapsed
                );
                verify_candidate(name, &checked);
                total_new_decls += checked.declarations.len();
                engine = checked.engine;
            }
            Outcome::Inconclusive(reason) => panic!("INCONCLUSIVE for {name}: {reason:?}"),
            Outcome::InternalFault(fault) => panic!("FAULT for {name}: {fault:?}"),
        }
    }

    assert_eq!(total_new_decls, 276);
    eprintln!(
        "ALL 12 EXTENDED MODULES ({total_new_decls} DECLARATIONS) VERIFIED THROUGH TWO-CHECKER COUNCIL!"
    );
}

#[test]
fn preflight_extended_13_modules_council_fast_admission() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
        "Init/Control/Lawful/MonadLift/Basic",
        "Init/Data/PLift",
        "Init/Data/ULift",
        "Init/Data/Zero",
        "Init/Data/Cast",
        "Init/Data/Option/Coe",
        "Init/Data/LawfulHashable",
        "Init/Data/Array/Set",
        "Init/Data/Slice/Basic",
        "Init/Data/Order/Classes",
        "Init/Dynamic",
        "Init/Try",
    ];

    let mut env = Environment::new();
    let mut set_of_all: std::collections::BTreeSet<fln_core::name::Name> =
        std::collections::BTreeSet::new();
    let mut available_consts: std::collections::BTreeSet<fln_core::name::Name> =
        std::collections::BTreeSet::new();
    for name in &base_modules {
        set_of_all.insert(fln_core::name::Name::from_components(name.split('/')));
        let m = load(name);
        for c in m.constants {
            available_consts.insert(c.name().clone());
            env = env.add_decl(c).expect("add decl to env");
        }
    }
    eprintln!(
        "Preloaded 25-module base environment has {} constants",
        env.len()
    );

    let mut engine = Engine::from_environment(env);
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));

    let candidates = [
        ("Init/Data/NeZero", 24),
        ("Init/Syntax", 3),
        ("Init/Grind/Annotated", 1),
        ("Init/Grind/Attr", 28),
        ("Init/Grind/Lint", 4),
        ("Init/Internal/Order/Tactic", 1),
        ("Init/Sym/DSimp/DSimprocDSL", 18),
        ("Init/Sym/Simp/SimprocDSL", 25),
        ("Init/SimpLemmas", 199),
        ("Init/Grind/Interactive", 100),
        ("Init/Grind/Tactics", 8),
        ("Init/Data/Option/Basic", 120),
        ("Init/Data/Nat/Basic", 477),
    ];

    let mut total_new_decls = 0;
    assert_eq!(historical_total(&candidates), 1008);
    for (name, _) in candidates {
        let start = std::time::Instant::now();
        let m = load(name);
        let num_decls = m.constants.len();
        eprintln!("\n=== CANDIDATE {name} ({num_decls} declarations) ===");

        let mut missing_imports = Vec::new();
        for imp in &m.module.imports {
            if !set_of_all.contains(&imp.module) {
                missing_imports.push(imp.module.to_display_string());
            }
        }
        assert!(
            missing_imports.is_empty(),
            "Candidate {name} has missing imports: {missing_imports:?}"
        );

        let mut check_consts = available_consts.clone();
        for c in &m.constants {
            check_consts.insert(c.name().clone());
        }

        let mut missing_consts = std::collections::BTreeSet::new();
        for c in &m.constants {
            let mut exprs = vec![c.constant_val().type_.clone()];
            match c {
                ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
                ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
                ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
                _ => {}
            }
            for e in exprs {
                let mut stack = vec![e];
                while let Some(cur) = stack.pop() {
                    match cur.node() {
                        fln_core::expr::ExprNode::Const { name: cname, .. } => {
                            if !check_consts.contains(cname) {
                                missing_consts.insert(cname.clone());
                            }
                        }
                        fln_core::expr::ExprNode::App { f, a } => {
                            stack.push(f.clone());
                            stack.push(a.clone());
                        }
                        fln_core::expr::ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | fln_core::expr::ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push(binder_type.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push(type_.clone());
                            stack.push(value.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::Proj { expr, .. } => {
                            stack.push(expr.clone());
                        }
                        _ => {}
                    }
                }
            }
        }

        assert!(
            missing_consts.is_empty(),
            "Candidate {name} has missing constant references: {missing_consts:?}"
        );

        eprintln!("All imports and constants closed! Running council check...");
        let outcome = engine
            .check_decoded_olean(m, &KVMap::new(), limits)
            .unwrap_or_else(|err| panic!("check failed for {name}: {err}"));
        match outcome {
            Outcome::Complete(checked) => {
                let elapsed = start.elapsed();
                eprintln!(
                    "PASS: Checked {name} with {} declarations in {:.2?}!",
                    checked.declarations.len(),
                    elapsed
                );
                verify_candidate(name, &checked);
                total_new_decls += checked.declarations.len();
                set_of_all.insert(fln_core::name::Name::from_components(name.split('/')));
                for c in &checked.declarations {
                    available_consts.insert(c.name.clone());
                }
                engine = checked.engine;
            }
            Outcome::Inconclusive(reason) => {
                panic!("INCONCLUSIVE for {name}: {reason:?}");
            }
            Outcome::InternalFault(fault) => {
                panic!("FAULT for {name}: {fault:?}");
            }
        }
    }

    assert_eq!(total_new_decls, 1023);
    eprintln!(
        "ALL 13 EXTENDED MODULES ({total_new_decls} DECLARATIONS) VERIFIED THROUGH TWO-CHECKER COUNCIL!"
    );
}

#[test]
fn preflight_extended_18_modules_council_fast_admission() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
        "Init/Control/Lawful/MonadLift/Basic",
        "Init/Data/PLift",
        "Init/Data/ULift",
        "Init/Data/Zero",
        "Init/Data/Cast",
        "Init/Data/Option/Coe",
        "Init/Data/LawfulHashable",
        "Init/Data/Array/Set",
        "Init/Data/Slice/Basic",
        "Init/Data/Order/Classes",
        "Init/Dynamic",
        "Init/Try",
        "Init/Data/NeZero",
        "Init/Syntax",
        "Init/Grind/Annotated",
        "Init/Grind/Attr",
        "Init/Grind/Lint",
        "Init/Internal/Order/Tactic",
        "Init/Sym/DSimp/DSimprocDSL",
        "Init/Sym/Simp/SimprocDSL",
        "Init/SimpLemmas",
        "Init/Grind/Interactive",
        "Init/Grind/Tactics",
        "Init/Data/Option/Basic",
        "Init/Data/Nat/Basic",
    ];

    let mut env = Environment::new();
    let mut set_of_all: std::collections::BTreeSet<fln_core::name::Name> =
        std::collections::BTreeSet::new();
    let mut available_consts: std::collections::BTreeSet<fln_core::name::Name> =
        std::collections::BTreeSet::new();
    for name in &base_modules {
        set_of_all.insert(fln_core::name::Name::from_components(name.split('/')));
        let m = load(name);
        for c in m.constants {
            available_consts.insert(c.name().clone());
            env = env.add_decl(c).expect("add decl to env");
        }
    }
    eprintln!(
        "Preloaded 38-module base environment has {} constants",
        env.len()
    );

    let mut engine = Engine::from_environment(env);
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));

    let candidates = [
        ("Init/Control/Option", 22),
        ("Init/Data/BitVec/BasicAux", 6),
        ("Init/Data/Int/Basic", 104),
        ("Init/Data/List/Notation", 8),
        ("Init/Data/Option/Instances", 39),
        ("Init/Grind/Cases", 0),
        ("Init/WF", 129),
        ("Init/WFTactics", 16),
        ("Init/MetaTypes", 453),
        ("Init/Control/Do", 10),
        ("Init/Data/Nat/Div/Basic", 115),
        ("Init/Data/List/Basic", 805),
        ("Init/Data/ByteArray/Bootstrap", 21),
        ("Init/Data/Int/DivMod/Basic", 41),
        ("Init/Data/List/Scan/Basic", 10),
        ("Init/Data/List/ToArrayImpl", 6),
        ("Init/Data/Nat/Bitwise/Basic", 48),
        ("Init/Task", 7),
    ];

    let mut total_new_decls = 0;
    assert_eq!(historical_total(&candidates), 1840);
    for (name, _) in candidates {
        let start = std::time::Instant::now();
        let m = load(name);
        let num_decls = m.constants.len();
        eprintln!("\n=== CANDIDATE {name} ({num_decls} declarations) ===");

        let mut missing_imports = Vec::new();
        for imp in &m.module.imports {
            if !set_of_all.contains(&imp.module) {
                missing_imports.push(imp.module.to_display_string());
            }
        }
        assert!(
            missing_imports.is_empty(),
            "Candidate {name} has missing imports: {missing_imports:?}"
        );

        let mut check_consts = available_consts.clone();
        for c in &m.constants {
            check_consts.insert(c.name().clone());
        }

        let mut missing_consts = std::collections::BTreeSet::new();
        for c in &m.constants {
            let mut exprs = vec![c.constant_val().type_.clone()];
            match c {
                ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
                ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
                ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
                _ => {}
            }
            for e in exprs {
                let mut stack = vec![e];
                while let Some(cur) = stack.pop() {
                    match cur.node() {
                        fln_core::expr::ExprNode::Const { name: cname, .. } => {
                            if !check_consts.contains(cname) {
                                missing_consts.insert(cname.clone());
                            }
                        }
                        fln_core::expr::ExprNode::App { f, a } => {
                            stack.push(f.clone());
                            stack.push(a.clone());
                        }
                        fln_core::expr::ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | fln_core::expr::ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push(binder_type.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push(type_.clone());
                            stack.push(value.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::Proj { expr, .. } => {
                            stack.push(expr.clone());
                        }
                        _ => {}
                    }
                }
            }
        }

        assert!(
            missing_consts.is_empty(),
            "Candidate {name} has missing constant references: {missing_consts:?}"
        );

        eprintln!("All imports and constants closed! Running council check...");
        let outcome = engine
            .check_decoded_olean(m, &KVMap::new(), limits)
            .unwrap_or_else(|err| panic!("check failed for {name}: {err}"));
        match outcome {
            Outcome::Complete(checked) => {
                let elapsed = start.elapsed();
                eprintln!(
                    "PASS: Checked {name} with {} declarations in {:.2?}!",
                    checked.declarations.len(),
                    elapsed
                );
                verify_candidate(name, &checked);
                total_new_decls += checked.declarations.len();
                set_of_all.insert(fln_core::name::Name::from_components(name.split('/')));
                for c in &checked.declarations {
                    available_consts.insert(c.name.clone());
                }
                engine = checked.engine;
            }
            Outcome::Inconclusive(reason) => {
                panic!("INCONCLUSIVE for {name}: {reason:?}");
            }
            Outcome::InternalFault(fault) => {
                panic!("FAULT for {name}: {fault:?}");
            }
        }
    }

    assert_eq!(total_new_decls, 1780);
    eprintln!(
        "ALL 18 EXTENDED MODULES ({total_new_decls} DECLARATIONS) VERIFIED THROUGH TWO-CHECKER COUNCIL!"
    );
}

#[test]
fn preflight_extended_3_modules_council_fast_admission() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
        "Init/Control/Lawful/MonadLift/Basic",
        "Init/Data/PLift",
        "Init/Data/ULift",
        "Init/Data/Zero",
        "Init/Data/Cast",
        "Init/Data/Option/Coe",
        "Init/Data/LawfulHashable",
        "Init/Data/Array/Set",
        "Init/Data/Slice/Basic",
        "Init/Data/Order/Classes",
        "Init/Dynamic",
        "Init/Try",
        "Init/Data/NeZero",
        "Init/Syntax",
        "Init/Grind/Annotated",
        "Init/Grind/Attr",
        "Init/Grind/Lint",
        "Init/Internal/Order/Tactic",
        "Init/Sym/DSimp/DSimprocDSL",
        "Init/Sym/Simp/SimprocDSL",
        "Init/SimpLemmas",
        "Init/Grind/Interactive",
        "Init/Grind/Tactics",
        "Init/Data/Option/Basic",
        "Init/Data/Nat/Basic",
        "Init/Control/Option",
        "Init/Data/BitVec/BasicAux",
        "Init/Data/Int/Basic",
        "Init/Data/List/Notation",
        "Init/Data/Option/Instances",
        "Init/Grind/Cases",
        "Init/WF",
        "Init/WFTactics",
        "Init/MetaTypes",
        "Init/Control/Do",
        "Init/Data/Nat/Div/Basic",
        "Init/Data/List/Basic",
        "Init/Data/ByteArray/Bootstrap",
        "Init/Data/Int/DivMod/Basic",
        "Init/Data/List/Scan/Basic",
        "Init/Data/List/ToArrayImpl",
        "Init/Data/Nat/Bitwise/Basic",
        "Init/Task",
    ];

    let mut env = Environment::new();
    let mut set_of_all: std::collections::BTreeSet<fln_core::name::Name> =
        std::collections::BTreeSet::new();
    let mut available_consts: std::collections::BTreeSet<fln_core::name::Name> =
        std::collections::BTreeSet::new();
    for name in &base_modules {
        set_of_all.insert(fln_core::name::Name::from_components(name.split('/')));
        let m = load(name);
        for c in m.constants {
            available_consts.insert(c.name().clone());
            env = env.add_decl(c).expect("add decl to env");
        }
    }
    eprintln!(
        "Preloaded 56-module base environment has {} constants",
        env.len()
    );

    let mut engine = Engine::from_environment(env);
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));

    let candidates = [
        ("Init/Data/Fin/Basic", 90),
        ("Init/Data/Int/Bitwise/Basic", 8),
        ("Init/Grind/Config", 476),
    ];

    let mut total_new_decls = 0;
    assert_eq!(historical_total(&candidates), 574);
    for (name, _) in candidates {
        let start = std::time::Instant::now();
        let m = load(name);
        let num_decls = m.constants.len();
        eprintln!("\n=== CANDIDATE {name} ({num_decls} declarations) ===");

        let mut missing_imports = Vec::new();
        for imp in &m.module.imports {
            if !set_of_all.contains(&imp.module) {
                missing_imports.push(imp.module.to_display_string());
            }
        }
        assert!(
            missing_imports.is_empty(),
            "Candidate {name} has missing imports: {missing_imports:?}"
        );

        let mut check_consts = available_consts.clone();
        for c in &m.constants {
            check_consts.insert(c.name().clone());
        }

        let mut missing_consts = std::collections::BTreeSet::new();
        for c in &m.constants {
            let mut exprs = vec![c.constant_val().type_.clone()];
            match c {
                ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
                ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
                ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
                _ => {}
            }
            for e in exprs {
                let mut stack = vec![e];
                while let Some(cur) = stack.pop() {
                    match cur.node() {
                        fln_core::expr::ExprNode::Const { name: cname, .. } => {
                            if !check_consts.contains(cname) {
                                missing_consts.insert(cname.clone());
                            }
                        }
                        fln_core::expr::ExprNode::App { f, a } => {
                            stack.push(f.clone());
                            stack.push(a.clone());
                        }
                        fln_core::expr::ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | fln_core::expr::ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push(binder_type.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push(type_.clone());
                            stack.push(value.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::Proj { expr, .. } => {
                            stack.push(expr.clone());
                        }
                        _ => {}
                    }
                }
            }
        }

        assert!(
            missing_consts.is_empty(),
            "Candidate {name} has missing constant references: {missing_consts:?}"
        );

        eprintln!("All imports and constants closed! Running council check...");
        let outcome = engine
            .check_decoded_olean(m, &KVMap::new(), limits)
            .unwrap_or_else(|err| panic!("check failed for {name}: {err}"));
        match outcome {
            Outcome::Complete(checked) => {
                let elapsed = start.elapsed();
                eprintln!(
                    "PASS: Checked {name} with {} declarations in {:.2?}!",
                    checked.declarations.len(),
                    elapsed
                );
                verify_candidate(name, &checked);
                total_new_decls += checked.declarations.len();
                set_of_all.insert(fln_core::name::Name::from_components(name.split('/')));
                for c in &checked.declarations {
                    available_consts.insert(c.name.clone());
                }
                engine = checked.engine;
            }
            Outcome::Inconclusive(reason) => {
                panic!("INCONCLUSIVE for {name}: {reason:?}");
            }
            Outcome::InternalFault(fault) => {
                panic!("FAULT for {name}: {fault:?}");
            }
        }
    }

    assert_eq!(total_new_decls, 596);
    eprintln!(
        "ALL 3 EXTENDED MODULES ({total_new_decls} DECLARATIONS) VERIFIED THROUGH TWO-CHECKER COUNCIL!"
    );
}

#[test]
fn preflight_extended_1_module_council_fast_admission() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
        "Init/Control/Lawful/MonadLift/Basic",
        "Init/Data/PLift",
        "Init/Data/ULift",
        "Init/Data/Zero",
        "Init/Data/Cast",
        "Init/Data/Option/Coe",
        "Init/Data/LawfulHashable",
        "Init/Data/Array/Set",
        "Init/Data/Slice/Basic",
        "Init/Data/Order/Classes",
        "Init/Dynamic",
        "Init/Try",
        "Init/Data/NeZero",
        "Init/Syntax",
        "Init/Grind/Annotated",
        "Init/Grind/Attr",
        "Init/Grind/Lint",
        "Init/Internal/Order/Tactic",
        "Init/Sym/DSimp/DSimprocDSL",
        "Init/Sym/Simp/SimprocDSL",
        "Init/SimpLemmas",
        "Init/Grind/Interactive",
        "Init/Grind/Tactics",
        "Init/Data/Option/Basic",
        "Init/Data/Nat/Basic",
        "Init/Control/Option",
        "Init/Data/BitVec/BasicAux",
        "Init/Data/Int/Basic",
        "Init/Data/List/Notation",
        "Init/Data/Option/Instances",
        "Init/Grind/Cases",
        "Init/WF",
        "Init/WFTactics",
        "Init/MetaTypes",
        "Init/Control/Do",
        "Init/Data/Nat/Div/Basic",
        "Init/Data/List/Basic",
        "Init/Data/ByteArray/Bootstrap",
        "Init/Data/Int/DivMod/Basic",
        "Init/Data/List/Scan/Basic",
        "Init/Data/List/ToArrayImpl",
        "Init/Data/Nat/Bitwise/Basic",
        "Init/Task",
        "Init/Data/Fin/Basic",
        "Init/Data/Int/Bitwise/Basic",
        "Init/Grind/Config",
    ];

    let mut env = Environment::new();
    let mut set_of_all: std::collections::BTreeSet<fln_core::name::Name> =
        std::collections::BTreeSet::new();
    let mut available_consts: std::collections::BTreeSet<fln_core::name::Name> =
        std::collections::BTreeSet::new();
    for name in &base_modules {
        set_of_all.insert(fln_core::name::Name::from_components(name.split('/')));
        let m = load(name);
        for c in m.constants {
            available_consts.insert(c.name().clone());
            env = env.add_decl(c).expect("add decl to env");
        }
    }
    eprintln!(
        "Preloaded 59-module base environment has {} constants",
        env.len()
    );

    let engine = Engine::from_environment(env);
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));

    let m = load("Init/Data/UInt/BasicAux");
    let num_decls = m.constants.len();
    eprintln!("\n=== CANDIDATE Init/Data/UInt/BasicAux ({num_decls} declarations) ===");

    for imp in &m.module.imports {
        assert!(
            set_of_all.contains(&imp.module),
            "Candidate Init/Data/UInt/BasicAux imports {} which is not available!",
            imp.module.to_display_string()
        );
    }

    let outcome = engine
        .check_decoded_olean(m, &KVMap::new(), limits)
        .expect("check_decoded_olean");
    match outcome {
        Outcome::Complete(checked) => {
            verify_candidate("Init/Data/UInt/BasicAux", &checked);
            eprintln!(
                "Checked {} declarations in Init/Data/UInt/BasicAux.",
                checked.declarations.len()
            );
        }
        Outcome::Inconclusive(reason) => {
            panic!("INCONCLUSIVE for Init/Data/UInt/BasicAux: {reason:?}");
        }
        Outcome::InternalFault(fault) => {
            panic!("FAULT for Init/Data/UInt/BasicAux: {fault:?}");
        }
    }
}

#[test]
fn preflight_extended_3_modules_to_63_council_fast_admission() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
        "Init/Control/Lawful/MonadLift/Basic",
        "Init/Data/PLift",
        "Init/Data/ULift",
        "Init/Data/Zero",
        "Init/Data/Cast",
        "Init/Data/Option/Coe",
        "Init/Data/LawfulHashable",
        "Init/Data/Array/Set",
        "Init/Data/Slice/Basic",
        "Init/Data/Order/Classes",
        "Init/Dynamic",
        "Init/Try",
        "Init/Data/NeZero",
        "Init/Syntax",
        "Init/Grind/Annotated",
        "Init/Grind/Attr",
        "Init/Grind/Lint",
        "Init/Internal/Order/Tactic",
        "Init/Sym/DSimp/DSimprocDSL",
        "Init/Sym/Simp/SimprocDSL",
        "Init/SimpLemmas",
        "Init/Grind/Interactive",
        "Init/Grind/Tactics",
        "Init/Data/Option/Basic",
        "Init/Data/Nat/Basic",
        "Init/Control/Option",
        "Init/Data/BitVec/BasicAux",
        "Init/Data/Int/Basic",
        "Init/Data/List/Notation",
        "Init/Data/Option/Instances",
        "Init/Grind/Cases",
        "Init/WF",
        "Init/WFTactics",
        "Init/MetaTypes",
        "Init/Control/Do",
        "Init/Data/Nat/Div/Basic",
        "Init/Data/List/Basic",
        "Init/Data/ByteArray/Bootstrap",
        "Init/Data/Int/DivMod/Basic",
        "Init/Data/List/Scan/Basic",
        "Init/Data/List/ToArrayImpl",
        "Init/Data/Nat/Bitwise/Basic",
        "Init/Task",
        "Init/Data/Fin/Basic",
        "Init/Data/Int/Bitwise/Basic",
        "Init/Grind/Config",
        "Init/Data/UInt/BasicAux",
    ];

    let candidates = [
        ("Init/ByCases", 12),
        ("Init/Data/Function", 33),
        ("Init/MethodSpecsSimp", 16),
    ];
    let base_modules = complete_base(&base_modules, &candidates.map(|(path, _)| path));
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let mut env = Environment::new();
    let mut repeated = Vec::new();
    let mut set_of_all: std::collections::BTreeSet<fln_core::name::Name> =
        std::collections::BTreeSet::new();
    let mut available_consts: std::collections::BTreeSet<fln_core::name::Name> =
        std::collections::BTreeSet::new();
    for name in &base_modules {
        set_of_all.insert(fln_core::name::Name::from_components(name.split('/')));
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        let mut overlaps = false;
        for c in &m.constants {
            if !available_consts.insert(c.name().clone()) {
                repeated.push(c.name().clone());
                overlaps = true;
            }
        }
        if overlaps {
            // GetElem and Nat.Div.Basic both supply a congruence theorem.
            // Let the real importer check the complete overlapping module.
            let checked = Engine::from_environment(env)
                .check_decoded_olean(m, &KVMap::new(), limits)
                .expect("overlapping module must agree with the base")
                .into_complete()
                .expect("complete overlapping module check");
            verify_candidate(name, &checked);
            env = checked.engine.environment().clone();
        } else {
            for c in m.constants {
                env = env.add_decl(c).expect("add decl to env");
            }
        }
    }
    assert_eq!(repeated, [module_name("dite/congr_simp")]);
    eprintln!(
        "Preloaded {} modules with {} constants",
        base_modules.len(),
        env.len()
    );

    let mut engine = Engine::from_environment(env);

    let mut total_new_decls = 0;
    assert_eq!(historical_total(&candidates), 61);
    for (name, _) in candidates {
        let start = std::time::Instant::now();
        let m = load(name);
        let num_decls = m.constants.len();
        eprintln!("\n=== CANDIDATE {name} ({num_decls} declarations) ===");

        let mut missing_imports = Vec::new();
        for imp in &m.module.imports {
            if !set_of_all.contains(&imp.module) {
                missing_imports.push(imp.module.to_display_string());
            }
        }
        assert!(
            missing_imports.is_empty(),
            "Candidate {name} has missing imports: {missing_imports:?}"
        );

        let outcome = engine
            .check_decoded_olean(m, &KVMap::new(), limits)
            .unwrap_or_else(|err| panic!("check failed for {name}: {err}"));
        match outcome {
            Outcome::Complete(checked) => {
                let elapsed = start.elapsed();
                eprintln!(
                    "PASS: Checked {name} with {} declarations in {:.2?}!",
                    checked.declarations.len(),
                    elapsed
                );
                verify_candidate(name, &checked);
                total_new_decls += checked.declarations.len();
                set_of_all.insert(fln_core::name::Name::from_components(name.split('/')));
                for c in &checked.declarations {
                    available_consts.insert(c.name.clone());
                }
                engine = checked.engine;
            }
            Outcome::Inconclusive(reason) => {
                panic!("INCONCLUSIVE for {name}: {reason:?}");
            }
            Outcome::InternalFault(fault) => {
                panic!("FAULT for {name}: {fault:?}");
            }
        }
    }

    assert_eq!(total_new_decls, 63);
    eprintln!(
        "ALL 3 EXTENDED MODULES ({total_new_decls} DECLARATIONS) VERIFIED THROUGH TWO-CHECKER COUNCIL!"
    );
}

#[test]
fn preflight_init_core_dependencies() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let prelude = load("Init/Prelude");
    let coe = load("Init/Coe");
    let notation = load("Init/Notation");
    let tactics = load("Init/Tactics");
    let sizeof = load("Init/SizeOf");
    let core = load("Init/Core");

    let mut available = std::collections::BTreeSet::new();
    for c in &prelude.constants {
        available.insert(c.name().clone());
    }
    for c in &coe.constants {
        available.insert(c.name().clone());
    }
    for c in &notation.constants {
        available.insert(c.name().clone());
    }
    for c in &tactics.constants {
        available.insert(c.name().clone());
    }
    for c in &sizeof.constants {
        available.insert(c.name().clone());
    }
    for c in &core.constants {
        available.insert(c.name().clone());
    }

    eprintln!(
        "Total available constants: Prelude={}, Coe={}, Notation={}, Tactics={}, SizeOf={}, Core={}",
        prelude.constants.len(),
        coe.constants.len(),
        notation.constants.len(),
        tactics.constants.len(),
        sizeof.constants.len(),
        core.constants.len()
    );

    let mut missing = std::collections::BTreeSet::new();
    for c in &core.constants {
        let mut exprs = vec![c.constant_val().type_.clone()];
        match c {
            ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
            ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
            ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
            _ => {}
        }
        for e in exprs {
            let mut stack = vec![e];
            while let Some(cur) = stack.pop() {
                match cur.node() {
                    fln_core::expr::ExprNode::Const { name, .. } => {
                        if !available.contains(name) {
                            missing.insert((c.name().clone(), name.clone()));
                        }
                    }
                    fln_core::expr::ExprNode::App { f, a } => {
                        stack.push(f.clone());
                        stack.push(a.clone());
                    }
                    fln_core::expr::ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | fln_core::expr::ExprNode::ForallE {
                        binder_type, body, ..
                    } => {
                        stack.push(binder_type.clone());
                        stack.push(body.clone());
                    }
                    fln_core::expr::ExprNode::LetE {
                        type_, value, body, ..
                    } => {
                        stack.push(type_.clone());
                        stack.push(value.clone());
                        stack.push(body.clone());
                    }
                    fln_core::expr::ExprNode::Proj { expr, .. } => {
                        stack.push(expr.clone());
                    }
                    _ => {}
                }
            }
        }
    }

    eprintln!("Missing constants count: {}", missing.len());
    for (caller, dep) in &missing {
        eprintln!(
            "  caller {} needs missing: {}",
            caller.to_display_string(),
            dep.to_display_string()
        );
    }
    assert!(
        missing.is_empty(),
        "all dependencies of Init.Core must be available"
    );
}

#[test]
fn preflight_init_bindernamehint_dependencies() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let prelude = load("Init/Prelude");
    let coe = load("Init/Coe");
    let notation = load("Init/Notation");
    let tactics = load("Init/Tactics");
    let sizeof = load("Init/SizeOf");
    let core = load("Init/Core");
    let bnh = load("Init/BinderNameHint");

    let mut available = std::collections::BTreeSet::new();
    for c in &prelude.constants {
        available.insert(c.name().clone());
    }
    for c in &coe.constants {
        available.insert(c.name().clone());
    }
    for c in &notation.constants {
        available.insert(c.name().clone());
    }
    for c in &tactics.constants {
        available.insert(c.name().clone());
    }
    for c in &sizeof.constants {
        available.insert(c.name().clone());
    }
    for c in &core.constants {
        available.insert(c.name().clone());
    }
    for c in &bnh.constants {
        available.insert(c.name().clone());
    }

    assert_eq!(
        bnh.constants.len(),
        2,
        "Init.BinderNameHint has 2 declarations"
    );

    let mut missing = std::collections::BTreeSet::new();
    for c in &bnh.constants {
        let mut exprs = vec![c.constant_val().type_.clone()];
        match c {
            ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
            ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
            ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
            _ => {}
        }
        for e in exprs {
            let mut stack = vec![e];
            while let Some(cur) = stack.pop() {
                match cur.node() {
                    fln_core::expr::ExprNode::Const { name, .. } => {
                        if !available.contains(name) {
                            missing.insert((c.name().clone(), name.clone()));
                        }
                    }
                    fln_core::expr::ExprNode::App { f, a } => {
                        stack.push(f.clone());
                        stack.push(a.clone());
                    }
                    fln_core::expr::ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | fln_core::expr::ExprNode::ForallE {
                        binder_type, body, ..
                    } => {
                        stack.push(binder_type.clone());
                        stack.push(body.clone());
                    }
                    fln_core::expr::ExprNode::LetE {
                        type_, value, body, ..
                    } => {
                        stack.push(type_.clone());
                        stack.push(value.clone());
                        stack.push(body.clone());
                    }
                    fln_core::expr::ExprNode::Proj { expr, .. } => {
                        stack.push(expr.clone());
                    }
                    _ => {}
                }
            }
        }
    }

    assert!(
        missing.is_empty(),
        "all dependencies of Init.BinderNameHint must be available: {missing:?}"
    );
}

#[test]
fn preflight_candidate_modules() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let module_names = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
    ];

    let mut set_of_names = std::collections::BTreeSet::new();
    for name in &module_names {
        let fln_name = fln_core::name::Name::from_components(name.split('/'));
        set_of_names.insert(fln_name);
    }

    let mut total_consts = 0;
    for name in &module_names {
        let m = load(name);
        total_consts += m.constants.len();
        eprintln!("  module {}: {} declarations", name, m.constants.len());
        for imp in &m.module.imports {
            eprintln!("    imports: {}", imp.module.to_display_string());
            assert!(
                set_of_names.contains(&imp.module),
                "Module {} imports {} which is NOT in the set!",
                name,
                imp.module.to_display_string()
            );
        }
    }
    let mut available_consts = std::collections::BTreeSet::new();
    let mut missing_by_module: std::collections::BTreeMap<
        &str,
        std::collections::BTreeSet<(fln_core::name::Name, fln_core::name::Name)>,
    > = std::collections::BTreeMap::new();
    for name in &module_names {
        let m = load(name);
        for c in &m.constants {
            available_consts.insert(c.name().clone());
        }
        for c in &m.constants {
            let mut exprs = vec![c.constant_val().type_.clone()];
            match c {
                ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
                ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
                ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
                _ => {}
            }
            for e in exprs {
                let mut stack = vec![e];
                while let Some(cur) = stack.pop() {
                    match cur.node() {
                        fln_core::expr::ExprNode::Const { name: cname, .. } => {
                            if !available_consts.contains(cname) {
                                missing_by_module
                                    .entry(*name)
                                    .or_default()
                                    .insert((c.name().clone(), cname.clone()));
                            }
                        }
                        fln_core::expr::ExprNode::App { f, a } => {
                            stack.push(f.clone());
                            stack.push(a.clone());
                        }
                        fln_core::expr::ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | fln_core::expr::ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push(binder_type.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push(type_.clone());
                            stack.push(value.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::Proj { expr, .. } => {
                            stack.push(expr.clone());
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    for (mod_name, missing) in &missing_by_module {
        eprintln!(
            "MODULE {} HAS {} MISSING CONSTANT REFS:",
            mod_name,
            missing.len()
        );
        for (decl, needed) in missing.iter().take(10) {
            eprintln!(
                "  decl {} needs {}",
                decl.to_display_string(),
                needed.to_display_string()
            );
        }
    }
    assert!(
        missing_by_module.is_empty(),
        "No modules in the candidate set should have missing constant references!"
    );

    eprintln!(
        "ALL 13 MODULES HAVE CLOSED IMPORTS AND ZERO MISSING CONSTANTS! Total declarations: {}",
        total_consts
    );
}

#[test]
fn scan_downstream_candidates() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let base_modules = [
        "Init.Prelude",
        "Init.Coe",
        "Init.Notation",
        "Init.Tactics",
        "Init.SizeOf",
        "Init.Core",
        "Init.BinderNameHint",
        "Init.Control.MonadAttach",
        "Init.Control.Basic",
        "Init.Control.Id",
        "Init.Control.Except",
        "Init.Control.Reader",
        "Init.Control.State",
        "Init.Control.Lawful.MonadLift.Basic",
        "Init.Data.PLift",
        "Init.Data.ULift",
        "Init.Data.Zero",
        "Init.Data.Cast",
        "Init.Data.Option.Coe",
        "Init.Data.LawfulHashable",
        "Init.Data.Array.Set",
        "Init.Data.Slice.Basic",
        "Init.Data.Order.Classes",
        "Init.Dynamic",
        "Init.Try",
        "Init.Data.NeZero",
        "Init.Syntax",
        "Init.Grind.Annotated",
        "Init.Grind.Attr",
        "Init.Grind.Lint",
        "Init.Internal.Order.Tactic",
        "Init.Sym.DSimp.DSimprocDSL",
        "Init.Sym.Simp.SimprocDSL",
        "Init.SimpLemmas",
        "Init.Grind.Interactive",
        "Init.Grind.Tactics",
        "Init.Data.Option.Basic",
        "Init.Data.Nat.Basic",
        "Init.Control.Option",
        "Init.Data.BitVec.BasicAux",
        "Init.Data.Int.Basic",
        "Init.Data.List.Notation",
        "Init.Data.Option.Instances",
        "Init.Grind.Cases",
        "Init.WF",
        "Init.WFTactics",
        "Init.MetaTypes",
        "Init.Control.Do",
        "Init.Data.Nat.Div.Basic",
        "Init.Data.List.Basic",
        "Init.Data.ByteArray.Bootstrap",
        "Init.Data.Int.DivMod.Basic",
        "Init.Data.List.Scan.Basic",
        "Init.Data.List.ToArrayImpl",
        "Init.Data.Nat.Bitwise.Basic",
        "Init.Task",
        "Init.Data.Fin.Basic",
        "Init.Data.Int.Bitwise.Basic",
        "Init.Grind.Config",
        "Init.Data.UInt.BasicAux",
        "Init.Data.Char.Basic",
        "Init.Data.String.Bootstrap",
        "Init.Data.Format.Basic",
        "Init.System.Platform",
        "Init.Data.Repr",
        "Init.Data.ToString.Basic",
        "Init.Control.EState",
        "Init.Data.Float",
        "Init.Util",
        "Init.Data.Float32",
        "Init.Data.Option.BasicAux",
    ];
    let mut known: std::collections::BTreeSet<fln_core::name::Name> =
        std::collections::BTreeSet::new();
    for name in &base_modules {
        known.insert(fln_core::name::Name::from_components(name.split('.')));
    }

    let init_dir = lib.join("Init");
    let mut olean_files = Vec::new();
    fn visit_dir(dir: &Path, files: &mut Vec<PathBuf>) {
        if let Ok(entries) = std::fs::read_dir(dir) {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.is_dir() {
                    visit_dir(&path, files);
                } else if path.extension().and_then(|s| s.to_str()) == Some("olean") {
                    files.push(path);
                }
            }
        }
    }
    visit_dir(&init_dir, &mut olean_files);
    olean_files.sort();

    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));

    let mut immediate_candidates = Vec::new();
    for path in &olean_files {
        let rel = path.strip_prefix(&lib).unwrap().with_extension("");
        let components: Vec<&str> = rel.iter().map(|s| s.to_str().unwrap()).collect();
        let fln_name = fln_core::name::Name::from_components(components);
        if known.contains(&fln_name) {
            continue;
        }

        let exported = match std::fs::read(path) {
            Ok(bytes) => bytes,
            Err(_) => continue,
        };
        let server = std::fs::read(path.with_extension("olean.server")).unwrap_or_default();
        let private = std::fs::read(path.with_extension("olean.private")).unwrap_or_default();
        if let Ok(decoded) =
            fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
        {
            let mut all_imports_satisfied = true;
            let mut missing_imports = Vec::new();
            for imp in &decoded.module.imports {
                if !known.contains(&imp.module) {
                    all_imports_satisfied = false;
                    missing_imports.push(imp.module.to_display_string());
                }
            }
            if all_imports_satisfied {
                immediate_candidates.push((fln_name.to_display_string(), decoded.constants.len()));
            } else {
                eprintln!(
                    "Unsatisfied: {} (needs: {:?})",
                    fln_name.to_display_string(),
                    missing_imports
                );
            }
        }
    }

    eprintln!("\n=== IMMEDIATE CANDIDATE MODULES (ALL IMPORTS SATISFIED BY CURRENT 38) ===");
    for (cand, count) in &immediate_candidates {
        eprintln!("  Candidate: {} ({} declarations)", cand, count);
    }
}

#[test]
fn preflight_candidate_25_modules() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
    ];

    let candidate_modules = [
        "Init/Control/Lawful/MonadLift/Basic",
        "Init/Data/PLift",
        "Init/Data/ULift",
        "Init/Data/Zero",
        "Init/Data/Cast",
        "Init/Data/Option/Coe",
        "Init/Data/LawfulHashable",
        "Init/Data/Array/Set",
        "Init/Data/Slice/Basic",
        "Init/Data/Order/Classes",
        "Init/Dynamic",
        "Init/Try",
    ];

    let mut set_of_all = std::collections::BTreeSet::new();
    for name in base_modules.iter().chain(candidate_modules.iter()) {
        let fln_name = fln_core::name::Name::from_components(name.split('/'));
        set_of_all.insert(fln_name);
    }

    let mut available_consts = std::collections::BTreeSet::new();
    let mut total_decls = 0;
    for name in &base_modules {
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        total_decls += m.constants.len();
        for c in &m.constants {
            available_consts.insert(c.name().clone());
        }
    }

    for name in &candidate_modules {
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        total_decls += m.constants.len();
        eprintln!(
            "Checking candidate {}: {} declarations",
            name,
            m.constants.len()
        );
        for imp in &m.module.imports {
            eprintln!("  imports: {}", imp.module.to_display_string());
            assert!(
                set_of_all.contains(&imp.module),
                "Candidate {} imports {} which is not available!",
                name,
                imp.module.to_display_string()
            );
        }
        for c in &m.constants {
            available_consts.insert(c.name().clone());
        }
    }

    let mut missing_by_module: std::collections::BTreeMap<
        &str,
        std::collections::BTreeSet<(fln_core::name::Name, fln_core::name::Name)>,
    > = std::collections::BTreeMap::new();
    for name in &candidate_modules {
        let m = load(name);
        for c in &m.constants {
            let mut exprs = vec![c.constant_val().type_.clone()];
            match c {
                ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
                ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
                ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
                _ => {}
            }
            for e in exprs {
                let mut stack = vec![e];
                while let Some(cur) = stack.pop() {
                    match cur.node() {
                        fln_core::expr::ExprNode::Const { name: cname, .. } => {
                            if !available_consts.contains(cname) {
                                missing_by_module
                                    .entry(*name)
                                    .or_default()
                                    .insert((c.name().clone(), cname.clone()));
                            }
                        }
                        fln_core::expr::ExprNode::App { f, a } => {
                            stack.push(f.clone());
                            stack.push(a.clone());
                        }
                        fln_core::expr::ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | fln_core::expr::ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push(binder_type.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push(type_.clone());
                            stack.push(value.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::Proj { expr, .. } => {
                            stack.push(expr.clone());
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    for (mod_name, missing) in &missing_by_module {
        eprintln!(
            "MODULE {} HAS {} MISSING CONSTANT REFS:",
            mod_name,
            missing.len()
        );
        for (decl, needed) in missing.iter().take(10) {
            eprintln!(
                "  decl {} needs {}",
                decl.to_display_string(),
                needed.to_display_string()
            );
        }
    }
    assert!(
        missing_by_module.is_empty(),
        "No candidates should have missing constant references!"
    );

    assert_eq!(total_decls, 5021);
    eprintln!(
        "ALL 25 MODULES ({total_decls} TOTAL DECLARATIONS) HAVE STRICTLY SATISFIED IMPORTS AND ZERO MISSING CONSTANTS!"
    );
}

#[test]
fn preflight_candidate_38_modules() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
        "Init/Control/Lawful/MonadLift/Basic",
        "Init/Data/PLift",
        "Init/Data/ULift",
        "Init/Data/Zero",
        "Init/Data/Cast",
        "Init/Data/Option/Coe",
        "Init/Data/LawfulHashable",
        "Init/Data/Array/Set",
        "Init/Data/Slice/Basic",
        "Init/Data/Order/Classes",
        "Init/Dynamic",
        "Init/Try",
    ];

    let candidate_modules = [
        "Init/Data/NeZero",
        "Init/Syntax",
        "Init/Grind/Annotated",
        "Init/Grind/Attr",
        "Init/Grind/Lint",
        "Init/Internal/Order/Tactic",
        "Init/Sym/DSimp/DSimprocDSL",
        "Init/Sym/Simp/SimprocDSL",
        "Init/SimpLemmas",
        "Init/Grind/Interactive",
        "Init/Grind/Tactics",
        "Init/Data/Option/Basic",
        "Init/Data/Nat/Basic",
    ];

    let mut set_of_all = std::collections::BTreeSet::new();
    for name in base_modules.iter().chain(candidate_modules.iter()) {
        let fln_name = fln_core::name::Name::from_components(name.split('/'));
        set_of_all.insert(fln_name);
    }

    let mut available_consts = std::collections::BTreeSet::new();
    let mut total_decls = 0;
    for name in &base_modules {
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        total_decls += m.constants.len();
        for c in &m.constants {
            available_consts.insert(c.name().clone());
        }
    }

    for name in &candidate_modules {
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        total_decls += m.constants.len();
        eprintln!(
            "Checking candidate {}: {} declarations",
            name,
            m.constants.len()
        );
        for imp in &m.module.imports {
            eprintln!("  imports: {}", imp.module.to_display_string());
            assert!(
                set_of_all.contains(&imp.module),
                "Candidate {} imports {} which is not available!",
                name,
                imp.module.to_display_string()
            );
        }
        for c in &m.constants {
            available_consts.insert(c.name().clone());
        }
    }

    let mut missing_by_module: std::collections::BTreeMap<
        &str,
        std::collections::BTreeSet<(fln_core::name::Name, fln_core::name::Name)>,
    > = std::collections::BTreeMap::new();
    for name in &candidate_modules {
        let m = load(name);
        for c in &m.constants {
            let mut exprs = vec![c.constant_val().type_.clone()];
            match c {
                ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
                ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
                ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
                _ => {}
            }
            for e in exprs {
                let mut stack = vec![e];
                while let Some(cur) = stack.pop() {
                    match cur.node() {
                        fln_core::expr::ExprNode::Const { name: cname, .. } => {
                            if !available_consts.contains(cname) {
                                missing_by_module
                                    .entry(*name)
                                    .or_default()
                                    .insert((c.name().clone(), cname.clone()));
                            }
                        }
                        fln_core::expr::ExprNode::App { f, a } => {
                            stack.push(f.clone());
                            stack.push(a.clone());
                        }
                        fln_core::expr::ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | fln_core::expr::ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push(binder_type.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push(type_.clone());
                            stack.push(value.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::Proj { expr, .. } => {
                            stack.push(expr.clone());
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    for (mod_name, missing) in &missing_by_module {
        eprintln!(
            "MODULE {} HAS {} MISSING CONSTANT REFS:",
            mod_name,
            missing.len()
        );
        for (decl, needed) in missing.iter().take(10) {
            eprintln!(
                "  decl {} needs {}",
                decl.to_display_string(),
                needed.to_display_string()
            );
        }
    }
    assert!(
        missing_by_module.is_empty(),
        "No candidates should have missing constant references!"
    );

    assert_eq!(total_decls, 6044);
    eprintln!(
        "ALL 38 MODULES ({total_decls} TOTAL DECLARATIONS) HAVE STRICTLY SATISFIED IMPORTS AND ZERO MISSING CONSTANTS!"
    );
}

#[test]
fn preflight_candidate_56_modules() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
        "Init/Control/Lawful/MonadLift/Basic",
        "Init/Data/PLift",
        "Init/Data/ULift",
        "Init/Data/Zero",
        "Init/Data/Cast",
        "Init/Data/Option/Coe",
        "Init/Data/LawfulHashable",
        "Init/Data/Array/Set",
        "Init/Data/Slice/Basic",
        "Init/Data/Order/Classes",
        "Init/Dynamic",
        "Init/Try",
        "Init/Data/NeZero",
        "Init/Syntax",
        "Init/Grind/Annotated",
        "Init/Grind/Attr",
        "Init/Grind/Lint",
        "Init/Internal/Order/Tactic",
        "Init/Sym/DSimp/DSimprocDSL",
        "Init/Sym/Simp/SimprocDSL",
        "Init/SimpLemmas",
        "Init/Grind/Interactive",
        "Init/Grind/Tactics",
        "Init/Data/Option/Basic",
        "Init/Data/Nat/Basic",
    ];

    let candidate_modules = [
        "Init/Control/Option",
        "Init/Data/BitVec/BasicAux",
        "Init/Data/Int/Basic",
        "Init/Data/List/Notation",
        "Init/Data/Option/Instances",
        "Init/Grind/Cases",
        "Init/WF",
        "Init/WFTactics",
        "Init/MetaTypes",
        "Init/Control/Do",
        "Init/Data/Nat/Div/Basic",
        "Init/Data/List/Basic",
        "Init/Data/ByteArray/Bootstrap",
        "Init/Data/Int/DivMod/Basic",
        "Init/Data/List/Scan/Basic",
        "Init/Data/List/ToArrayImpl",
        "Init/Data/Nat/Bitwise/Basic",
        "Init/Task",
    ];

    let mut set_of_all = std::collections::BTreeSet::new();
    for name in base_modules.iter().chain(candidate_modules.iter()) {
        let fln_name = fln_core::name::Name::from_components(name.split('/'));
        set_of_all.insert(fln_name);
    }

    let mut available_consts: std::collections::BTreeMap<fln_core::name::Name, &str> =
        std::collections::BTreeMap::new();
    let mut total_decls = 0;
    for name in &base_modules {
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        total_decls += m.constants.len();
        for c in &m.constants {
            available_consts.insert(c.name().clone(), *name);
        }
    }

    let mut candidate_decl_counts = Vec::new();
    let mut duplicates = Vec::new();
    for name in &candidate_modules {
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        total_decls += m.constants.len();
        candidate_decl_counts.push((*name, m.constants.len()));
        eprintln!(
            "Checking candidate {}: {} declarations",
            name,
            m.constants.len()
        );
        for imp in &m.module.imports {
            eprintln!("  imports: {}", imp.module.to_display_string());
            assert!(
                set_of_all.contains(&imp.module),
                "Candidate {} imports {} which is not available!",
                name,
                imp.module.to_display_string()
            );
        }
        for c in &m.constants {
            if let Some(prev_mod) = available_consts.get(c.name()) {
                eprintln!(
                    "DUPLICATE CONSTANT in {name}: {} (previously in {})",
                    c.name().to_display_string(),
                    prev_mod
                );
                duplicates.push((*name, c.name().to_display_string(), *prev_mod));
            }
            available_consts.insert(c.name().clone(), *name);
        }
    }
    assert!(
        duplicates.is_empty(),
        "No duplicate constants allowed: {duplicates:?}"
    );

    let mut missing_by_module: std::collections::BTreeMap<
        &str,
        std::collections::BTreeSet<(fln_core::name::Name, fln_core::name::Name)>,
    > = std::collections::BTreeMap::new();
    for name in &candidate_modules {
        let m = load(name);
        for c in &m.constants {
            let mut exprs = vec![c.constant_val().type_.clone()];
            match c {
                ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
                ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
                ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
                _ => {}
            }
            for e in exprs {
                let mut stack = vec![e];
                while let Some(cur) = stack.pop() {
                    match cur.node() {
                        fln_core::expr::ExprNode::Const { name: cname, .. } => {
                            if !available_consts.contains_key(cname) {
                                missing_by_module
                                    .entry(*name)
                                    .or_default()
                                    .insert((c.name().clone(), cname.clone()));
                            }
                        }
                        fln_core::expr::ExprNode::App { f, a } => {
                            stack.push(f.clone());
                            stack.push(a.clone());
                        }
                        fln_core::expr::ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | fln_core::expr::ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push(binder_type.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push(type_.clone());
                            stack.push(value.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::Proj { expr, .. } => {
                            stack.push(expr.clone());
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    for (mod_name, missing) in &missing_by_module {
        eprintln!(
            "MODULE {} HAS {} MISSING CONSTANT REFS:",
            mod_name,
            missing.len()
        );
        for (decl, needed) in missing.iter().take(10) {
            eprintln!(
                "  decl {} needs {}",
                decl.to_display_string(),
                needed.to_display_string()
            );
        }
    }
    assert!(
        missing_by_module.is_empty(),
        "No candidates should have missing constant references!"
    );

    eprintln!("\nCandidate declaration counts:");
    for (name, count) in candidate_decl_counts {
        eprintln!("  {name}: {count}");
    }
    assert_eq!(total_decls, 7824);
    eprintln!(
        "ALL 18 CANDIDATE MODULES HAVE STRICTLY SATISFIED IMPORTS AND ZERO MISSING CONSTANTS! (Total declarations: {total_decls})"
    );
}

#[test]
fn preflight_candidate_59_modules() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
        "Init/Control/Lawful/MonadLift/Basic",
        "Init/Data/PLift",
        "Init/Data/ULift",
        "Init/Data/Zero",
        "Init/Data/Cast",
        "Init/Data/Option/Coe",
        "Init/Data/LawfulHashable",
        "Init/Data/Array/Set",
        "Init/Data/Slice/Basic",
        "Init/Data/Order/Classes",
        "Init/Dynamic",
        "Init/Try",
        "Init/Data/NeZero",
        "Init/Syntax",
        "Init/Grind/Annotated",
        "Init/Grind/Attr",
        "Init/Grind/Lint",
        "Init/Internal/Order/Tactic",
        "Init/Sym/DSimp/DSimprocDSL",
        "Init/Sym/Simp/SimprocDSL",
        "Init/SimpLemmas",
        "Init/Grind/Interactive",
        "Init/Grind/Tactics",
        "Init/Data/Option/Basic",
        "Init/Data/Nat/Basic",
        "Init/Control/Option",
        "Init/Data/BitVec/BasicAux",
        "Init/Data/Int/Basic",
        "Init/Data/List/Notation",
        "Init/Data/Option/Instances",
        "Init/Grind/Cases",
        "Init/WF",
        "Init/WFTactics",
        "Init/MetaTypes",
        "Init/Control/Do",
        "Init/Data/Nat/Div/Basic",
        "Init/Data/List/Basic",
        "Init/Data/ByteArray/Bootstrap",
        "Init/Data/Int/DivMod/Basic",
        "Init/Data/List/Scan/Basic",
        "Init/Data/List/ToArrayImpl",
        "Init/Data/Nat/Bitwise/Basic",
        "Init/Task",
    ];

    let candidate_modules = [
        "Init/Data/Fin/Basic",
        "Init/Data/Int/Bitwise/Basic",
        "Init/Grind/Config",
    ];

    let mut set_of_all = std::collections::BTreeSet::new();
    for name in base_modules.iter().chain(candidate_modules.iter()) {
        let fln_name = fln_core::name::Name::from_components(name.split('/'));
        set_of_all.insert(fln_name);
    }

    let mut available_consts: std::collections::BTreeMap<fln_core::name::Name, &str> =
        std::collections::BTreeMap::new();
    let mut total_decls = 0;
    for name in &base_modules {
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        total_decls += m.constants.len();
        for c in &m.constants {
            available_consts.insert(c.name().clone(), *name);
        }
    }

    let mut candidate_decl_counts = Vec::new();
    let mut duplicates = Vec::new();
    for name in &candidate_modules {
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        total_decls += m.constants.len();
        candidate_decl_counts.push((*name, m.constants.len()));
        eprintln!(
            "Checking candidate {}: {} declarations",
            name,
            m.constants.len()
        );
        for imp in &m.module.imports {
            eprintln!("  imports: {}", imp.module.to_display_string());
            assert!(
                set_of_all.contains(&imp.module),
                "Candidate {} imports {} which is not available!",
                name,
                imp.module.to_display_string()
            );
        }
        for c in &m.constants {
            if let Some(prev_mod) = available_consts.get(c.name()) {
                eprintln!(
                    "DUPLICATE CONSTANT in {name}: {} (previously in {})",
                    c.name().to_display_string(),
                    prev_mod
                );
                duplicates.push((*name, c.name().to_display_string(), *prev_mod));
            }
            available_consts.insert(c.name().clone(), *name);
        }
    }
    assert!(
        duplicates.is_empty(),
        "No duplicate constants allowed: {duplicates:?}"
    );

    let mut missing_by_module: std::collections::BTreeMap<
        &str,
        std::collections::BTreeSet<(fln_core::name::Name, fln_core::name::Name)>,
    > = std::collections::BTreeMap::new();
    for name in &candidate_modules {
        let m = load(name);
        for c in &m.constants {
            let mut exprs = vec![c.constant_val().type_.clone()];
            match c {
                ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
                ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
                ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
                _ => {}
            }
            for e in exprs {
                let mut stack = vec![e];
                while let Some(cur) = stack.pop() {
                    match cur.node() {
                        fln_core::expr::ExprNode::Const { name: cname, .. } => {
                            if !available_consts.contains_key(cname) {
                                missing_by_module
                                    .entry(*name)
                                    .or_default()
                                    .insert((c.name().clone(), cname.clone()));
                            }
                        }
                        fln_core::expr::ExprNode::App { f, a } => {
                            stack.push(f.clone());
                            stack.push(a.clone());
                        }
                        fln_core::expr::ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | fln_core::expr::ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push(binder_type.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push(type_.clone());
                            stack.push(value.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::Proj { expr, .. } => {
                            stack.push(expr.clone());
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    for (mod_name, missing) in &missing_by_module {
        eprintln!(
            "MODULE {} HAS {} MISSING CONSTANT REFS:",
            mod_name,
            missing.len()
        );
        for (decl, needed) in missing.iter().take(10) {
            eprintln!(
                "  decl {} needs {}",
                decl.to_display_string(),
                needed.to_display_string()
            );
        }
    }
    assert!(
        missing_by_module.is_empty(),
        "No candidates should have missing constant references!"
    );

    eprintln!("\nCandidate declaration counts:");
    for (name, count) in candidate_decl_counts {
        eprintln!("  {name}: {count}");
    }
    assert_eq!(total_decls, 8420);
    eprintln!(
        "ALL CANDIDATE MODULES HAVE STRICTLY SATISFIED IMPORTS AND ZERO MISSING CONSTANTS! (Total declarations: {total_decls})"
    );
}

#[test]
fn preflight_candidate_60_modules() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
        "Init/Control/Lawful/MonadLift/Basic",
        "Init/Data/PLift",
        "Init/Data/ULift",
        "Init/Data/Zero",
        "Init/Data/Cast",
        "Init/Data/Option/Coe",
        "Init/Data/LawfulHashable",
        "Init/Data/Array/Set",
        "Init/Data/Slice/Basic",
        "Init/Data/Order/Classes",
        "Init/Dynamic",
        "Init/Try",
        "Init/Data/NeZero",
        "Init/Syntax",
        "Init/Grind/Annotated",
        "Init/Grind/Attr",
        "Init/Grind/Lint",
        "Init/Internal/Order/Tactic",
        "Init/Sym/DSimp/DSimprocDSL",
        "Init/Sym/Simp/SimprocDSL",
        "Init/SimpLemmas",
        "Init/Grind/Interactive",
        "Init/Grind/Tactics",
        "Init/Data/Option/Basic",
        "Init/Data/Nat/Basic",
        "Init/Control/Option",
        "Init/Data/BitVec/BasicAux",
        "Init/Data/Int/Basic",
        "Init/Data/List/Notation",
        "Init/Data/Option/Instances",
        "Init/Grind/Cases",
        "Init/WF",
        "Init/WFTactics",
        "Init/MetaTypes",
        "Init/Control/Do",
        "Init/Data/Nat/Div/Basic",
        "Init/Data/List/Basic",
        "Init/Data/ByteArray/Bootstrap",
        "Init/Data/Int/DivMod/Basic",
        "Init/Data/List/Scan/Basic",
        "Init/Data/List/ToArrayImpl",
        "Init/Data/Nat/Bitwise/Basic",
        "Init/Task",
        "Init/Data/Fin/Basic",
        "Init/Data/Int/Bitwise/Basic",
        "Init/Grind/Config",
    ];

    let candidate_modules = ["Init/Data/UInt/BasicAux"];

    let mut set_of_all = std::collections::BTreeSet::new();
    for name in base_modules.iter().chain(candidate_modules.iter()) {
        let fln_name = fln_core::name::Name::from_components(name.split('/'));
        set_of_all.insert(fln_name);
    }

    let mut available_consts: std::collections::BTreeMap<fln_core::name::Name, &str> =
        std::collections::BTreeMap::new();
    let mut total_decls = 0;
    for name in &base_modules {
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        total_decls += m.constants.len();
        for c in &m.constants {
            available_consts.insert(c.name().clone(), *name);
        }
    }

    let mut candidate_decl_counts = Vec::new();
    let mut duplicates = Vec::new();
    for name in &candidate_modules {
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        total_decls += m.constants.len();
        candidate_decl_counts.push((*name, m.constants.len()));
        eprintln!(
            "Checking candidate {}: {} declarations",
            name,
            m.constants.len()
        );
        for imp in &m.module.imports {
            eprintln!("  imports: {}", imp.module.to_display_string());
            assert!(
                set_of_all.contains(&imp.module),
                "Candidate {} imports {} which is not available!",
                name,
                imp.module.to_display_string()
            );
        }
        for c in &m.constants {
            if let Some(prev_mod) = available_consts.get(c.name()) {
                eprintln!(
                    "DUPLICATE CONSTANT in {name}: {} (previously in {})",
                    c.name().to_display_string(),
                    prev_mod
                );
                duplicates.push((*name, c.name().to_display_string(), *prev_mod));
            }
            available_consts.insert(c.name().clone(), *name);
        }
    }
    assert!(
        duplicates.is_empty(),
        "No duplicate constants allowed: {duplicates:?}"
    );

    let mut missing_by_module: std::collections::BTreeMap<
        &str,
        std::collections::BTreeSet<(fln_core::name::Name, fln_core::name::Name)>,
    > = std::collections::BTreeMap::new();
    for name in &candidate_modules {
        let m = load(name);
        for c in &m.constants {
            let mut exprs = vec![c.constant_val().type_.clone()];
            match c {
                ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
                ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
                ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
                _ => {}
            }
            for e in exprs {
                let mut stack = vec![e];
                while let Some(cur) = stack.pop() {
                    match cur.node() {
                        fln_core::expr::ExprNode::Const { name: cname, .. } => {
                            if !available_consts.contains_key(cname) {
                                missing_by_module
                                    .entry(*name)
                                    .or_default()
                                    .insert((c.name().clone(), cname.clone()));
                            }
                        }
                        fln_core::expr::ExprNode::App { f, a } => {
                            stack.push(f.clone());
                            stack.push(a.clone());
                        }
                        fln_core::expr::ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | fln_core::expr::ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push(binder_type.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push(type_.clone());
                            stack.push(value.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::Proj { expr, .. } => {
                            stack.push(expr.clone());
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    assert!(
        missing_by_module.is_empty(),
        "No candidates should have missing constant references!"
    );

    for (name, count) in candidate_decl_counts {
        eprintln!("  {name}: {count}");
    }
    assert_eq!(total_decls, 8504);
    eprintln!(
        "ALL 60 CANDIDATE MODULES HAVE STRICTLY SATISFIED IMPORTS AND ZERO MISSING CONSTANTS! (Total declarations: {total_decls})"
    );
}

#[test]
fn preflight_candidate_63_modules() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load = |name: &str| {
        let base = lib.join(format!("{name}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        let limits =
            OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
        fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
            .expect("decode")
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
        "Init/Control/Lawful/MonadLift/Basic",
        "Init/Data/PLift",
        "Init/Data/ULift",
        "Init/Data/Zero",
        "Init/Data/Cast",
        "Init/Data/Option/Coe",
        "Init/Data/LawfulHashable",
        "Init/Data/Array/Set",
        "Init/Data/Slice/Basic",
        "Init/Data/Order/Classes",
        "Init/Dynamic",
        "Init/Try",
        "Init/Data/NeZero",
        "Init/Syntax",
        "Init/Grind/Annotated",
        "Init/Grind/Attr",
        "Init/Grind/Lint",
        "Init/Internal/Order/Tactic",
        "Init/Sym/DSimp/DSimprocDSL",
        "Init/Sym/Simp/SimprocDSL",
        "Init/SimpLemmas",
        "Init/Grind/Interactive",
        "Init/Grind/Tactics",
        "Init/Data/Option/Basic",
        "Init/Data/Nat/Basic",
        "Init/Control/Option",
        "Init/Data/BitVec/BasicAux",
        "Init/Data/Int/Basic",
        "Init/Data/List/Notation",
        "Init/Data/Option/Instances",
        "Init/Grind/Cases",
        "Init/WF",
        "Init/WFTactics",
        "Init/MetaTypes",
        "Init/Control/Do",
        "Init/Data/Nat/Div/Basic",
        "Init/Data/List/Basic",
        "Init/Data/ByteArray/Bootstrap",
        "Init/Data/Int/DivMod/Basic",
        "Init/Data/List/Scan/Basic",
        "Init/Data/List/ToArrayImpl",
        "Init/Data/Nat/Bitwise/Basic",
        "Init/Task",
        "Init/Data/Fin/Basic",
        "Init/Data/Int/Bitwise/Basic",
        "Init/Grind/Config",
        "Init/Data/UInt/BasicAux",
    ];

    let candidate_modules = ["Init/ByCases", "Init/Data/Function", "Init/MethodSpecsSimp"];
    let base_modules = complete_base(&base_modules, &candidate_modules);

    let mut set_of_all = std::collections::BTreeSet::new();
    for name in base_modules.iter().chain(candidate_modules.iter()) {
        let fln_name = fln_core::name::Name::from_components(name.split('/'));
        set_of_all.insert(fln_name);
    }

    let mut available_consts: std::collections::BTreeMap<fln_core::name::Name, &str> =
        std::collections::BTreeMap::new();
    let mut total_decls = 0;
    for name in &base_modules {
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        total_decls += m.constants.len();
        for c in &m.constants {
            available_consts.insert(c.name().clone(), *name);
        }
    }

    let mut candidate_decl_counts = Vec::new();
    let mut duplicates = Vec::new();
    for name in &candidate_modules {
        let m = load(name);
        verify_decoded(&module_name(name), &m);
        total_decls += m.constants.len();
        candidate_decl_counts.push((*name, m.constants.len()));
        eprintln!(
            "Checking candidate {name}: {} declarations",
            m.constants.len()
        );
        for imp in &m.module.imports {
            eprintln!("  imports: {}", imp.module.to_display_string());
            assert!(
                set_of_all.contains(&imp.module),
                "Candidate {name} imports {} which is not available!",
                imp.module.to_display_string()
            );
        }
        for c in &m.constants {
            if let Some(prev_mod) = available_consts.get(c.name()) {
                if c.name().to_display_string() == "ite.congr_simp" {
                    eprintln!(
                        "BENIGN KNOWN REPEAT in {name}: {} (previously in {prev_mod})",
                        c.name().to_display_string()
                    );
                } else {
                    eprintln!(
                        "DUPLICATE CONSTANT in {name}: {} (previously in {prev_mod})",
                        c.name().to_display_string()
                    );
                    duplicates.push((*name, c.name().to_display_string(), *prev_mod));
                }
            }
            available_consts.insert(c.name().clone(), *name);
        }
    }
    assert!(
        duplicates.is_empty(),
        "No unexpected duplicate constants allowed: {duplicates:?}"
    );

    let mut missing_by_module: std::collections::BTreeMap<
        &str,
        std::collections::BTreeSet<(fln_core::name::Name, fln_core::name::Name)>,
    > = std::collections::BTreeMap::new();
    for name in &candidate_modules {
        let m = load(name);
        for c in &m.constants {
            let mut exprs = vec![c.constant_val().type_.clone()];
            match c {
                ConstantInfo::Thm(t) => exprs.push(t.value.clone()),
                ConstantInfo::Defn(d) => exprs.push(d.value.clone()),
                ConstantInfo::Ctor(ctor) => exprs.push(ctor.base.type_.clone()),
                _ => {}
            }
            for e in exprs {
                let mut stack = vec![e];
                while let Some(cur) = stack.pop() {
                    match cur.node() {
                        fln_core::expr::ExprNode::Const { name: cname, .. } => {
                            if !available_consts.contains_key(cname) {
                                missing_by_module
                                    .entry(*name)
                                    .or_default()
                                    .insert((c.name().clone(), cname.clone()));
                            }
                        }
                        fln_core::expr::ExprNode::App { f, a } => {
                            stack.push(f.clone());
                            stack.push(a.clone());
                        }
                        fln_core::expr::ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | fln_core::expr::ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push(binder_type.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push(type_.clone());
                            stack.push(value.clone());
                            stack.push(body.clone());
                        }
                        fln_core::expr::ExprNode::Proj { expr, .. } => {
                            stack.push(expr.clone());
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    assert!(
        missing_by_module.is_empty(),
        "No candidates should have missing constant references!"
    );

    for (name, count) in candidate_decl_counts {
        eprintln!("  {name}: {count}");
    }
    assert_eq!(set_of_all.len(), 78);
    assert_eq!(total_decls, 10900);
    eprintln!(
        "Checked imports and references for 63 seeds plus 15 additional modules ({total_decls} declarations)"
    );
}

#[test]
fn diagnose_candidate_modules() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let base_modules = [
        "Init/Prelude",
        "Init/Coe",
        "Init/Notation",
        "Init/Tactics",
        "Init/SizeOf",
        "Init/Core",
        "Init/BinderNameHint",
        "Init/Control/MonadAttach",
        "Init/Control/Basic",
        "Init/Control/Id",
        "Init/Control/Except",
        "Init/Control/Reader",
        "Init/Control/State",
        "Init/Control/Lawful/MonadLift/Basic",
        "Init/Data/PLift",
        "Init/Data/ULift",
        "Init/Data/Zero",
        "Init/Data/Cast",
        "Init/Data/Option/Coe",
        "Init/Data/LawfulHashable",
        "Init/Data/Array/Set",
        "Init/Data/Slice/Basic",
        "Init/Data/Order/Classes",
        "Init/Dynamic",
        "Init/Try",
        "Init/Data/NeZero",
        "Init/Syntax",
        "Init/Grind/Annotated",
        "Init/Grind/Attr",
        "Init/Grind/Lint",
        "Init/Internal/Order/Tactic",
        "Init/Sym/DSimp/DSimprocDSL",
        "Init/Sym/Simp/SimprocDSL",
        "Init/SimpLemmas",
        "Init/Grind/Interactive",
        "Init/Grind/Tactics",
        "Init/Data/Option/Basic",
        "Init/Data/Nat/Basic",
        "Init/Control/Option",
        "Init/Data/BitVec/BasicAux",
        "Init/Data/Int/Basic",
        "Init/Data/List/Notation",
        "Init/Data/Option/Instances",
        "Init/Grind/Cases",
        "Init/WF",
        "Init/WFTactics",
        "Init/MetaTypes",
        "Init/Control/Do",
        "Init/Data/Nat/Div/Basic",
        "Init/Data/List/Basic",
        "Init/Data/ByteArray/Bootstrap",
        "Init/Data/Int/DivMod/Basic",
        "Init/Data/List/Scan/Basic",
        "Init/Data/List/ToArrayImpl",
        "Init/Data/Nat/Bitwise/Basic",
        "Init/Task",
        "Init/Data/Fin/Basic",
        "Init/Data/Int/Bitwise/Basic",
        "Init/Grind/Config",
        "Init/Data/UInt/BasicAux",
        "Init/ByCases",
        "Init/Data/Function",
        "Init/MethodSpecsSimp",
    ];

    let mut known: std::collections::BTreeSet<fln_core::name::Name> =
        std::collections::BTreeSet::new();
    for name in &base_modules {
        known.insert(fln_core::name::Name::from_components(name.split('/')));
    }

    let init_dir = lib.join("Init");
    let mut olean_files = Vec::new();
    fn visit_dir(dir: &std::path::Path, files: &mut Vec<std::path::PathBuf>) {
        if let Ok(entries) = std::fs::read_dir(dir) {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.is_dir() {
                    visit_dir(&path, files);
                } else if path.extension().and_then(|s| s.to_str()) == Some("olean") {
                    files.push(path);
                }
            }
        }
    }
    visit_dir(&init_dir, &mut olean_files);
    olean_files.sort();

    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));

    let mut immediate_candidates = Vec::new();
    for path in &olean_files {
        let rel = path.strip_prefix(&lib).unwrap().with_extension("");
        let components: Vec<&str> = rel.iter().map(|s| s.to_str().unwrap()).collect();
        let fln_name = fln_core::name::Name::from_components(components);
        if known.contains(&fln_name) {
            continue;
        }

        let exported = match std::fs::read(path) {
            Ok(bytes) => bytes,
            Err(_) => continue,
        };
        let server = std::fs::read(path.with_extension("olean.server")).unwrap_or_default();
        let private = std::fs::read(path.with_extension("olean.private")).unwrap_or_default();
        if let Ok(decoded) =
            fln::decode_olean_module_artifacts(&exported, &server, &private, limits.decode)
        {
            let mut all_imports_satisfied = true;
            let mut missing_imports = Vec::new();
            for imp in &decoded.module.imports {
                if !known.contains(&imp.module) {
                    all_imports_satisfied = false;
                    missing_imports.push(imp.module.to_display_string());
                }
            }
            if all_imports_satisfied {
                let rel_slash = rel.to_str().unwrap().to_string();
                immediate_candidates.push((
                    rel_slash,
                    fln_name.to_display_string(),
                    decoded.constants.len(),
                ));
            }
        }
    }
    eprintln!("\n=== IMMEDIATE CANDIDATE MODULES (ALL IMPORTS SATISFIED BY CURRENT 63) ===");
    for (rel_path, name, count) in &immediate_candidates {
        eprintln!(
            "  Candidate: {} ({}) with {} declarations",
            rel_path, name, count
        );
    }
}

#[test]
fn pinned_init_prelude_coe_notation_tactics_sizeof_council_run() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let prelude_base = lib.join("Init/Prelude.olean");
    let prelude_exported = std::fs::read(&prelude_base).expect("read exported Prelude");
    let prelude_server =
        std::fs::read(prelude_base.with_extension("olean.server")).expect("read Prelude server");
    let prelude_private =
        std::fs::read(prelude_base.with_extension("olean.private")).expect("read Prelude private");

    let coe_base = lib.join("Init/Coe.olean");
    let coe_exported = std::fs::read(&coe_base).expect("read exported Coe");
    let coe_server =
        std::fs::read(coe_base.with_extension("olean.server")).expect("read Coe server");
    let coe_private =
        std::fs::read(coe_base.with_extension("olean.private")).expect("read Coe private");

    let notation_base = lib.join("Init/Notation.olean");
    let notation_exported = std::fs::read(&notation_base).expect("read exported Notation");
    let notation_server =
        std::fs::read(notation_base.with_extension("olean.server")).expect("read Notation server");
    let notation_private = std::fs::read(notation_base.with_extension("olean.private"))
        .expect("read Notation private");

    let tactics_base = lib.join("Init/Tactics.olean");
    let tactics_exported = std::fs::read(&tactics_base).expect("read exported Tactics");
    let tactics_server =
        std::fs::read(tactics_base.with_extension("olean.server")).expect("read Tactics server");
    let tactics_private =
        std::fs::read(tactics_base.with_extension("olean.private")).expect("read Tactics private");

    let sizeof_base = lib.join("Init/SizeOf.olean");
    let sizeof_exported = std::fs::read(&sizeof_base).expect("read exported SizeOf");
    let sizeof_server =
        std::fs::read(sizeof_base.with_extension("olean.server")).expect("read SizeOf server");
    let sizeof_private =
        std::fs::read(sizeof_base.with_extension("olean.private")).expect("read SizeOf private");

    let prelude_name = fln_core::name::Name::from_components(["Init", "Prelude"]);
    let coe_name = fln_core::name::Name::from_components(["Init", "Coe"]);
    let notation_name = fln_core::name::Name::from_components(["Init", "Notation"]);
    let tactics_name = fln_core::name::Name::from_components(["Init", "Tactics"]);
    let sizeof_name = fln_core::name::Name::from_components(["Init", "SizeOf"]);

    let modules = [
        fln::OleanModuleInput {
            name: &prelude_name,
            artifact: &prelude_exported,
            server_artifact: Some(&prelude_server),
            private_artifact: Some(&prelude_private),
        },
        fln::OleanModuleInput {
            name: &coe_name,
            artifact: &coe_exported,
            server_artifact: Some(&coe_server),
            private_artifact: Some(&coe_private),
        },
        fln::OleanModuleInput {
            name: &notation_name,
            artifact: &notation_exported,
            server_artifact: Some(&notation_server),
            private_artifact: Some(&notation_private),
        },
        fln::OleanModuleInput {
            name: &tactics_name,
            artifact: &tactics_exported,
            server_artifact: Some(&tactics_server),
            private_artifact: Some(&tactics_private),
        },
        fln::OleanModuleInput {
            name: &sizeof_name,
            artifact: &sizeof_exported,
            server_artifact: Some(&sizeof_server),
            private_artifact: Some(&sizeof_private),
        },
    ];

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let result = engine.check_olean_modules(&modules, &KVMap::new(), limits);
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!("COMPLETE: checked {} modules!", checked.modules.len());
            for m in &checked.modules {
                eprintln!(
                    "  module {}: {} declarations",
                    m.name.to_display_string(),
                    m.declarations.len()
                );
            }
            assert_eq!(checked.modules.len(), 5);
            verify_modules(&modules, &checked.modules);
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}

#[test]
fn pinned_init_prelude_coe_notation_tactics_sizeof_core_council_run() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let prelude_base = lib.join("Init/Prelude.olean");
    let prelude_exported = std::fs::read(&prelude_base).expect("read exported Prelude");
    let prelude_server =
        std::fs::read(prelude_base.with_extension("olean.server")).expect("read Prelude server");
    let prelude_private =
        std::fs::read(prelude_base.with_extension("olean.private")).expect("read Prelude private");

    let coe_base = lib.join("Init/Coe.olean");
    let coe_exported = std::fs::read(&coe_base).expect("read exported Coe");
    let coe_server =
        std::fs::read(coe_base.with_extension("olean.server")).expect("read Coe server");
    let coe_private =
        std::fs::read(coe_base.with_extension("olean.private")).expect("read Coe private");

    let notation_base = lib.join("Init/Notation.olean");
    let notation_exported = std::fs::read(&notation_base).expect("read exported Notation");
    let notation_server =
        std::fs::read(notation_base.with_extension("olean.server")).expect("read Notation server");
    let notation_private = std::fs::read(notation_base.with_extension("olean.private"))
        .expect("read Notation private");

    let tactics_base = lib.join("Init/Tactics.olean");
    let tactics_exported = std::fs::read(&tactics_base).expect("read exported Tactics");
    let tactics_server =
        std::fs::read(tactics_base.with_extension("olean.server")).expect("read Tactics server");
    let tactics_private =
        std::fs::read(tactics_base.with_extension("olean.private")).expect("read Tactics private");

    let sizeof_base = lib.join("Init/SizeOf.olean");
    let sizeof_exported = std::fs::read(&sizeof_base).expect("read exported SizeOf");
    let sizeof_server =
        std::fs::read(sizeof_base.with_extension("olean.server")).expect("read SizeOf server");
    let sizeof_private =
        std::fs::read(sizeof_base.with_extension("olean.private")).expect("read SizeOf private");

    let core_base = lib.join("Init/Core.olean");
    let core_exported = std::fs::read(&core_base).expect("read exported Core");
    let core_server =
        std::fs::read(core_base.with_extension("olean.server")).expect("read Core server");
    let core_private =
        std::fs::read(core_base.with_extension("olean.private")).expect("read Core private");

    let prelude_name = fln_core::name::Name::from_components(["Init", "Prelude"]);
    let coe_name = fln_core::name::Name::from_components(["Init", "Coe"]);
    let notation_name = fln_core::name::Name::from_components(["Init", "Notation"]);
    let tactics_name = fln_core::name::Name::from_components(["Init", "Tactics"]);
    let sizeof_name = fln_core::name::Name::from_components(["Init", "SizeOf"]);
    let core_name = fln_core::name::Name::from_components(["Init", "Core"]);

    let modules = [
        fln::OleanModuleInput {
            name: &prelude_name,
            artifact: &prelude_exported,
            server_artifact: Some(&prelude_server),
            private_artifact: Some(&prelude_private),
        },
        fln::OleanModuleInput {
            name: &coe_name,
            artifact: &coe_exported,
            server_artifact: Some(&coe_server),
            private_artifact: Some(&coe_private),
        },
        fln::OleanModuleInput {
            name: &notation_name,
            artifact: &notation_exported,
            server_artifact: Some(&notation_server),
            private_artifact: Some(&notation_private),
        },
        fln::OleanModuleInput {
            name: &tactics_name,
            artifact: &tactics_exported,
            server_artifact: Some(&tactics_server),
            private_artifact: Some(&tactics_private),
        },
        fln::OleanModuleInput {
            name: &sizeof_name,
            artifact: &sizeof_exported,
            server_artifact: Some(&sizeof_server),
            private_artifact: Some(&sizeof_private),
        },
        fln::OleanModuleInput {
            name: &core_name,
            artifact: &core_exported,
            server_artifact: Some(&core_server),
            private_artifact: Some(&core_private),
        },
    ];

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let result = engine.check_olean_modules(&modules, &KVMap::new(), limits);
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!("COMPLETE: checked {} modules!", checked.modules.len());
            for m in &checked.modules {
                eprintln!(
                    "  module {}: {} declarations",
                    m.name.to_display_string(),
                    m.declarations.len()
                );
            }
            assert_eq!(checked.modules.len(), 6);
            verify_modules(&modules, &checked.modules);
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}

#[test]
fn pinned_init_prelude_coe_notation_tactics_bindernamehint_council_run() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let prelude_base = lib.join("Init/Prelude.olean");
    let prelude_exported = std::fs::read(&prelude_base).expect("read exported Prelude");
    let prelude_server =
        std::fs::read(prelude_base.with_extension("olean.server")).expect("read Prelude server");
    let prelude_private =
        std::fs::read(prelude_base.with_extension("olean.private")).expect("read Prelude private");

    let coe_base = lib.join("Init/Coe.olean");
    let coe_exported = std::fs::read(&coe_base).expect("read exported Coe");
    let coe_server =
        std::fs::read(coe_base.with_extension("olean.server")).expect("read Coe server");
    let coe_private =
        std::fs::read(coe_base.with_extension("olean.private")).expect("read Coe private");

    let notation_base = lib.join("Init/Notation.olean");
    let notation_exported = std::fs::read(&notation_base).expect("read exported Notation");
    let notation_server =
        std::fs::read(notation_base.with_extension("olean.server")).expect("read Notation server");
    let notation_private = std::fs::read(notation_base.with_extension("olean.private"))
        .expect("read Notation private");

    let tactics_base = lib.join("Init/Tactics.olean");
    let tactics_exported = std::fs::read(&tactics_base).expect("read exported Tactics");
    let tactics_server =
        std::fs::read(tactics_base.with_extension("olean.server")).expect("read Tactics server");
    let tactics_private =
        std::fs::read(tactics_base.with_extension("olean.private")).expect("read Tactics private");

    let bnh_base = lib.join("Init/BinderNameHint.olean");
    let bnh_exported = std::fs::read(&bnh_base).expect("read exported BinderNameHint");
    let bnh_server =
        std::fs::read(bnh_base.with_extension("olean.server")).expect("read BinderNameHint server");
    let bnh_private = std::fs::read(bnh_base.with_extension("olean.private"))
        .expect("read BinderNameHint private");

    let prelude_name = fln_core::name::Name::from_components(["Init", "Prelude"]);
    let coe_name = fln_core::name::Name::from_components(["Init", "Coe"]);
    let notation_name = fln_core::name::Name::from_components(["Init", "Notation"]);
    let tactics_name = fln_core::name::Name::from_components(["Init", "Tactics"]);
    let bnh_name = fln_core::name::Name::from_components(["Init", "BinderNameHint"]);

    let modules = [
        fln::OleanModuleInput {
            name: &prelude_name,
            artifact: &prelude_exported,
            server_artifact: Some(&prelude_server),
            private_artifact: Some(&prelude_private),
        },
        fln::OleanModuleInput {
            name: &coe_name,
            artifact: &coe_exported,
            server_artifact: Some(&coe_server),
            private_artifact: Some(&coe_private),
        },
        fln::OleanModuleInput {
            name: &notation_name,
            artifact: &notation_exported,
            server_artifact: Some(&notation_server),
            private_artifact: Some(&notation_private),
        },
        fln::OleanModuleInput {
            name: &tactics_name,
            artifact: &tactics_exported,
            server_artifact: Some(&tactics_server),
            private_artifact: Some(&tactics_private),
        },
        fln::OleanModuleInput {
            name: &bnh_name,
            artifact: &bnh_exported,
            server_artifact: Some(&bnh_server),
            private_artifact: Some(&bnh_private),
        },
    ];

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let result = engine.check_olean_modules(&modules, &KVMap::new(), limits);
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!("COMPLETE: checked {} modules!", checked.modules.len());
            for m in &checked.modules {
                eprintln!(
                    "  module {}: {} declarations",
                    m.name.to_display_string(),
                    m.declarations.len()
                );
            }
            assert_eq!(checked.modules.len(), 5);
            verify_modules(&modules, &checked.modules);
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}

#[test]
fn pinned_init_prelude_coe_notation_tactics_sizeof_core_bindernamehint_council_run() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let prelude_base = lib.join("Init/Prelude.olean");
    let prelude_exported = std::fs::read(&prelude_base).expect("read exported Prelude");
    let prelude_server =
        std::fs::read(prelude_base.with_extension("olean.server")).expect("read Prelude server");
    let prelude_private =
        std::fs::read(prelude_base.with_extension("olean.private")).expect("read Prelude private");

    let coe_base = lib.join("Init/Coe.olean");
    let coe_exported = std::fs::read(&coe_base).expect("read exported Coe");
    let coe_server =
        std::fs::read(coe_base.with_extension("olean.server")).expect("read Coe server");
    let coe_private =
        std::fs::read(coe_base.with_extension("olean.private")).expect("read Coe private");

    let notation_base = lib.join("Init/Notation.olean");
    let notation_exported = std::fs::read(&notation_base).expect("read exported Notation");
    let notation_server =
        std::fs::read(notation_base.with_extension("olean.server")).expect("read Notation server");
    let notation_private = std::fs::read(notation_base.with_extension("olean.private"))
        .expect("read Notation private");

    let tactics_base = lib.join("Init/Tactics.olean");
    let tactics_exported = std::fs::read(&tactics_base).expect("read exported Tactics");
    let tactics_server =
        std::fs::read(tactics_base.with_extension("olean.server")).expect("read Tactics server");
    let tactics_private =
        std::fs::read(tactics_base.with_extension("olean.private")).expect("read Tactics private");

    let sizeof_base = lib.join("Init/SizeOf.olean");
    let sizeof_exported = std::fs::read(&sizeof_base).expect("read exported SizeOf");
    let sizeof_server =
        std::fs::read(sizeof_base.with_extension("olean.server")).expect("read SizeOf server");
    let sizeof_private =
        std::fs::read(sizeof_base.with_extension("olean.private")).expect("read SizeOf private");

    let core_base = lib.join("Init/Core.olean");
    let core_exported = std::fs::read(&core_base).expect("read exported Core");
    let core_server =
        std::fs::read(core_base.with_extension("olean.server")).expect("read Core server");
    let core_private =
        std::fs::read(core_base.with_extension("olean.private")).expect("read Core private");

    let bnh_base = lib.join("Init/BinderNameHint.olean");
    let bnh_exported = std::fs::read(&bnh_base).expect("read exported BinderNameHint");
    let bnh_server =
        std::fs::read(bnh_base.with_extension("olean.server")).expect("read BinderNameHint server");
    let bnh_private = std::fs::read(bnh_base.with_extension("olean.private"))
        .expect("read BinderNameHint private");

    let prelude_name = fln_core::name::Name::from_components(["Init", "Prelude"]);
    let coe_name = fln_core::name::Name::from_components(["Init", "Coe"]);
    let notation_name = fln_core::name::Name::from_components(["Init", "Notation"]);
    let tactics_name = fln_core::name::Name::from_components(["Init", "Tactics"]);
    let sizeof_name = fln_core::name::Name::from_components(["Init", "SizeOf"]);
    let core_name = fln_core::name::Name::from_components(["Init", "Core"]);
    let bnh_name = fln_core::name::Name::from_components(["Init", "BinderNameHint"]);

    let modules = [
        fln::OleanModuleInput {
            name: &prelude_name,
            artifact: &prelude_exported,
            server_artifact: Some(&prelude_server),
            private_artifact: Some(&prelude_private),
        },
        fln::OleanModuleInput {
            name: &coe_name,
            artifact: &coe_exported,
            server_artifact: Some(&coe_server),
            private_artifact: Some(&coe_private),
        },
        fln::OleanModuleInput {
            name: &notation_name,
            artifact: &notation_exported,
            server_artifact: Some(&notation_server),
            private_artifact: Some(&notation_private),
        },
        fln::OleanModuleInput {
            name: &tactics_name,
            artifact: &tactics_exported,
            server_artifact: Some(&tactics_server),
            private_artifact: Some(&tactics_private),
        },
        fln::OleanModuleInput {
            name: &sizeof_name,
            artifact: &sizeof_exported,
            server_artifact: Some(&sizeof_server),
            private_artifact: Some(&sizeof_private),
        },
        fln::OleanModuleInput {
            name: &core_name,
            artifact: &core_exported,
            server_artifact: Some(&core_server),
            private_artifact: Some(&core_private),
        },
        fln::OleanModuleInput {
            name: &bnh_name,
            artifact: &bnh_exported,
            server_artifact: Some(&bnh_server),
            private_artifact: Some(&bnh_private),
        },
    ];

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let result = engine.check_olean_modules(&modules, &KVMap::new(), limits);
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!("COMPLETE: checked {} modules!", checked.modules.len());
            for m in &checked.modules {
                eprintln!(
                    "  module {}: {} declarations",
                    m.name.to_display_string(),
                    m.declarations.len()
                );
            }
            assert_eq!(checked.modules.len(), 7);
            verify_modules(&modules, &checked.modules);
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}

#[test]
fn pinned_init_control_companion_chain_council_run() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load_module = |rel_path: &str| {
        let base = lib.join(format!("{rel_path}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        (exported, server, private)
    };

    let (prelude_exp, prelude_srv, prelude_prv) = load_module("Init/Prelude");
    let (coe_exp, coe_srv, coe_prv) = load_module("Init/Coe");
    let (not_exp, not_srv, not_prv) = load_module("Init/Notation");
    let (tac_exp, tac_srv, tac_prv) = load_module("Init/Tactics");
    let (sz_exp, sz_srv, sz_prv) = load_module("Init/SizeOf");
    let (core_exp, core_srv, core_prv) = load_module("Init/Core");
    let (bnh_exp, bnh_srv, bnh_prv) = load_module("Init/BinderNameHint");
    let (ma_exp, ma_srv, ma_prv) = load_module("Init/Control/MonadAttach");
    let (bas_exp, bas_srv, bas_prv) = load_module("Init/Control/Basic");
    let (id_exp, id_srv, id_prv) = load_module("Init/Control/Id");
    let (exc_exp, exc_srv, exc_prv) = load_module("Init/Control/Except");
    let (rdr_exp, rdr_srv, rdr_prv) = load_module("Init/Control/Reader");
    let (st_exp, st_srv, st_prv) = load_module("Init/Control/State");

    let prelude_name = fln_core::name::Name::from_components(["Init", "Prelude"]);
    let coe_name = fln_core::name::Name::from_components(["Init", "Coe"]);
    let not_name = fln_core::name::Name::from_components(["Init", "Notation"]);
    let tac_name = fln_core::name::Name::from_components(["Init", "Tactics"]);
    let sz_name = fln_core::name::Name::from_components(["Init", "SizeOf"]);
    let core_name = fln_core::name::Name::from_components(["Init", "Core"]);
    let bnh_name = fln_core::name::Name::from_components(["Init", "BinderNameHint"]);
    let ma_name = fln_core::name::Name::from_components(["Init", "Control", "MonadAttach"]);
    let bas_name = fln_core::name::Name::from_components(["Init", "Control", "Basic"]);
    let id_name = fln_core::name::Name::from_components(["Init", "Control", "Id"]);
    let exc_name = fln_core::name::Name::from_components(["Init", "Control", "Except"]);
    let rdr_name = fln_core::name::Name::from_components(["Init", "Control", "Reader"]);
    let st_name = fln_core::name::Name::from_components(["Init", "Control", "State"]);

    let modules = [
        fln::OleanModuleInput {
            name: &prelude_name,
            artifact: &prelude_exp,
            server_artifact: Some(&prelude_srv),
            private_artifact: Some(&prelude_prv),
        },
        fln::OleanModuleInput {
            name: &coe_name,
            artifact: &coe_exp,
            server_artifact: Some(&coe_srv),
            private_artifact: Some(&coe_prv),
        },
        fln::OleanModuleInput {
            name: &not_name,
            artifact: &not_exp,
            server_artifact: Some(&not_srv),
            private_artifact: Some(&not_prv),
        },
        fln::OleanModuleInput {
            name: &tac_name,
            artifact: &tac_exp,
            server_artifact: Some(&tac_srv),
            private_artifact: Some(&tac_prv),
        },
        fln::OleanModuleInput {
            name: &sz_name,
            artifact: &sz_exp,
            server_artifact: Some(&sz_srv),
            private_artifact: Some(&sz_prv),
        },
        fln::OleanModuleInput {
            name: &core_name,
            artifact: &core_exp,
            server_artifact: Some(&core_srv),
            private_artifact: Some(&core_prv),
        },
        fln::OleanModuleInput {
            name: &bnh_name,
            artifact: &bnh_exp,
            server_artifact: Some(&bnh_srv),
            private_artifact: Some(&bnh_prv),
        },
        fln::OleanModuleInput {
            name: &ma_name,
            artifact: &ma_exp,
            server_artifact: Some(&ma_srv),
            private_artifact: Some(&ma_prv),
        },
        fln::OleanModuleInput {
            name: &bas_name,
            artifact: &bas_exp,
            server_artifact: Some(&bas_srv),
            private_artifact: Some(&bas_prv),
        },
        fln::OleanModuleInput {
            name: &id_name,
            artifact: &id_exp,
            server_artifact: Some(&id_srv),
            private_artifact: Some(&id_prv),
        },
        fln::OleanModuleInput {
            name: &exc_name,
            artifact: &exc_exp,
            server_artifact: Some(&exc_srv),
            private_artifact: Some(&exc_prv),
        },
        fln::OleanModuleInput {
            name: &rdr_name,
            artifact: &rdr_exp,
            server_artifact: Some(&rdr_srv),
            private_artifact: Some(&rdr_prv),
        },
        fln::OleanModuleInput {
            name: &st_name,
            artifact: &st_exp,
            server_artifact: Some(&st_srv),
            private_artifact: Some(&st_prv),
        },
    ];

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let result = engine.check_olean_modules(&modules, &KVMap::new(), limits);
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!("COMPLETE: checked {} modules!", checked.modules.len());
            for m in &checked.modules {
                eprintln!(
                    "  module {}: {} declarations",
                    m.name.to_display_string(),
                    m.declarations.len()
                );
            }
            assert_eq!(checked.modules.len(), 13);
            verify_modules(&modules, &checked.modules);
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}

#[test]
fn pinned_extended_25_module_companion_chain_council_run() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load_module = |rel_path: &str| {
        let base = lib.join(format!("{rel_path}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        (exported, server, private)
    };

    let (prelude_exp, prelude_srv, prelude_prv) = load_module("Init/Prelude");
    let (coe_exp, coe_srv, coe_prv) = load_module("Init/Coe");
    let (not_exp, not_srv, not_prv) = load_module("Init/Notation");
    let (tac_exp, tac_srv, tac_prv) = load_module("Init/Tactics");
    let (sz_exp, sz_srv, sz_prv) = load_module("Init/SizeOf");
    let (core_exp, core_srv, core_prv) = load_module("Init/Core");
    let (bnh_exp, bnh_srv, bnh_prv) = load_module("Init/BinderNameHint");
    let (ma_exp, ma_srv, ma_prv) = load_module("Init/Control/MonadAttach");
    let (bas_exp, bas_srv, bas_prv) = load_module("Init/Control/Basic");
    let (id_exp, id_srv, id_prv) = load_module("Init/Control/Id");
    let (exc_exp, exc_srv, exc_prv) = load_module("Init/Control/Except");
    let (rdr_exp, rdr_srv, rdr_prv) = load_module("Init/Control/Reader");
    let (st_exp, st_srv, st_prv) = load_module("Init/Control/State");
    let (mlb_exp, mlb_srv, mlb_prv) = load_module("Init/Control/Lawful/MonadLift/Basic");
    let (plift_exp, plift_srv, plift_prv) = load_module("Init/Data/PLift");
    let (ulift_exp, ulift_srv, ulift_prv) = load_module("Init/Data/ULift");
    let (zero_exp, zero_srv, zero_prv) = load_module("Init/Data/Zero");
    let (cast_exp, cast_srv, cast_prv) = load_module("Init/Data/Cast");
    let (optcoe_exp, optcoe_srv, optcoe_prv) = load_module("Init/Data/Option/Coe");
    let (lh_exp, lh_srv, lh_prv) = load_module("Init/Data/LawfulHashable");
    let (arrset_exp, arrset_srv, arrset_prv) = load_module("Init/Data/Array/Set");
    let (slice_exp, slice_srv, slice_prv) = load_module("Init/Data/Slice/Basic");
    let (ord_exp, ord_srv, ord_prv) = load_module("Init/Data/Order/Classes");
    let (dyn_exp, dyn_srv, dyn_prv) = load_module("Init/Dynamic");
    let (try_exp, try_srv, try_prv) = load_module("Init/Try");

    let prelude_name = fln_core::name::Name::from_components(["Init", "Prelude"]);
    let coe_name = fln_core::name::Name::from_components(["Init", "Coe"]);
    let not_name = fln_core::name::Name::from_components(["Init", "Notation"]);
    let tac_name = fln_core::name::Name::from_components(["Init", "Tactics"]);
    let sz_name = fln_core::name::Name::from_components(["Init", "SizeOf"]);
    let core_name = fln_core::name::Name::from_components(["Init", "Core"]);
    let bnh_name = fln_core::name::Name::from_components(["Init", "BinderNameHint"]);
    let ma_name = fln_core::name::Name::from_components(["Init", "Control", "MonadAttach"]);
    let bas_name = fln_core::name::Name::from_components(["Init", "Control", "Basic"]);
    let id_name = fln_core::name::Name::from_components(["Init", "Control", "Id"]);
    let exc_name = fln_core::name::Name::from_components(["Init", "Control", "Except"]);
    let rdr_name = fln_core::name::Name::from_components(["Init", "Control", "Reader"]);
    let st_name = fln_core::name::Name::from_components(["Init", "Control", "State"]);
    let mlb_name =
        fln_core::name::Name::from_components(["Init", "Control", "Lawful", "MonadLift", "Basic"]);
    let plift_name = fln_core::name::Name::from_components(["Init", "Data", "PLift"]);
    let ulift_name = fln_core::name::Name::from_components(["Init", "Data", "ULift"]);
    let zero_name = fln_core::name::Name::from_components(["Init", "Data", "Zero"]);
    let cast_name = fln_core::name::Name::from_components(["Init", "Data", "Cast"]);
    let optcoe_name = fln_core::name::Name::from_components(["Init", "Data", "Option", "Coe"]);
    let lh_name = fln_core::name::Name::from_components(["Init", "Data", "LawfulHashable"]);
    let arrset_name = fln_core::name::Name::from_components(["Init", "Data", "Array", "Set"]);
    let slice_name = fln_core::name::Name::from_components(["Init", "Data", "Slice", "Basic"]);
    let ord_name = fln_core::name::Name::from_components(["Init", "Data", "Order", "Classes"]);
    let dyn_name = fln_core::name::Name::from_components(["Init", "Dynamic"]);
    let try_name = fln_core::name::Name::from_components(["Init", "Try"]);

    let modules = [
        fln::OleanModuleInput {
            name: &prelude_name,
            artifact: &prelude_exp,
            server_artifact: Some(&prelude_srv),
            private_artifact: Some(&prelude_prv),
        },
        fln::OleanModuleInput {
            name: &coe_name,
            artifact: &coe_exp,
            server_artifact: Some(&coe_srv),
            private_artifact: Some(&coe_prv),
        },
        fln::OleanModuleInput {
            name: &not_name,
            artifact: &not_exp,
            server_artifact: Some(&not_srv),
            private_artifact: Some(&not_prv),
        },
        fln::OleanModuleInput {
            name: &tac_name,
            artifact: &tac_exp,
            server_artifact: Some(&tac_srv),
            private_artifact: Some(&tac_prv),
        },
        fln::OleanModuleInput {
            name: &sz_name,
            artifact: &sz_exp,
            server_artifact: Some(&sz_srv),
            private_artifact: Some(&sz_prv),
        },
        fln::OleanModuleInput {
            name: &core_name,
            artifact: &core_exp,
            server_artifact: Some(&core_srv),
            private_artifact: Some(&core_prv),
        },
        fln::OleanModuleInput {
            name: &bnh_name,
            artifact: &bnh_exp,
            server_artifact: Some(&bnh_srv),
            private_artifact: Some(&bnh_prv),
        },
        fln::OleanModuleInput {
            name: &ma_name,
            artifact: &ma_exp,
            server_artifact: Some(&ma_srv),
            private_artifact: Some(&ma_prv),
        },
        fln::OleanModuleInput {
            name: &bas_name,
            artifact: &bas_exp,
            server_artifact: Some(&bas_srv),
            private_artifact: Some(&bas_prv),
        },
        fln::OleanModuleInput {
            name: &id_name,
            artifact: &id_exp,
            server_artifact: Some(&id_srv),
            private_artifact: Some(&id_prv),
        },
        fln::OleanModuleInput {
            name: &exc_name,
            artifact: &exc_exp,
            server_artifact: Some(&exc_srv),
            private_artifact: Some(&exc_prv),
        },
        fln::OleanModuleInput {
            name: &rdr_name,
            artifact: &rdr_exp,
            server_artifact: Some(&rdr_srv),
            private_artifact: Some(&rdr_prv),
        },
        fln::OleanModuleInput {
            name: &st_name,
            artifact: &st_exp,
            server_artifact: Some(&st_srv),
            private_artifact: Some(&st_prv),
        },
        fln::OleanModuleInput {
            name: &mlb_name,
            artifact: &mlb_exp,
            server_artifact: Some(&mlb_srv),
            private_artifact: Some(&mlb_prv),
        },
        fln::OleanModuleInput {
            name: &plift_name,
            artifact: &plift_exp,
            server_artifact: Some(&plift_srv),
            private_artifact: Some(&plift_prv),
        },
        fln::OleanModuleInput {
            name: &ulift_name,
            artifact: &ulift_exp,
            server_artifact: Some(&ulift_srv),
            private_artifact: Some(&ulift_prv),
        },
        fln::OleanModuleInput {
            name: &zero_name,
            artifact: &zero_exp,
            server_artifact: Some(&zero_srv),
            private_artifact: Some(&zero_prv),
        },
        fln::OleanModuleInput {
            name: &cast_name,
            artifact: &cast_exp,
            server_artifact: Some(&cast_srv),
            private_artifact: Some(&cast_prv),
        },
        fln::OleanModuleInput {
            name: &optcoe_name,
            artifact: &optcoe_exp,
            server_artifact: Some(&optcoe_srv),
            private_artifact: Some(&optcoe_prv),
        },
        fln::OleanModuleInput {
            name: &lh_name,
            artifact: &lh_exp,
            server_artifact: Some(&lh_srv),
            private_artifact: Some(&lh_prv),
        },
        fln::OleanModuleInput {
            name: &arrset_name,
            artifact: &arrset_exp,
            server_artifact: Some(&arrset_srv),
            private_artifact: Some(&arrset_prv),
        },
        fln::OleanModuleInput {
            name: &slice_name,
            artifact: &slice_exp,
            server_artifact: Some(&slice_srv),
            private_artifact: Some(&slice_prv),
        },
        fln::OleanModuleInput {
            name: &ord_name,
            artifact: &ord_exp,
            server_artifact: Some(&ord_srv),
            private_artifact: Some(&ord_prv),
        },
        fln::OleanModuleInput {
            name: &dyn_name,
            artifact: &dyn_exp,
            server_artifact: Some(&dyn_srv),
            private_artifact: Some(&dyn_prv),
        },
        fln::OleanModuleInput {
            name: &try_name,
            artifact: &try_exp,
            server_artifact: Some(&try_srv),
            private_artifact: Some(&try_prv),
        },
    ];

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let result = engine.check_olean_modules(&modules, &KVMap::new(), limits);
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!("COMPLETE: checked {} modules!", checked.modules.len());
            for m in &checked.modules {
                eprintln!(
                    "  module {}: {} declarations",
                    m.name.to_display_string(),
                    m.declarations.len()
                );
            }
            assert_eq!(checked.modules.len(), 25);
            verify_modules(&modules, &checked.modules);
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}

#[test]
fn pinned_extended_38_module_companion_chain_council_run() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load_module = |rel_path: &str| {
        let base = lib.join(format!("{rel_path}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        (exported, server, private)
    };

    let (prelude_exp, prelude_srv, prelude_prv) = load_module("Init/Prelude");
    let (coe_exp, coe_srv, coe_prv) = load_module("Init/Coe");
    let (not_exp, not_srv, not_prv) = load_module("Init/Notation");
    let (tac_exp, tac_srv, tac_prv) = load_module("Init/Tactics");
    let (sz_exp, sz_srv, sz_prv) = load_module("Init/SizeOf");
    let (core_exp, core_srv, core_prv) = load_module("Init/Core");
    let (bnh_exp, bnh_srv, bnh_prv) = load_module("Init/BinderNameHint");
    let (ma_exp, ma_srv, ma_prv) = load_module("Init/Control/MonadAttach");
    let (bas_exp, bas_srv, bas_prv) = load_module("Init/Control/Basic");
    let (id_exp, id_srv, id_prv) = load_module("Init/Control/Id");
    let (exc_exp, exc_srv, exc_prv) = load_module("Init/Control/Except");
    let (rdr_exp, rdr_srv, rdr_prv) = load_module("Init/Control/Reader");
    let (st_exp, st_srv, st_prv) = load_module("Init/Control/State");
    let (mlb_exp, mlb_srv, mlb_prv) = load_module("Init/Control/Lawful/MonadLift/Basic");
    let (plift_exp, plift_srv, plift_prv) = load_module("Init/Data/PLift");
    let (ulift_exp, ulift_srv, ulift_prv) = load_module("Init/Data/ULift");
    let (zero_exp, zero_srv, zero_prv) = load_module("Init/Data/Zero");
    let (cast_exp, cast_srv, cast_prv) = load_module("Init/Data/Cast");
    let (optcoe_exp, optcoe_srv, optcoe_prv) = load_module("Init/Data/Option/Coe");
    let (lh_exp, lh_srv, lh_prv) = load_module("Init/Data/LawfulHashable");
    let (arrset_exp, arrset_srv, arrset_prv) = load_module("Init/Data/Array/Set");
    let (slice_exp, slice_srv, slice_prv) = load_module("Init/Data/Slice/Basic");
    let (ord_exp, ord_srv, ord_prv) = load_module("Init/Data/Order/Classes");
    let (dyn_exp, dyn_srv, dyn_prv) = load_module("Init/Dynamic");
    let (try_exp, try_srv, try_prv) = load_module("Init/Try");
    let (nezero_exp, nezero_srv, nezero_prv) = load_module("Init/Data/NeZero");
    let (syntax_exp, syntax_srv, syntax_prv) = load_module("Init/Syntax");
    let (annot_exp, annot_srv, annot_prv) = load_module("Init/Grind/Annotated");
    let (attr_exp, attr_srv, attr_prv) = load_module("Init/Grind/Attr");
    let (lint_exp, lint_srv, lint_prv) = load_module("Init/Grind/Lint");
    let (iot_exp, iot_srv, iot_prv) = load_module("Init/Internal/Order/Tactic");
    let (dsimp_exp, dsimp_srv, dsimp_prv) = load_module("Init/Sym/DSimp/DSimprocDSL");
    let (simp_exp, simp_srv, simp_prv) = load_module("Init/Sym/Simp/SimprocDSL");
    let (sl_exp, sl_srv, sl_prv) = load_module("Init/SimpLemmas");
    let (gi_exp, gi_srv, gi_prv) = load_module("Init/Grind/Interactive");
    let (gt_exp, gt_srv, gt_prv) = load_module("Init/Grind/Tactics");
    let (opt_exp, opt_srv, opt_prv) = load_module("Init/Data/Option/Basic");
    let (nat_exp, nat_srv, nat_prv) = load_module("Init/Data/Nat/Basic");

    let prelude_name = fln_core::name::Name::from_components(["Init", "Prelude"]);
    let coe_name = fln_core::name::Name::from_components(["Init", "Coe"]);
    let not_name = fln_core::name::Name::from_components(["Init", "Notation"]);
    let tac_name = fln_core::name::Name::from_components(["Init", "Tactics"]);
    let sz_name = fln_core::name::Name::from_components(["Init", "SizeOf"]);
    let core_name = fln_core::name::Name::from_components(["Init", "Core"]);
    let bnh_name = fln_core::name::Name::from_components(["Init", "BinderNameHint"]);
    let ma_name = fln_core::name::Name::from_components(["Init", "Control", "MonadAttach"]);
    let bas_name = fln_core::name::Name::from_components(["Init", "Control", "Basic"]);
    let id_name = fln_core::name::Name::from_components(["Init", "Control", "Id"]);
    let exc_name = fln_core::name::Name::from_components(["Init", "Control", "Except"]);
    let rdr_name = fln_core::name::Name::from_components(["Init", "Control", "Reader"]);
    let st_name = fln_core::name::Name::from_components(["Init", "Control", "State"]);
    let mlb_name =
        fln_core::name::Name::from_components(["Init", "Control", "Lawful", "MonadLift", "Basic"]);
    let plift_name = fln_core::name::Name::from_components(["Init", "Data", "PLift"]);
    let ulift_name = fln_core::name::Name::from_components(["Init", "Data", "ULift"]);
    let zero_name = fln_core::name::Name::from_components(["Init", "Data", "Zero"]);
    let cast_name = fln_core::name::Name::from_components(["Init", "Data", "Cast"]);
    let optcoe_name = fln_core::name::Name::from_components(["Init", "Data", "Option", "Coe"]);
    let lh_name = fln_core::name::Name::from_components(["Init", "Data", "LawfulHashable"]);
    let arrset_name = fln_core::name::Name::from_components(["Init", "Data", "Array", "Set"]);
    let slice_name = fln_core::name::Name::from_components(["Init", "Data", "Slice", "Basic"]);
    let ord_name = fln_core::name::Name::from_components(["Init", "Data", "Order", "Classes"]);
    let dyn_name = fln_core::name::Name::from_components(["Init", "Dynamic"]);
    let try_name = fln_core::name::Name::from_components(["Init", "Try"]);
    let nezero_name = fln_core::name::Name::from_components(["Init", "Data", "NeZero"]);
    let syntax_name = fln_core::name::Name::from_components(["Init", "Syntax"]);
    let annot_name = fln_core::name::Name::from_components(["Init", "Grind", "Annotated"]);
    let attr_name = fln_core::name::Name::from_components(["Init", "Grind", "Attr"]);
    let lint_name = fln_core::name::Name::from_components(["Init", "Grind", "Lint"]);
    let iot_name = fln_core::name::Name::from_components(["Init", "Internal", "Order", "Tactic"]);
    let dsimp_name = fln_core::name::Name::from_components(["Init", "Sym", "DSimp", "DSimprocDSL"]);
    let simp_name = fln_core::name::Name::from_components(["Init", "Sym", "Simp", "SimprocDSL"]);
    let sl_name = fln_core::name::Name::from_components(["Init", "SimpLemmas"]);
    let gi_name = fln_core::name::Name::from_components(["Init", "Grind", "Interactive"]);
    let gt_name = fln_core::name::Name::from_components(["Init", "Grind", "Tactics"]);
    let opt_name = fln_core::name::Name::from_components(["Init", "Data", "Option", "Basic"]);
    let nat_name = fln_core::name::Name::from_components(["Init", "Data", "Nat", "Basic"]);

    let modules = [
        fln::OleanModuleInput {
            name: &prelude_name,
            artifact: &prelude_exp,
            server_artifact: Some(&prelude_srv),
            private_artifact: Some(&prelude_prv),
        },
        fln::OleanModuleInput {
            name: &coe_name,
            artifact: &coe_exp,
            server_artifact: Some(&coe_srv),
            private_artifact: Some(&coe_prv),
        },
        fln::OleanModuleInput {
            name: &not_name,
            artifact: &not_exp,
            server_artifact: Some(&not_srv),
            private_artifact: Some(&not_prv),
        },
        fln::OleanModuleInput {
            name: &tac_name,
            artifact: &tac_exp,
            server_artifact: Some(&tac_srv),
            private_artifact: Some(&tac_prv),
        },
        fln::OleanModuleInput {
            name: &sz_name,
            artifact: &sz_exp,
            server_artifact: Some(&sz_srv),
            private_artifact: Some(&sz_prv),
        },
        fln::OleanModuleInput {
            name: &core_name,
            artifact: &core_exp,
            server_artifact: Some(&core_srv),
            private_artifact: Some(&core_prv),
        },
        fln::OleanModuleInput {
            name: &bnh_name,
            artifact: &bnh_exp,
            server_artifact: Some(&bnh_srv),
            private_artifact: Some(&bnh_prv),
        },
        fln::OleanModuleInput {
            name: &ma_name,
            artifact: &ma_exp,
            server_artifact: Some(&ma_srv),
            private_artifact: Some(&ma_prv),
        },
        fln::OleanModuleInput {
            name: &bas_name,
            artifact: &bas_exp,
            server_artifact: Some(&bas_srv),
            private_artifact: Some(&bas_prv),
        },
        fln::OleanModuleInput {
            name: &id_name,
            artifact: &id_exp,
            server_artifact: Some(&id_srv),
            private_artifact: Some(&id_prv),
        },
        fln::OleanModuleInput {
            name: &exc_name,
            artifact: &exc_exp,
            server_artifact: Some(&exc_srv),
            private_artifact: Some(&exc_prv),
        },
        fln::OleanModuleInput {
            name: &rdr_name,
            artifact: &rdr_exp,
            server_artifact: Some(&rdr_srv),
            private_artifact: Some(&rdr_prv),
        },
        fln::OleanModuleInput {
            name: &st_name,
            artifact: &st_exp,
            server_artifact: Some(&st_srv),
            private_artifact: Some(&st_prv),
        },
        fln::OleanModuleInput {
            name: &mlb_name,
            artifact: &mlb_exp,
            server_artifact: Some(&mlb_srv),
            private_artifact: Some(&mlb_prv),
        },
        fln::OleanModuleInput {
            name: &plift_name,
            artifact: &plift_exp,
            server_artifact: Some(&plift_srv),
            private_artifact: Some(&plift_prv),
        },
        fln::OleanModuleInput {
            name: &ulift_name,
            artifact: &ulift_exp,
            server_artifact: Some(&ulift_srv),
            private_artifact: Some(&ulift_prv),
        },
        fln::OleanModuleInput {
            name: &zero_name,
            artifact: &zero_exp,
            server_artifact: Some(&zero_srv),
            private_artifact: Some(&zero_prv),
        },
        fln::OleanModuleInput {
            name: &cast_name,
            artifact: &cast_exp,
            server_artifact: Some(&cast_srv),
            private_artifact: Some(&cast_prv),
        },
        fln::OleanModuleInput {
            name: &optcoe_name,
            artifact: &optcoe_exp,
            server_artifact: Some(&optcoe_srv),
            private_artifact: Some(&optcoe_prv),
        },
        fln::OleanModuleInput {
            name: &lh_name,
            artifact: &lh_exp,
            server_artifact: Some(&lh_srv),
            private_artifact: Some(&lh_prv),
        },
        fln::OleanModuleInput {
            name: &arrset_name,
            artifact: &arrset_exp,
            server_artifact: Some(&arrset_srv),
            private_artifact: Some(&arrset_prv),
        },
        fln::OleanModuleInput {
            name: &slice_name,
            artifact: &slice_exp,
            server_artifact: Some(&slice_srv),
            private_artifact: Some(&slice_prv),
        },
        fln::OleanModuleInput {
            name: &ord_name,
            artifact: &ord_exp,
            server_artifact: Some(&ord_srv),
            private_artifact: Some(&ord_prv),
        },
        fln::OleanModuleInput {
            name: &dyn_name,
            artifact: &dyn_exp,
            server_artifact: Some(&dyn_srv),
            private_artifact: Some(&dyn_prv),
        },
        fln::OleanModuleInput {
            name: &try_name,
            artifact: &try_exp,
            server_artifact: Some(&try_srv),
            private_artifact: Some(&try_prv),
        },
        fln::OleanModuleInput {
            name: &nezero_name,
            artifact: &nezero_exp,
            server_artifact: Some(&nezero_srv),
            private_artifact: Some(&nezero_prv),
        },
        fln::OleanModuleInput {
            name: &syntax_name,
            artifact: &syntax_exp,
            server_artifact: Some(&syntax_srv),
            private_artifact: Some(&syntax_prv),
        },
        fln::OleanModuleInput {
            name: &annot_name,
            artifact: &annot_exp,
            server_artifact: Some(&annot_srv),
            private_artifact: Some(&annot_prv),
        },
        fln::OleanModuleInput {
            name: &attr_name,
            artifact: &attr_exp,
            server_artifact: Some(&attr_srv),
            private_artifact: Some(&attr_prv),
        },
        fln::OleanModuleInput {
            name: &lint_name,
            artifact: &lint_exp,
            server_artifact: Some(&lint_srv),
            private_artifact: Some(&lint_prv),
        },
        fln::OleanModuleInput {
            name: &iot_name,
            artifact: &iot_exp,
            server_artifact: Some(&iot_srv),
            private_artifact: Some(&iot_prv),
        },
        fln::OleanModuleInput {
            name: &dsimp_name,
            artifact: &dsimp_exp,
            server_artifact: Some(&dsimp_srv),
            private_artifact: Some(&dsimp_prv),
        },
        fln::OleanModuleInput {
            name: &simp_name,
            artifact: &simp_exp,
            server_artifact: Some(&simp_srv),
            private_artifact: Some(&simp_prv),
        },
        fln::OleanModuleInput {
            name: &sl_name,
            artifact: &sl_exp,
            server_artifact: Some(&sl_srv),
            private_artifact: Some(&sl_prv),
        },
        fln::OleanModuleInput {
            name: &gi_name,
            artifact: &gi_exp,
            server_artifact: Some(&gi_srv),
            private_artifact: Some(&gi_prv),
        },
        fln::OleanModuleInput {
            name: &gt_name,
            artifact: &gt_exp,
            server_artifact: Some(&gt_srv),
            private_artifact: Some(&gt_prv),
        },
        fln::OleanModuleInput {
            name: &opt_name,
            artifact: &opt_exp,
            server_artifact: Some(&opt_srv),
            private_artifact: Some(&opt_prv),
        },
        fln::OleanModuleInput {
            name: &nat_name,
            artifact: &nat_exp,
            server_artifact: Some(&nat_srv),
            private_artifact: Some(&nat_prv),
        },
    ];

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let result = engine.check_olean_modules(&modules, &KVMap::new(), limits);
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!("COMPLETE: checked {} modules!", checked.modules.len());
            for m in &checked.modules {
                eprintln!(
                    "  module {}: {} declarations",
                    m.name.to_display_string(),
                    m.declarations.len()
                );
            }
            assert_eq!(checked.modules.len(), 38);
            verify_modules(&modules, &checked.modules);
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}

#[test]
fn pinned_extended_60_module_companion_chain_council_run() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load_module = |rel_path: &str| {
        let base = lib.join(format!("{rel_path}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        (exported, server, private)
    };

    // The counts in this seed list record v4.32.0. At the current pin
    // verify exact identities, including modules whose counts stayed equal.
    let module_specs: [(&str, usize); 60] = [
        ("Init/Prelude", 2314),
        ("Init/Coe", 158),
        ("Init/Notation", 284),
        ("Init/Tactics", 360),
        ("Init/SizeOf", 174),
        ("Init/Core", 1152),
        ("Init/BinderNameHint", 2),
        ("Init/Control/MonadAttach", 30),
        ("Init/Control/Basic", 108),
        ("Init/Control/Id", 12),
        ("Init/Control/Except", 62),
        ("Init/Control/Reader", 9),
        ("Init/Control/State", 33),
        ("Init/Control/Lawful/MonadLift/Basic", 16),
        ("Init/Data/PLift", 7),
        ("Init/Data/ULift", 7),
        ("Init/Data/Zero", 13),
        ("Init/Data/Cast", 15),
        ("Init/Data/Option/Coe", 1),
        ("Init/Data/LawfulHashable", 9),
        ("Init/Data/Array/Set", 4),
        ("Init/Data/Slice/Basic", 24),
        ("Init/Data/Order/Classes", 109),
        ("Init/Dynamic", 28),
        ("Init/Try", 43),
        ("Init/Data/NeZero", 24),
        ("Init/Syntax", 3),
        ("Init/Grind/Annotated", 1),
        ("Init/Grind/Attr", 28),
        ("Init/Grind/Lint", 4),
        ("Init/Internal/Order/Tactic", 1),
        ("Init/Sym/DSimp/DSimprocDSL", 18),
        ("Init/Sym/Simp/SimprocDSL", 25),
        ("Init/SimpLemmas", 199),
        ("Init/Grind/Interactive", 100),
        ("Init/Grind/Tactics", 8),
        ("Init/Data/Option/Basic", 120),
        ("Init/Data/Nat/Basic", 477),
        ("Init/Control/Option", 22),
        ("Init/Data/BitVec/BasicAux", 6),
        ("Init/Data/Int/Basic", 104),
        ("Init/Data/List/Notation", 8),
        ("Init/Data/Option/Instances", 39),
        ("Init/Grind/Cases", 0),
        ("Init/WF", 129),
        ("Init/WFTactics", 16),
        ("Init/MetaTypes", 453),
        ("Init/Control/Do", 10),
        ("Init/Data/Nat/Div/Basic", 115),
        ("Init/Data/List/Basic", 805),
        ("Init/Data/ByteArray/Bootstrap", 21),
        ("Init/Data/Int/DivMod/Basic", 41),
        ("Init/Data/List/Scan/Basic", 10),
        ("Init/Data/List/ToArrayImpl", 6),
        ("Init/Data/Nat/Bitwise/Basic", 48),
        ("Init/Task", 7),
        ("Init/Data/Fin/Basic", 90),
        ("Init/Data/Int/Bitwise/Basic", 8),
        ("Init/Grind/Config", 476),
        ("Init/Data/UInt/BasicAux", 89),
    ];

    let raw_modules: Vec<RawModule> = module_specs
        .iter()
        .map(|(path, _)| {
            let name = fln_core::name::Name::from_components(path.split('/'));
            let (exp, srv, prv) = load_module(path);
            (name, exp, srv, prv)
        })
        .collect();

    let modules: Vec<fln::OleanModuleInput<'_>> = raw_modules
        .iter()
        .map(|(name, exp, srv, prv)| fln::OleanModuleInput {
            name,
            artifact: exp,
            server_artifact: Some(srv),
            private_artifact: Some(prv),
        })
        .collect();

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    let result = engine.check_olean_modules(&modules, &KVMap::new(), limits);
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!("COMPLETE: checked {} modules!", checked.modules.len());
            for m in &checked.modules {
                eprintln!(
                    "  module {}: {} declarations",
                    m.name.to_display_string(),
                    m.declarations.len()
                );
            }
            assert_eq!(checked.modules.len(), 60);
            verify_modules(&modules, &checked.modules);
            assert_eq!(historical_total(&module_specs), 8485);
            let total_verified: usize = checked.modules.iter().map(|m| m.declarations.len()).sum();
            assert_eq!(total_verified, 8504);
            eprintln!(
                "ALL 60 MODULES ({total_verified} DECLARATIONS) FULLY VERIFIED IN PARALLEL COUNCIL!"
            );
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}

#[test]
fn pinned_extended_63_module_companion_chain_council_run() {
    let Some(lib) = reference_lib() else {
        return;
    };

    let load_module = |rel_path: &str| {
        let base = lib.join(format!("{rel_path}.olean"));
        let exported = std::fs::read(&base).expect("read exported");
        let server = std::fs::read(base.with_extension("olean.server")).expect("read server");
        let private = std::fs::read(base.with_extension("olean.private")).expect("read private");
        (exported, server, private)
    };

    // Preserve every original seed and its v4.32.0 denominator.
    let module_specs: [(&str, usize); 63] = [
        ("Init/Prelude", 2314),
        ("Init/Coe", 158),
        ("Init/Notation", 284),
        ("Init/Tactics", 360),
        ("Init/SizeOf", 174),
        ("Init/Core", 1152),
        ("Init/BinderNameHint", 2),
        ("Init/Control/MonadAttach", 30),
        ("Init/Control/Basic", 108),
        ("Init/Control/Id", 12),
        ("Init/Control/Except", 62),
        ("Init/Control/Reader", 9),
        ("Init/Control/State", 33),
        ("Init/Control/Lawful/MonadLift/Basic", 16),
        ("Init/Data/PLift", 7),
        ("Init/Data/ULift", 7),
        ("Init/Data/Zero", 13),
        ("Init/Data/Cast", 15),
        ("Init/Data/Option/Coe", 1),
        ("Init/Data/LawfulHashable", 9),
        ("Init/Data/Array/Set", 4),
        ("Init/Data/Slice/Basic", 24),
        ("Init/Data/Order/Classes", 109),
        ("Init/Dynamic", 28),
        ("Init/Try", 43),
        ("Init/Data/NeZero", 24),
        ("Init/Syntax", 3),
        ("Init/Grind/Annotated", 1),
        ("Init/Grind/Attr", 28),
        ("Init/Grind/Lint", 4),
        ("Init/Internal/Order/Tactic", 1),
        ("Init/Sym/DSimp/DSimprocDSL", 18),
        ("Init/Sym/Simp/SimprocDSL", 25),
        ("Init/SimpLemmas", 199),
        ("Init/Grind/Interactive", 100),
        ("Init/Grind/Tactics", 8),
        ("Init/Data/Option/Basic", 120),
        ("Init/Data/Nat/Basic", 477),
        ("Init/Control/Option", 22),
        ("Init/Data/BitVec/BasicAux", 6),
        ("Init/Data/Int/Basic", 104),
        ("Init/Data/List/Notation", 8),
        ("Init/Data/Option/Instances", 39),
        ("Init/Grind/Cases", 0),
        ("Init/WF", 129),
        ("Init/WFTactics", 16),
        ("Init/MetaTypes", 453),
        ("Init/Control/Do", 10),
        ("Init/Data/Nat/Div/Basic", 115),
        ("Init/Data/List/Basic", 805),
        ("Init/Data/ByteArray/Bootstrap", 21),
        ("Init/Data/Int/DivMod/Basic", 41),
        ("Init/Data/List/Scan/Basic", 10),
        ("Init/Data/List/ToArrayImpl", 6),
        ("Init/Data/Nat/Bitwise/Basic", 48),
        ("Init/Task", 7),
        ("Init/Data/Fin/Basic", 90),
        ("Init/Data/Int/Bitwise/Basic", 8),
        ("Init/Grind/Config", 476),
        ("Init/Data/UInt/BasicAux", 89),
        ("Init/ByCases", 12),
        ("Init/Data/Function", 33),
        ("Init/MethodSpecsSimp", 16),
    ];

    let roots = module_specs.map(|(path, _)| path);
    let paths = closure(&roots);
    assert_eq!(paths.len(), 78);
    let seeds: BTreeSet<_> = roots.map(module_name).into_iter().collect();
    let raw_modules: Vec<RawModule> = paths
        .iter()
        .map(|path| {
            let name = fln_core::name::Name::from_components(path.split('/'));
            let (exp, srv, prv) = load_module(path);
            (name, exp, srv, prv)
        })
        .collect();

    let modules: Vec<fln::OleanModuleInput<'_>> = raw_modules
        .iter()
        .map(|(name, exp, srv, prv)| fln::OleanModuleInput {
            name,
            artifact: exp,
            server_artifact: Some(srv),
            private_artifact: Some(prv),
        })
        .collect();

    let engine = Engine::from_environment(Environment::new());
    let limits = OleanCheckLimits::new(128 * 1024 * 1024, Budget::for_stack_bytes(4 * 1024 * 1024));
    // Keep the original incomplete tier as a failure control. In particular,
    // the host must not silently fetch a missing module from the installation.
    let original: Vec<_> = modules
        .iter()
        .copied()
        .filter(|m| seeds.contains(m.name))
        .collect();
    assert_eq!(original.len(), 63);
    assert!(matches!(
        engine.check_olean_modules(&original, &KVMap::new(), limits),
        Err(fln::OleanCheckError::MissingModuleImports { module, imports })
            if module == module_name("Init/Data/Function")
                && imports == [module_name("Init/Classical"), module_name("Init/NotationExtra")]
    ));
    let result = engine.check_olean_modules(&modules, &KVMap::new(), limits);
    match result {
        Ok(Outcome::Complete(checked)) => {
            eprintln!("COMPLETE: checked {} modules!", checked.modules.len());
            for m in &checked.modules {
                eprintln!(
                    "  module {}: {} declarations",
                    m.name.to_display_string(),
                    m.declarations.len()
                );
            }
            verify_modules(&modules, &checked.modules);
            assert_eq!(historical_total(&module_specs), 8546);
            let (seed_rows, imported_rows) = checked.modules.iter().fold((0, 0), |(a, b), m| {
                if seeds.contains(&m.name) {
                    (a + m.declarations.len(), b)
                } else {
                    (a, b + m.declarations.len())
                }
            });
            assert_eq!((seed_rows, imported_rows), (8567, 2333));
            eprintln!(
                "Checked {seed_rows} declarations from 63 roots and {imported_rows} from 15 additional imports."
            );
        }
        Ok(Outcome::Inconclusive(reason)) => {
            panic!("INCONCLUSIVE: {reason:?}");
        }
        Ok(Outcome::InternalFault(fault)) => {
            panic!("INTERNAL_FAULT: {fault:?}");
        }
        Err(error) => {
            panic!("FRONTIER: {error}");
        }
    }
}
