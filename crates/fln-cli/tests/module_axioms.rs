//! `#print axioms` where proofs are missing: a `module` file sees its imports without them, and the
//! pin's table `Lean.exportedAxiomsExt` says what they depended on.
#![forbid(unsafe_code)]

use fln::{AxiomVal, Budget, ConstantInfo, Name, OleanCheckLimits, OleanModuleInput};
use fln_core::scratch::ScratchRoot;
use fln_olean::region::{OleanView, WalkBudget};
use fln_olean::source_extensions::{self, DecodeLimits, ExportedAxiomsEntry};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;

/// The pinned toolchain's `lib/lean`.
fn reference_lib() -> Option<PathBuf> {
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            let toolchain = ".elan/toolchains/leanprover--lean4---v4.36.0/lib/lean";
            std::env::var_os("HOME").map(|home| PathBuf::from(home).join(toolchain))
        })
        .filter(|path| path.is_dir());
    if library.is_none() {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference library is required"
        );
        eprintln!("SKIP: pinned Reference lib/lean absent");
    }
    library
}

const LIBRARY: &str = "module
prelude
public section
axiom P : Prop
axiom Q : Prop
axiom p : P
axiom pq : P → Q
theorem usesP : P := p
theorem usesBoth : Q := pq usesP
theorem free (A : Prop) (a : A) : A := a
private theorem hidden : Q := pq p
theorem viaHidden : Q := hidden
theorem ofQ (q : Q) : Q := free Q q
inductive T : Prop where
  | mk : P → T
noncomputable def made : T := T.mk usesP
@[expose] noncomputable def shown : T := T.mk p
#print axioms hidden
#print axioms viaHidden
#print axioms T
";

const MIDDLE: &str = "module
prelude
public import Library
public section
axiom r : Q
theorem again : Q := free Q viaHidden
theorem both (A : (q : Q) → Prop) (h : A r) : A r := free (A r) h
";

/// The last theorem is this file's own. The proofs of all the others are elsewhere.
const NAMES: &str = "theorem own : Q := free Q again
#print axioms P
#print axioms p
#print axioms pq
#print axioms usesP
#print axioms usesBoth
#print axioms free
#print axioms viaHidden
#print axioms ofQ
#print axioms T
#print axioms T.mk
#print axioms T.rec
#print axioms made
#print axioms shown
#print axioms r
#print axioms again
#print axioms both
#print axioms own
";

/// What `lean` says about axioms in `file`, whose artifacts it writes too.
fn compile(lean: &Path, directory: &Path, file: &str, source: &str) -> String {
    let path = directory.join(file).with_extension("lean");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(lean)
        .current_dir(directory)
        .args(["-j1", "-o"])
        .arg(path.with_extension("olean"))
        .arg(&path)
        .env("LEAN_PATH", directory)
        .env_remove("FLN_IMPORTED_MACROS")
        .env_remove("FLN_IMPORTED_SYNTAX")
        .output()
        .unwrap();
    let (out, error) = (
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    assert!(
        output.status.success(),
        "{} {file}: {out}{error}",
        lean.display()
    );
    out.lines()
        .filter(|line| line.contains(" axioms"))
        .map(|line| format!("{line}\n"))
        .collect()
}

/// Either Lean compiles the library, and either one reads it.
#[test]
fn both_leans_say_the_same_of_a_library_that_either_compiled() {
    let ours = PathBuf::from(env!("CARGO_BIN_EXE_lean"));
    let pin = reference_lib().map(|library| library.join("../../bin/lean"));
    let leans: Vec<PathBuf> = [Some(ours), pin].into_iter().flatten().collect();
    let expected = "\
'P' depends on axioms: [P]
'p' depends on axioms: [P, p]
'pq' depends on axioms: [P, Q, pq]
'usesP' depends on axioms: [P, p]
'usesBoth' depends on axioms: [P, Q, p, pq]
'free' does not depend on any axioms
'viaHidden' depends on axioms: [P, Q, p, pq]
'ofQ' depends on axioms: [Q]
'T' depends on axioms: [P]
'T.mk' depends on axioms: [P]
'T.rec' depends on axioms: [P]
'made' depends on axioms: [P, p]
'shown' depends on axioms: [P, p]
'r' depends on axioms: [Q, r]
'again' depends on axioms: [P, Q, p, pq]
'both' depends on axioms: [Q, r]
'own' depends on axioms: [P, Q, p, pq]
";
    for writer in &leans {
        let scratch = ScratchRoot::suite("module-axioms").unwrap();
        let printed = compile(writer, &scratch, "Library", LIBRARY);
        assert_eq!(
            printed,
            "'_private.Library.0.hidden' depends on axioms: [P, Q, p, pq]
'viaHidden' depends on axioms: [P, Q, p, pq]
'T' depends on axioms: [P]
",
            "{}",
            writer.display()
        );
        compile(writer, &scratch, "Middle", MIDDLE);
        for reader in &leans {
            // A theorem of a `module` file that is not `public` has a private name.
            for (file, header, own) in [
                (
                    "Module",
                    "module\nprelude\npublic import Middle\n",
                    "_private.Module.0.own",
                ),
                ("Plain", "prelude\nimport Middle\n", "own"),
            ] {
                assert_eq!(
                    compile(reader, &scratch, file, &format!("{header}{NAMES}")),
                    expected.replace("'own'", &format!("'{own}'")),
                    "{file}, written by {} and read by {}",
                    writer.display(),
                    reader.display()
                );
            }
        }
    }
}

/// The table of one module and its declarations with their proofs.
fn module(library: &Path, path: &Path) -> (Vec<ExportedAxiomsEntry>, Vec<ConstantInfo>) {
    let read = |extension: &str| std::fs::read(path.with_extension(extension)).ok();
    let artifact = read("olean").unwrap();
    let (server, private) = (read("olean.server"), read("olean.private"));
    let name = path.strip_prefix(library).unwrap().with_extension("");
    let name = Name::from_components(name.iter().map(|part| part.to_str().unwrap()));
    let blocks: Vec<_> = OleanView::parse(&artifact)
        .unwrap()
        .extension_payloads(WalkBudget::default(), 1 << 28)
        .unwrap()
        .into_iter()
        .filter(|block| block.name == source_extensions::exported_axioms_extension_name())
        .collect();
    let table = source_extensions::decode(&blocks, DecodeLimits::default())
        .unwrap()
        .exported_axioms;
    let decoded = fln::decode_olean_module_input(
        &OleanModuleInput {
            name: &name,
            artifact: &artifact,
            server_artifact: server.as_deref(),
            private_artifact: private.as_deref(),
        },
        OleanCheckLimits::new(1 << 30, Budget::for_stack_bytes(64 * 1024 * 1024)),
    )
    .unwrap();
    (table, decoded.constants)
}

/// For all of the pinned `Init`, the table says what we find in the proofs themselves, but for one
/// defect of the pin. While `CollectAxioms.collect` is at an inductive type or a constructor, it
/// takes that to depend on nothing (vendored `Lean/Util/CollectAxioms.lean:59-62`), and it keeps the
/// lists that it makes of the rest of the cycle meanwhile. They lack axioms, and so do the lists of
/// all that mentions these declarations: `Float32.toBits` is said to depend on none. We list them.
#[test]
fn the_tables_of_the_pinned_library_are_what_its_proofs_say() {
    let Some(library) = reference_lib() else {
        return;
    };
    let mut pending = vec![library.join("Init")];
    let mut paths = vec![library.join("Init.olean")];
    while let Some(directory) = pending.pop() {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
            } else if path
                .extension()
                .is_some_and(|extension| extension == "olean")
            {
                paths.push(path);
            }
        }
    }
    let modules: Vec<_> = std::thread::scope(|threads| {
        let parts = paths.chunks(paths.len().div_ceil(8)).map(|paths| {
            let library = &library;
            let read = move || paths.iter().map(|path| module(library, path));
            std::thread::Builder::new()
                .stack_size(64 * 1024 * 1024)
                .spawn_scoped(threads, move || read().collect::<Vec<_>>())
                .unwrap()
        });
        let parts: Vec<_> = parts.collect();
        parts
            .into_iter()
            .flat_map(|part| part.join().unwrap())
            .collect()
    });
    let constants: HashMap<&Name, &ConstantInfo> = modules
        .iter()
        .flat_map(|(_, constants)| constants)
        .map(|constant| (constant.name(), constant))
        .collect();
    let rows: Vec<&ExportedAxiomsEntry> = modules.iter().flat_map(|(table, _)| table).collect();
    assert!(rows.len() > 50_000, "{} rows", rows.len());
    let names: Vec<Name> = rows.iter().map(|row| row.declaration.clone()).collect();
    let lists = fln::axioms::collect_each::<()>(
        &names,
        |name| constants.get(name).copied(),
        |_| None,
        |_| Ok(()),
    )
    .unwrap();
    // The same if the lists of the types and constructors were what the pin says they are.
    let in_cycles: HashMap<&Name, (ConstantInfo, &[Name])> = rows
        .iter()
        .filter_map(|row| match constants[&row.declaration] {
            info @ (ConstantInfo::Induct(_) | ConstantInfo::Ctor(_)) => {
                let stand_in = ConstantInfo::Axiom(AxiomVal {
                    base: info.constant_val().clone(),
                    is_unsafe: false,
                });
                Some((&row.declaration, (stand_in, &row.axioms[..])))
            }
            _ => None,
        })
        .collect();
    let as_the_pin = fln::axioms::collect_each::<()>(
        &names,
        |name| match in_cycles.get(name) {
            Some((stand_in, _)) => Some(stand_in),
            None => constants.get(name).copied(),
        },
        |name| in_cycles.get(name).map(|(_, axioms)| *axioms),
        |_| Ok(()),
    )
    .unwrap();
    let mut seen: BTreeMap<&[Name], usize> = BTreeMap::new();
    let mut lacking = 0;
    for ((row, list), as_the_pin) in rows.iter().zip(&lists).zip(&as_the_pin) {
        let name = row.declaration.to_display_string();
        assert_eq!(**as_the_pin, *row.axioms, "{name}");
        assert!(
            row.axioms.iter().all(|axiom| list.contains(axiom)),
            "{name}"
        );
        lacking += usize::from(**list != *row.axioms);
        *seen.entry(list).or_default() += 1;
    }
    assert!(
        (1..rows.len() / 100).contains(&lacking),
        "{lacking} lists lack axioms"
    );
    // The three axioms of Lean's logic occur together, in the order of `Name.lt`, and there are
    // declarations that need none.
    let all = ["propext", "Classical.choice", "Quot.sound"]
        .map(|axiom| Name::from_components(axiom.split('.')));
    assert!(seen.contains_key(&all[..]));
    assert!(seen.contains_key(&[][..]));
}
