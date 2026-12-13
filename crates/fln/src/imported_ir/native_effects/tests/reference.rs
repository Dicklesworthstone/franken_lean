//! Actual compiler-produced stateful IR, compared with the pinned Reference.
//! Subprocess execution is test-only; production execution remains on Golem.

use super::*;
use std::path::PathBuf;
use std::process::Command;

#[test]
fn live_pinned_local_state_matches_reference_and_canonical_replay() {
    let reference = std::env::var_os("FLN_REFERENCE_LEAN")
        .map(PathBuf::from)
        .or_else(|| {
            let lib = PathBuf::from(std::env::var_os("FLN_REFERENCE_LIB")?);
            Some(lib.parent()?.parent()?.join("bin/lean"))
        });
    let Some(reference) = reference else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference is required for live imported state IR"
        );
        eprintln!("SKIP: live imported state IR requires the pinned Reference");
        return;
    };
    let lock = include_str!("../../../../../../SUITE.lock");
    let pin = lock
        .lines()
        .find(|line| line.starts_with("reference "))
        .and_then(|line| {
            line.split_whitespace()
                .find_map(|s| s.strip_prefix("commit="))
        })
        .expect("SUITE.lock Reference commit");
    let version = Command::new(&reference).arg("--githash").output().unwrap();
    assert!(version.status.success());
    assert_eq!(String::from_utf8(version.stdout).unwrap().trim(), pin);

    let root = std::env::var_os("FLN_IR_REFERENCE_ARTIFACTS")
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    std::fs::create_dir_all(&root).unwrap();
    let unique = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = root.join(format!("state-reference-{}-{unique}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let source = include_str!("../../../../../fln-olean/fixtures/ir/NativeStateModule.lean");
    std::fs::write(dir.join("NativeStateModule.lean"), source).unwrap();
    let generated = Command::new(&reference)
        .current_dir(&dir)
        .args(["-o", "NativeStateModule.olean", "NativeStateModule.lean"])
        .output()
        .unwrap();
    std::fs::write(dir.join("compile.stdout"), &generated.stdout).unwrap();
    std::fs::write(dir.join("compile.stderr"), &generated.stderr).unwrap();
    assert!(
        generated.status.success(),
        "Reference compilation failed in {dir:?}: {}{}",
        String::from_utf8_lossy(&generated.stdout),
        String::from_utf8_lossy(&generated.stderr),
    );
    let bytes = std::fs::read(dir.join("NativeStateModule.ir")).unwrap();
    let module = crate::imported_ir::decode_test_ir(
        &dir.join("NativeStateModule.ir"),
        &bytes,
        32 * 1024 * 1024,
    )
    .unwrap();
    std::fs::write(dir.join("decoded-ir.txt"), format!("{module:#?}")).unwrap();
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            reference
                .parent()
                .unwrap()
                .parent()
                .unwrap()
                .join("lib/lean")
        });
    let state_bytes = std::fs::read(library.join("Init/System/ST.ir")).unwrap();
    let state_module = crate::imported_ir::decode_test_ir(
        &library.join("Init/System/ST.ir"),
        &state_bytes,
        32 * 1024 * 1024,
    )
    .unwrap();
    std::fs::write(
        dir.join("state-library-ir.txt"),
        format!("{state_module:#?}"),
    )
    .unwrap();
    let partition_path = std::env::var_os("FLN_REFERENCE_PARTITION")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            fln_core::checked_workspace_root!().join("contracts/builtin_partition.tsv")
        });
    let partition = VerifiedPartition::from_pinned_tsv(
        &std::fs::read_to_string(&partition_path).unwrap_or_else(|error| {
            panic!("pinned partition {}: {error}", partition_path.display())
        }),
    )
    .unwrap();
    let users: BTreeSet<_> = module
        .decls
        .iter()
        .filter_map(|decl| match decl {
            IrDecl::Function { name, .. } => Some(name.clone()),
            _ => None,
        })
        .collect();
    let boxed_partials: BTreeSet<_> = module
        .decls
        .iter()
        .flat_map(|declaration| match declaration {
            IrDecl::Function { body, .. } => body.bodies(),
            IrDecl::Extern { .. } => Vec::new(),
        })
        .flat_map(|body| &body.stmts)
        .filter_map(|statement| match statement {
            IrStmt::VDecl {
                expr: IrExpr::Pap { function, .. },
                ..
            } => Some(function.clone()),
            _ => None,
        })
        .collect();
    for operation in CELL_ROWS.into_iter().chain(["ST.Prim.Ref.take"]) {
        assert!(
            boxed_partials.contains(&Name::str(name(operation), "_boxed")),
            "{operation} partial application optimized away; {dir:?}"
        );
    }
    let modules = [module, state_module];

    let cases = [
        ("localStateAnswer", 0),
        ("localStateAnswer", 7),
        ("localStateAnswer", u64::MAX),
        ("localStateSharedAnswer", 19),
        ("localStateClosureAnswer", 23),
        ("localStateArrayAnswer", 42),
        ("localStateModifyAnswer", 0),
        ("localStateModifyAnswer", u64::MAX),
        ("localStateArrayModifyAnswer", 42),
        ("localStateModifyClosureAnswer", 19),
        ("localStateModifyClosureAnswer", u64::MAX),
        ("localStateBoxedAnswer", 0),
        ("localStateBoxedAnswer", 19),
        ("localStateBoxedAnswer", u64::MAX),
        ("localStateBoxedTakeAnswer", 0),
        ("localStateBoxedTakeAnswer", 23),
        ("localStateBoxedTakeAnswer", u64::MAX),
    ];
    let mut oracle_source = source.to_owned();
    for (entry, value) in cases {
        oracle_source.push_str(&format!("\n#eval {entry} {value}\n"));
    }
    std::fs::write(dir.join("Oracle.lean"), oracle_source).unwrap();
    let oracle = Command::new(&reference)
        .current_dir(&dir)
        .arg("Oracle.lean")
        .output()
        .unwrap();
    std::fs::write(dir.join("oracle.stdout"), &oracle.stdout).unwrap();
    std::fs::write(dir.join("oracle.stderr"), &oracle.stderr).unwrap();
    assert!(
        oracle.status.success(),
        "Reference oracle failed: {}{}",
        String::from_utf8_lossy(&oracle.stdout),
        String::from_utf8_lossy(&oracle.stderr),
    );
    let output = String::from_utf8(oracle.stdout).unwrap();
    let expected: Vec<_> = output.lines().collect();
    assert_eq!(
        expected.len(),
        cases.len(),
        "unexpected oracle output: {output}"
    );
    assert!(
        expected
            .iter()
            .all(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
    );

    let mut observed = BTreeSet::new();
    for ((entry, value), expected) in cases.into_iter().zip(expected) {
        let compiled = compile(
            &modules,
            &name(entry),
            &[EntryArgument::Nat(IrNat::Small(value))],
            &partition,
            &users,
            IrExecutionLimits::default(),
        )
        .unwrap_or_else(|error| panic!("{entry} {value}: {error:?}; artifacts {dir:?}"));
        assert_nat_replay(&compiled, expected);
        assert!(compiled.reference_functions().iter().all(|function| {
            CELL_ROWS
                .into_iter()
                .chain(["ST.Prim.Ref.take"])
                .all(|operation| {
                    function.name != name(operation)
                        && function.name != Name::str(name(operation), "_boxed")
                })
        }));
        let stopped = compiled.execute(
            ExecutionLimits {
                max_steps: 0,
                ..ExecutionLimits::default()
            },
            None,
        );
        assert!(matches!(stopped.outcome, Outcome::Inconclusive(_)));
        let cancel = || true;
        let cancelled = compiled.execute(ExecutionLimits::default(), Some(&cancel));
        assert!(matches!(cancelled.outcome, Outcome::Inconclusive(_)));
        assert_nat_replay(&compiled, expected);
        assert!(
            compiled
                .reference_functions()
                .iter()
                .any(|function| function.name == name("runST._redArg")
                    && function.producer() == "reference")
        );
        if entry.contains("Modify") {
            assert!(
                compiled
                    .native_externs()
                    .iter()
                    .any(|row| row == "extern:ST.Prim.Ref.take"),
                "{entry} did not retain its take-based implementation; {dir:?}"
            );
        }
        observed.extend(compiled.native_externs().iter().cloned());
        eprintln!("live Reference and Golem: {entry} {value} = {expected}");
    }
    // Do not count an optimized-away program as native state coverage.
    for operation in CELL_ROWS.into_iter().chain(["ST.Prim.Ref.take"]) {
        assert!(
            observed.contains(&format!("extern:{operation}")),
            "{operation}; {dir:?}"
        );
    }
}
