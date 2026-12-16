//! Per-module council frontier over a closed `.olean` set (bead
//! `franken_lean-z8j.1.16`): a failing module blocks exactly its dependents, an
//! independent sibling is still checked, and nothing is checked against a failed
//! import. Typed SKIP without the pin; `FLN_REQUIRE_REFERENCE=1` makes absence fail.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};

use fln::{
    Budget, Engine, Environment, KVMap, Name, OleanCheckError, OleanCheckLimits, OleanFrontier,
    OleanFrontierEvent, OleanFrontierJobs, OleanModuleInput, OleanModuleVerdict,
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

fn name(module: &str) -> Name {
    Name::from_components(module.split('.'))
}

#[test]
fn a_failing_module_blocks_only_its_dependents() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent (set FLN_REQUIRE_REFERENCE=1 to fail)");
        return;
    };
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            // Init.Coe and Init.MethodSpecsSimp each import only Init.Prelude;
            // Init.Notation imports Init.Coe.
            let modules = [
                "Init.Prelude",
                "Init.Coe",
                "Init.Notation",
                "Init.MethodSpecsSimp",
            ];
            let names: Vec<Name> = modules.iter().map(|module| name(module)).collect();
            let mut parts: Vec<[Vec<u8>; 3]> =
                modules.iter().map(|module| read_parts(&lib, module)).collect();
            let limits =
                OleanCheckLimits::new(256 * 1024 * 1024, Budget::for_stack_bytes(STACK));

            // The old midpoint mutation is a negative control at v4.36.0.
            // It leaves every declaration intact. Keep it separate from the
            // format error that must block Init.Notation.
            assert_eq!(fln::OLEAN_PIN_TAG, "v4.36.0");
            let [exported, server, private] = &parts[1];
            let decode = |bytes: &[u8]| {
                fln::decode_olean_module_artifacts(bytes, server, private, limits.decode)
                    .expect("decode Init.Coe")
                    .constants
            };
            let mut changed = exported.clone();
            let middle = changed.len() / 2;
            changed[middle] ^= 0xFF;
            changed[middle + 1] ^= 0xFF;
            assert_eq!(decode(exported), decode(&changed));

            // Leave the public import graph readable for planning. The
            // private part must be decoded before admitting this module.
            parts[1][2][0] ^= 0xFF;
            let [exported, server, private] = &parts[1];
            assert!(matches!(
                fln::decode_olean_module_artifacts(exported, server, private, limits.decode),
                Err(fln::OleanDecodeError::CompanionRegion {
                    part: fln::OleanCompanionPart::Private,
                    error: fln::OleanRegionError::BadMagic,
                })
            ));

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
            let mut observed = Vec::new();
            let mut started = Vec::new();
            // (position, decided?) in arrival order, for the settle-before-decide law.
            let mut arrivals = Vec::new();
            let frontier = Engine::from_environment(Environment::new())
                .check_olean_frontier_observed(&inputs, &KVMap::new(), limits, &mut |event| {
                    match event {
                        OleanFrontierEvent::Started {
                            position, module, ..
                        } => started.push((position, module.clone())),
                        OleanFrontierEvent::Settled { position, row, .. } => {
                            arrivals.push((position, false, row.name.clone()));
                        }
                        OleanFrontierEvent::Retrying { .. } => {
                            panic!("this fixture did not refuse host memory")
                        }
                        OleanFrontierEvent::Decided {
                            position,
                            total,
                            row,
                        } => {
                            arrivals.push((position, true, row.name.clone()));
                            observed.push((position, total, row.name.clone()));
                        }
                    }
                })
                .expect("the set itself is well formed");

            assert_eq!(frontier.rows.len(), 4, "every module gets exactly one row");
            // The observer (behind `check-olean --continue --progress`) sees every
            // row once, in the returned order, as it is decided.
            let expected: Vec<(usize, usize, Name)> = frontier
                .rows
                .iter()
                .enumerate()
                .map(|(index, row)| (index + 1, 4, row.name.clone()))
                .collect();
            assert_eq!(observed, expected);
            // Every row also settles exactly once, at its own position and before
            // it is decided (bead fln-frontier-oom-abort-w9dx): the settle line is
            // what survives a crash that holds the decided stream back.
            for (position, _, name) in &expected {
                let settled: Vec<usize> = arrivals
                    .iter()
                    .enumerate()
                    .filter(|(_, (at, decided, _))| at == position && !decided)
                    .map(|(index, _)| index)
                    .collect();
                assert_eq!(settled.len(), 1, "{name:?} settles exactly once");
                let decided = arrivals
                    .iter()
                    .position(|(at, decided, _)| at == position && *decided)
                    .expect("every row is decided");
                assert!(settled[0] < decided, "{name:?} settles before it is decided");
                assert_eq!(&arrivals[settled[0]].2, name, "the settle line names its module");
            }
            // Only modules that reach the council start: the undecodable Init.Coe and
            // its blocked dependent are decided without starting.
            let accepted: Vec<(usize, Name)> = frontier
                .rows
                .iter()
                .enumerate()
                .filter(|(_, row)| matches!(row.verdict, OleanModuleVerdict::Accepted { .. }))
                .map(|(index, row)| (index + 1, row.name.clone()))
                .collect();
            assert_eq!(started, accepted);
            let verdict = |module: &str| {
                &frontier
                    .rows
                    .iter()
                    .find(|row| row.name == name(module))
                    .expect("a row per module")
                    .verdict
            };
            assert!(matches!(
                verdict("Init.Coe"),
                OleanModuleVerdict::Failed(OleanCheckError::ModuleDecode {
                    error: fln::OleanDecodeError::CompanionRegion {
                        part: fln::OleanCompanionPart::Private,
                        error: fln::OleanRegionError::BadMagic,
                    },
                    ..
                })
            ));
            assert!(
                matches!(verdict("Init.Notation"), OleanModuleVerdict::Blocked { by } if *by == name("Init.Coe")),
                "a dependent of a failed module is blocked, never checked"
            );
            assert!(matches!(
                verdict("Init.Prelude"),
                OleanModuleVerdict::Accepted { declarations: 2352 }
            ));
            assert!(
                matches!(verdict("Init.MethodSpecsSimp"), OleanModuleVerdict::Accepted { declarations: 16 }),
                "an independent sibling of the failed module is still checked"
            );
            let engine = frontier.engine.as_ref().expect("the accepted modules merge");
            let admitted: Vec<&Name> = engine.imported_modules().iter().collect();
            assert_eq!(
                admitted,
                [&name("Init.MethodSpecsSimp"), &name("Init.Prelude")],
                "the engine holds exactly the accepted modules"
            );

            // The same set over four threads. Each module is checked against its
            // own import closure, so the rows and the engine cannot depend on
            // what ran beside it: Init.Coe and Init.MethodSpecsSimp are both
            // ready once the Prelude is decided, and here they run at once.
            let parallel = Engine::from_environment(Environment::new())
                .check_olean_frontier_scheduled(
                    &inputs,
                    &KVMap::new(),
                    limits,
                    OleanFrontierJobs {
                        threads: std::num::NonZeroUsize::new(4).expect("nonzero"),
                        worker_stack_bytes: STACK,
                    },
                    &mut |_| {},
                )
                .expect("the set itself is well formed");
            let summary = |frontier: &OleanFrontier| -> Vec<(Name, String)> {
                frontier
                    .rows
                    .iter()
                    .map(|row| (row.name.clone(), format!("{:?}", row.verdict)))
                    .collect()
            };
            assert_eq!(summary(&parallel), summary(&frontier));
            let parallel_engine = parallel.engine.as_ref().expect("the accepted modules merge");
            assert_eq!(
                parallel_engine.imported_modules(),
                engine.imported_modules()
            );
            assert_eq!(
                parallel_engine.logical_root(&KVMap::new()),
                engine.logical_root(&KVMap::new()),
                "the same accepted constants, whatever the thread count"
            );
        })
        .expect("spawn the checking thread")
        .join()
        .expect("the checking thread completes");
}

/// FL-INV-07 (bead `fln-s97y`): a module whose planning budget runs out was not
/// answered, so its row is `Inconclusive`, never `Failed`, and its dependent is
/// still blocked. The planted limit is the only difference from the control
/// above, where the same Prelude is accepted.
#[test]
fn a_planted_planning_limit_is_inconclusive_and_still_blocks_dependents() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent (set FLN_REQUIRE_REFERENCE=1 to fail)");
        return;
    };
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let modules = ["Init.Prelude", "Init.Coe"];
            let names: Vec<Name> = modules.iter().map(|module| name(module)).collect();
            let parts: Vec<[Vec<u8>; 3]> =
                modules.iter().map(|module| read_parts(&lib, module)).collect();
            let mut limits =
                OleanCheckLimits::new(256 * 1024 * 1024, Budget::for_stack_bytes(STACK));
            limits.max_dependency_presentations = 0;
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
            let frontier = Engine::from_environment(Environment::new())
                .check_olean_frontier_observed(&inputs, &KVMap::new(), limits, &mut |_| {})
                .expect("the set itself is well formed");
            let verdict = |module: &str| {
                &frontier
                    .rows
                    .iter()
                    .find(|row| row.name == name(module))
                    .expect("a row per module")
                    .verdict
            };
            assert!(
                matches!(
                    verdict("Init.Prelude"),
                    OleanModuleVerdict::Inconclusive(fln::Inconclusive {
                        cause: fln_core::outcome::InconclusiveCause::ResourceExhausted { usage },
                        ..
                    }) if usage.allowed == 0 && usage.is_genuine_exhaustion()
                ),
                "a planning budget stop is a non-answer, got {:?}",
                verdict("Init.Prelude")
            );
            assert!(
                matches!(verdict("Init.Coe"), OleanModuleVerdict::Blocked { by } if *by == name("Init.Prelude")),
                "a dependent of an unanswered module is blocked, never checked"
            );
            assert!(
                frontier
                    .engine
                    .as_ref()
                    .expect("nothing accepted merges trivially")
                    .imported_modules()
                    .is_empty()
            );
        })
        .expect("spawn the checking thread")
        .join()
        .expect("the checking thread completes");
}
