//! Imports put together from sealed modules, against the same imports made from nothing.
use super::*;
use crate::source_check::modules::imported::tests::{
    closure, inputs, limits, n, on_import_stack, pinned_lib,
};
use crate::source_check::modules::reuse::tests::{Directory, identity, import_with, reuse};
use crate::*;
use fln_admission::reuse::{
    ImportAdmission, ImportPostureReport, ImportPostureRequest, RecordWrite,
};
use fln_env::base_layer::BaseHygienicScanError;

type Files = Vec<(Name, [Vec<u8>; 3])>;

/// The files of these `prelude` modules, each of which comes after those it imports.
fn built(sources: &[(&str, &str)]) -> Files {
    let names: Vec<_> = sources.iter().map(|(name, _)| n(name)).collect();
    (0..sources.len())
        .map(|at| build(&names, sources, at))
        .collect()
}

/// The files of the module at `at`, built with those it needs and no others.
fn build(names: &[Name], sources: &[(&str, &str)], at: usize) -> (Name, [Vec<u8>; 3]) {
    let mut wanted = vec![at];
    for at in (0..=at).rev().filter(|at| *at < sources.len()) {
        if wanted.contains(&at) {
            let imports = sources[at]
                .1
                .lines()
                .filter_map(|line| line.strip_prefix("import "));
            wanted.extend(imports.map(|name| {
                (sources.iter().position(|(other, _)| *other == name))
                    .expect("a module that is here")
            }));
        }
    }
    wanted.sort_unstable();
    wanted.dedup();
    let modules: Vec<_> = (wanted.iter())
        .map(|at| SourceModuleInput {
            name: &names[*at],
            source: sources[*at].1.as_bytes(),
        })
        .collect();
    let mut built = Engine::builder()
        .build_empty()
        .compile_source_modules(
            &modules,
            &names[at],
            &KVMap::new(),
            crate::source_check::modules::SourceModuleCheckLimits::new(SourceCheckLimits::new(
                EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
            )),
            OleanWriteBudget::default(),
        )
        .expect("the modules build")
        .into_complete()
        .expect("the modules build completely");
    built
        .artifacts
        .retain(|artifact| artifact.name == names[at]);
    let artifact = built.artifacts.remove(0);
    let [server, private] = artifact
        .companions
        .map_or_else(Default::default, |parts| [parts.server, parts.private]);
    (artifact.name, [artifact.bytes, server, private])
}

/// Those of `files` that an import of `roots` consists of.
fn needed(files: &Files, roots: &[Name]) -> Files {
    let (mut pending, mut found) = (roots.to_vec(), BTreeMap::new());
    while let Some(name) = pending.pop() {
        let (_, parts) = files.iter().find(|(other, _)| *other == name).unwrap();
        let decode = limits(1).check.decode;
        pending.extend(crate::olean_module_imports(&parts[0], decode).unwrap());
        if found.insert(name.clone(), parts.clone()).is_some() {
            pending.retain(|other| !found.contains_key(other));
        }
    }
    found.into_iter().collect()
}

fn import(
    files: &Files,
    roots: &[Name],
    posture: ImportPostureRequest<'_>,
) -> (SourceOleanImport, ImportPostureReport) {
    let files = needed(files, roots);
    import_with(&inputs(&files), roots, posture)
}

/// What an import with the files of `store` gives, which must be what it gives without them.
fn checked_import(
    files: &Files,
    roots: &[&str],
    store: &Directory,
) -> (SourceOleanImport, ImportPostureReport) {
    let roots: Vec<_> = roots.iter().map(|root| n(root)).collect();
    let (import_, report) = import(files, &roots, reuse(identity("units"), store));
    let (plain, _) = import(files, &roots, ImportPostureRequest::Recheck);
    if import_.engine.environment().has_base_layer() {
        let bounds = limits(1);
        let sealing = Sealing::new(&plain, &bounds).unwrap();
        same_import(&sealing, &import_, bounds.check.admission).unwrap();
    }
    assert_eq!(import_.result_logical_root, plain.result_logical_root);
    assert_eq!(import_.modules, plain.modules);
    let constants = |import: &SourceOleanImport| -> BTreeMap<Name, ConstantInfo> {
        (import.engine.environment().constants())
            .map(|(name, info)| (name.clone(), info.clone()))
            .collect()
    };
    let (expected, found) = (constants(&plain), constants(&import_));
    assert!(expected == found, "constants");
    assert_eq!(
        import_.engine.environment().constants().count(),
        expected.len(),
        "each once"
    );
    (import_, report)
}

fn from_units(import: &(SourceOleanImport, ImportPostureReport)) -> bool {
    let (import, report) = import;
    let sealed = import.engine.environment().has_base_layer();
    if sealed {
        assert_eq!(report.record_write, RecordWrite::NotAttempted);
        assert_eq!(report.admission, ImportAdmission::Reused);
        assert_eq!(report.reused_modules, import.modules.len());
    }
    sealed
}

/// The files with this extension: bundles, sets or lists.
fn files_of(store: &Directory, kind: &str) -> Vec<PathBuf> {
    let directory = store.base_image_directory().unwrap();
    let directory = match kind {
        "set" => sets_in(directory),
        _ => directory.to_path_buf(),
    };
    let files = std::fs::read_dir(directory).into_iter().flatten();
    let mut files: Vec<_> = files
        .map(|file| file.unwrap().path())
        .filter(|file| file.extension().is_some_and(|extension| extension == kind))
        .collect();
    files.sort();
    files
}

fn counts(store: &Directory) -> [usize; 3] {
    ["baseimg", "set", "list"].map(|kind| files_of(store, kind).len())
}

const BASE: (&str, &str) = (
    "Base",
    "prelude\nuniverse u\n\
     inductive Eq {α : Sort u} : α → α → Prop where\n  | refl (a : α) : Eq a a\n\
     theorem rfl {α : Sort u} {a : α} : Eq a a := Eq.refl a\n\
     theorem Base.keep (P : Prop) (h : P) : P := h\n",
);

/// One import seals its modules. Every other list of them is then put together from these, and
/// from the second time on by its own list.
#[test]
fn every_list_of_sealed_modules_is_the_import_of_that_list() {
    let files = built(&[
        BASE,
        (
            "A",
            "prelude\nimport Base\ntheorem A.a (P : Prop) : Eq P P := rfl\n",
        ),
        (
            "B",
            "prelude\nimport Base\ntheorem B.b (P : Prop) : Eq P P := Eq.refl P\n",
        ),
        (
            "C",
            "prelude\nimport B\nnoncomputable def C.c (P : Prop) := P\n",
        ),
        ("All", "prelude\nimport A\nimport C\n"),
    ]);
    on_import_stack(|| {
        let store = Directory::new();
        assert!(!from_units(&checked_import(&files, &["All"], &store)));
        assert_eq!(counts(&store), [1, 1, 1]);
        let mut lists = 1;
        for roots in [
            &["Base"][..],
            &["A"],
            &["C"],
            &["B", "A"],
            &["A", "B"],
            &["A", "C", "Base"],
            &["All"],
        ] {
            for again in [false, true] {
                let import = checked_import(&files, roots, &store);
                assert!(from_units(&import), "{roots:?}");
                let shown = |name| import.0.engine.environment().contains(&n(name));
                assert!(shown("Eq.refl") && shown("Base.keep"));
                let reached = |of: &[&str]| roots.iter().any(|root| of.contains(root));
                assert_eq!(shown("A.a"), reached(&["A", "All"]));
                assert_eq!(shown("B.b"), reached(&["B", "C", "All"]));
                assert_eq!(shown("C.c"), reached(&["C", "All"]));
                lists += usize::from(!again && roots != ["All"]);
                assert_eq!(counts(&store), [1, 1, lists]);
            }
        }
    });
}

/// A module that is new to the store brings a bundle of its own. The others stay where they are,
/// and an import may use modules of several bundles.
#[test]
fn only_new_modules_are_sealed_again() {
    let same = "theorem Same.s (P : Prop) (h : P) : P := h\n";
    let files = built(&[
        BASE,
        (
            "A",
            &format!("prelude\nimport Base\n{same}theorem A.a (P : Prop) : Eq P P := rfl\n"),
        ),
        (
            "B",
            &format!("prelude\nimport Base\n{same}theorem B.b (P : Prop) : Eq P P := rfl\n"),
        ),
    ]);
    on_import_stack(|| {
        let store = Directory::new();
        assert!(!from_units(&checked_import(&files, &["A"], &store)));
        assert_eq!(counts(&store), [1, 1, 1]);
        assert!(!from_units(&checked_import(&files, &["A", "B"], &store)));
        assert_eq!(counts(&store), [2, 2, 2]);
        // `Same.s` is in both bundles, and once in the import.
        assert!(from_units(&checked_import(&files, &["A", "B"], &store)));
        assert!(from_units(&checked_import(&files, &["B", "A"], &store)));
        assert!(from_units(&checked_import(&files, &["B"], &store)));
        assert_eq!(counts(&store), [2, 2, 4]);
    });
}

/// Of two proofs of one theorem an import keeps the first. It can lend the module of the other
/// one only to imports that have the first too.
#[test]
fn a_module_whose_copy_was_not_kept_is_not_used_without_the_kept_one() {
    let files = built(&[
        BASE,
        (
            "A",
            "prelude\nimport Base\ntheorem dup (P : Prop) (h : P) : P := h\n",
        ),
        (
            "B",
            "prelude\nimport Base\ntheorem dup (P : Prop) (h : P) : P := Base.keep P h\n",
        ),
    ]);
    on_import_stack(|| {
        let store = Directory::new();
        let both = checked_import(&files, &["A", "B"], &store).0;
        let kept = both.engine.environment().find(&n("dup")).unwrap();
        let other = ["A", "B"].map(|root| {
            let import = checked_import(&files, &[root], &store);
            let own = import.0.engine.environment().find(&n("dup")).unwrap();
            // The one that has the kept copy comes from the set, the other from its files.
            assert_eq!(from_units(&import), own == kept);
            own == kept
        });
        assert_ne!(other[0], other[1]);
        // Now both are sealed, one of them twice, and each import takes the right one.
        for roots in [&["A"][..], &["B"], &["A", "B"]] {
            assert!(from_units(&checked_import(&files, roots, &store)));
        }
    });
}

/// A theorem that two modules tag counts for the first of them that an import has.
#[test]
fn a_repeated_reflexivity_tag_counts_where_it_comes_first() {
    let dup = "theorem dup (P : Prop) : Eq P P := rfl\n";
    let files = built(&[
        BASE,
        ("A", &format!("prelude\nimport Base\n{dup}")),
        (
            "B",
            &format!("prelude\nimport Base\n{dup}theorem B.b (P : Prop) : Eq P P := rfl\n"),
        ),
    ]);
    on_import_stack(|| {
        let store = Directory::new();
        checked_import(&files, &["A", "B"], &store);
        let tags = |roots| {
            let import = checked_import(&files, roots, &store);
            assert!(from_units(&import));
            let tags = |module| {
                let report = import
                    .0
                    .modules
                    .iter()
                    .find(|report| report.module == n(module));
                report.map(|report| report.defeq)
            };
            (tags("A"), tags("B"))
        };
        assert_eq!(tags(&["A", "B"]), (Some(1), Some(1)));
        assert_eq!(tags(&["B", "A"]), (Some(0), Some(2)));
        assert_eq!(tags(&["B"]), (None, Some(2)));
    });
}

/// The same for modules as Lean itself writes them, with every kind of metadata there is in them.
#[test]
fn lists_of_library_modules_are_the_imports_of_these_lists() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let files = closure(
        &lib,
        &["Init.Data.Cast", "Init.Data.Option.Coe", "Init.SizeOf"],
    );
    on_import_stack(|| {
        let store = Directory::new();
        let all = ["Init.Data.Cast", "Init.Data.Option.Coe", "Init.SizeOf"];
        assert!(!from_units(&checked_import(&files, &all, &store)));
        assert_eq!(counts(&store), [1, 1, 1]);
        for roots in [
            &["Init.Prelude"][..],
            &["Init.SizeOf"],
            &["Init.SizeOf", "Init.Data.Cast"],
            &all,
        ] {
            assert!(from_units(&checked_import(&files, roots, &store)));
        }
    });
}

/// Files that are missing, damaged, exchanged or made by other code are as good as none.
#[test]
fn a_file_that_is_not_what_it_should_be_is_not_used() {
    let files = built(&[
        BASE,
        (
            "A",
            "prelude\nimport Base\ntheorem A.a (P : Prop) : Eq P P := rfl\n",
        ),
        (
            "B",
            "prelude\nimport Base\ntheorem B.b (P : Prop) : Eq P P := rfl\n",
        ),
    ]);
    on_import_stack(|| {
        let store = Directory::new();
        checked_import(&files, &["A", "B"], &store);
        checked_import(&files, &["A"], &store);
        checked_import(&files, &["B"], &store);
        assert_eq!(counts(&store), [1, 1, 3]);
        let warm = |roots| from_units(&checked_import(&files, roots, &store));
        let bundle = files_of(&store, "baseimg").remove(0);
        let set = files_of(&store, "set").remove(0);
        let lists = files_of(&store, "list");
        let of = |path: &PathBuf| std::fs::read(path).unwrap();
        let (of_bundle, of_set, of_list) = (of(&bundle), of(&set), of(&lists[0]));

        // A list is only a shorter way to the same modules.
        for wrong in [&of(&lists[1])[..], &of_list[..of_list.len() / 2], &[]] {
            std::fs::write(&lists[0], wrong).unwrap();
            for roots in [&["A"][..], &["B"], &["A", "B"]] {
                assert!(warm(roots));
            }
            assert_eq!(of(&lists[0]), of_list, "made again");
        }

        // Without the set or the bundle the import is made from the files, and all is as before.
        let flipped = |bytes: &[u8], at: usize| {
            let mut bytes = bytes.to_vec();
            bytes[at] ^= 1;
            bytes
        };
        for (path, right, wrong) in [
            (&set, &of_set, flipped(&of_set, of_set.len() - 1)),
            (&set, &of_set, of_list.clone()),
            (
                &bundle,
                &of_bundle,
                flipped(&of_bundle, of_bundle.len() / 2),
            ),
            (
                &bundle,
                &of_bundle,
                of_bundle[..of_bundle.len() / 2].to_vec(),
            ),
        ] {
            std::fs::write(path, wrong).unwrap();
            assert!(!warm(&["A", "B"]));
            assert!(of(path) == **right, "sealed again");
            assert!(warm(&["A", "B"]) && warm(&["B"]));
        }

        // A set that has the right digest and still says something wrong. Its two last modules
        // are exchanged, so each has the key of the other.
        let shelf_limits = limits(1);
        let shelf = Shelf {
            directory: store.base_image_directory().unwrap(),
            checker: identity("units"),
            options: &KVMap::new(),
            limits: &shelf_limits,
        };
        let mut wrong = Set::read(&shelf, Digest([0; 32]), &of_set[32..]).unwrap();
        let len = wrong.units.len();
        let [a, b] = [wrong.units[len - 2].index, wrong.units[len - 1].index];
        (wrong.units[len - 2].index, wrong.units[len - 1].index) = (b, a);
        std::fs::write(&set, b"none").unwrap();
        write_sealed(
            &sets_in(shelf.directory).join("0.set"),
            &wrong.body(&shelf).unwrap(),
        )
        .unwrap();
        assert!(!warm(&["A"]));

        // Another checker finds nothing here.
        let (_, report) = import(&files, &[n("Base")], reuse(identity("other"), &store));
        assert_eq!(report.admission, ImportAdmission::Council);
        let other = Shelf {
            checker: identity("other"),
            ..shelf
        };
        assert!(Set::read(&other, Digest([0; 32]), &of_set[32..]).is_err());
    });
}

/// Whoever asks for less than the sealed import was allowed gets the refusal of that bound.
#[test]
fn modules_sealed_under_wider_bounds_are_not_used() {
    let files = built(&[
        BASE,
        (
            "A",
            "prelude\nimport Base\ntheorem A.a (P : Prop) : Eq P P := rfl\n",
        ),
    ]);
    on_import_stack(|| {
        let store = Directory::new();
        checked_import(&files, &["A"], &store);
        let roots = [n("Base")];
        let needed = needed(&files, &roots);
        let import = |limits| {
            Engine::from_environment(Environment::new()).import_olean_modules_with_posture(
                &inputs(&needed),
                &roots,
                &KVMap::new(),
                limits,
                reuse(identity("units"), &store),
                None,
            )
        };
        let mut tight = limits(1);
        tight.metadata.max_entries = 0;
        assert!(import(tight).is_err());
        let (import, _) = import(limits(1)).unwrap().into_complete().unwrap();
        assert!(import.engine.environment().has_base_layer());
    });
}

/// Some constants of several bundles answer like one image of these constants.
#[test]
fn gathered_constants_answer_like_an_image_of_them() {
    let files = built(&[
        BASE,
        (
            "A",
            "prelude\nimport Base\nclass K (P : Prop) where\n  k : P\ntheorem A.a (P : Prop) : Eq P P := rfl\n",
        ),
        (
            "B",
            "prelude\nimport Base\n@[reducible] noncomputable def B.b (P : Prop) := P\n",
        ),
    ]);
    on_import_stack(|| {
        let store = Directory::new();
        checked_import(&files, &["A"], &store);
        checked_import(&files, &["A", "B"], &store);
        let bounds = limits(1);
        let directory = store.base_image_directory().unwrap();
        let shelf = Shelf {
            directory,
            checker: identity("units"),
            options: &KVMap::new(),
            limits: &bounds,
        };
        let bundles: Vec<_> = files_of(&store, "baseimg")
            .iter()
            .map(|path| {
                let image = MappedBaseImage::open(path, None).unwrap();
                Bundle::open(&shelf, Digest(image.seal().inputs_digest)).unwrap()
            })
            .collect();
        assert_eq!(bundles.len(), 2);

        // One image of the same import.
        let (plain, _) = import(&files, &[n("A"), n("B")], ImportPostureRequest::Recheck);
        let whole = directory.join("whole");
        let key = ImportClosureKey(Digest([7; 32]));
        try_publish_sealed_base_image(&whole, key, shelf.checker, &bounds, &plain).unwrap();
        let image = MappedBaseImage::open(&whole, None).unwrap();

        let layers: Vec<_> = bundles
            .iter()
            .map(|bundle| Arc::clone(&bundle.layer))
            .collect();
        let total = layers.iter().map(|layer| layer.base_constant_count()).sum();
        let mut gathered = Gathered::new(layers.clone(), total, image.base_seal());
        let environment = plain.engine.environment();
        for (bundle, layer) in layers.iter().enumerate() {
            for slot in 0..layer.base_constant_count() as u32 {
                let name = layer.base_slot_name(slot).unwrap();
                let place = Place {
                    bundle: bundle as u32,
                    slot,
                };
                let digest = environment.decl_digest(&name).unwrap();
                for _ in 0..2 {
                    gathered.add(name.hash(), place, digest).unwrap();
                }
            }
        }
        assert_eq!(gathered.base_constant_count(), image.base_constant_count());
        assert_eq!(gathered.base_aux_blobs().1, image.base_aux_blobs().1);
        assert_eq!(gathered.base_lookup_slot(&n("Nobody")).unwrap(), None);
        assert_eq!(gathered.base_get_constant(&n("Nobody")).unwrap(), None);
        assert!(!gathered.base_contains_constant(&n("Nobody")).unwrap());
        assert!(gathered.base_slot_name(total as u32).is_err());
        for slot in 0..gathered.base_constant_count() as u32 {
            let name = gathered.base_slot_name(slot).unwrap();
            assert_eq!(gathered.base_lookup_slot(&name).unwrap(), Some(slot));
            assert!(gathered.base_contains_constant(&name).unwrap());
            let other = image.base_lookup_slot(&name).unwrap().unwrap();
            let constant = image.base_decode_slot(other).unwrap();
            assert!(gathered.base_decode_slot(slot).unwrap() == constant);
            assert!(gathered.base_get_constant(&name).unwrap() == Some(constant));
            assert_eq!(gathered.base_slot_has_name(slot, &name), Some(true));
            assert_eq!(gathered.base_slot_has_name(slot, &n("Nobody")), Some(false));
            let of = |layer: &dyn EnvBaseLayer, slot| {
                let mut left = [100, 100];
                let head = layer.base_slot_instance_type_head(slot, &mut left[0]);
                let arity = layer.base_slot_class_forall_sort_arity(slot, &mut left[1]);
                format!(
                    "{:?}",
                    (
                        layer.base_slot_kind_tag(slot),
                        layer.base_slot_leaf_str(slot),
                        layer.base_slot_numeric_suffix(slot),
                        layer.base_decode_statement(slot),
                        layer.base_slot_is_valid_class(slot),
                        layer.base_slot_is_safe_abbrev_defn(slot),
                        layer.base_slot_is_non_mutual_defn(slot),
                        (head, arity, left),
                    )
                )
            };
            assert_eq!(of(&gathered, slot), of(&image, other));
        }
        for (prefix, limit) in [("", 1000), ("", 3), ("A", 1000), ("Eq.", 1), ("Z", 9)] {
            assert_eq!(
                gathered.base_prefix_search(prefix, limit).unwrap(),
                image.base_prefix_search(prefix, limit).unwrap()
            );
        }
    });
}

/// Names that macros made are found in several bundles as in one image, at the same cost.
#[test]
fn hygienic_names_are_found_and_charged_as_in_one_image() {
    let numbered = |stem: &str, numbers: &[u64]| {
        numbers
            .iter()
            .fold(n(stem), |name, number| Name::num(name, *number))
    };
    let names = [
        numbered("a._hyg", &[1, 2]),
        numbered("b", &[3]),
        n("c._hyg"),
        n("d"),
        numbered("e._hyg", &[4, 5, 6]),
    ];
    let constants: Vec<_> = (names.iter())
        .map(|name| {
            ConstantInfo::Axiom(fln_env::constants::AxiomVal {
                base: ConstantVal {
                    name: name.clone(),
                    level_params: Vec::new(),
                    type_: fln_core::expr::Expr::sort(fln_core::level::Level::zero()),
                },
                is_unsafe: false,
            })
        })
        .collect();
    let directory = fln_core::scratch::ScratchRoot::suite("gathered").unwrap();
    let image = |file: &str, constants: &[ConstantInfo]| -> Arc<dyn EnvBaseLayer> {
        let seal = BaseImageSeal {
            authority_digest: [1; 32],
            inputs_digest: [2; 32],
            logical_root: [3; 32],
        };
        let aux = BaseImageAuxBlobs {
            grammar_bytes: &[],
            discr_tree_bytes: &[],
        };
        let bytes = build_base_image_bytes(constants, seal, aux, BaseImageBuildOptions::default());
        write_base_image_atomic(&directory.join(file), &bytes.unwrap().0).unwrap();
        Arc::new(MappedBaseImage::open(&directory.join(file), None).unwrap())
    };
    let whole = image("whole", &constants);
    let layers = vec![
        image("some", &constants[..2]),
        image("others", &constants[2..]),
    ];
    let mut gathered = Gathered::new(layers.clone(), names.len(), whole.base_seal());
    for (bundle, layer) in layers.iter().enumerate() {
        for slot in 0..layer.base_constant_count() as u32 {
            let hash = layer.base_slot_name(slot).unwrap().hash();
            let place = Place {
                bundle: bundle as u32,
                slot,
            };
            gathered.add(hash, place, Digest([0; 32])).unwrap();
        }
    }
    let of = |layer: &dyn EnvBaseLayer, work, components| {
        let scan = layer.base_scan_hygienic_names(work, components).unwrap();
        scan.map(|mut scan| {
            scan.hygienic_names.sort();
            (scan.suffix_work, scan.hygienic_names)
        })
    };
    // Five names and six numbers behind them.
    let (work, found) = of(&gathered, 11, 3).unwrap();
    assert_eq!((work, found.len()), (11, 3));
    assert_eq!(of(&*whole, 11, 3).unwrap(), (work, found));
    assert!(matches!(
        of(&gathered, 10, 3),
        Err(BaseHygienicScanError::WorkLimit)
    ));
    assert!(matches!(
        of(&*whole, 10, 3),
        Err(BaseHygienicScanError::WorkLimit)
    ));
    assert!(matches!(
        of(&gathered, 11, 2),
        Err(BaseHygienicScanError::DepthLimit)
    ));
    assert!(matches!(
        of(&*whole, 11, 2),
        Err(BaseHygienicScanError::DepthLimit)
    ));
}
