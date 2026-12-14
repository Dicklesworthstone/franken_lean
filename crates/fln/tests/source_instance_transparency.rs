//! Instance selection unfolds what the pin's `instances` transparency unfolds
//! (bead `fln-gkhu`). The pin's `tryResolve` is one `isDefEq` at
//! `TransparencyMode.instances` (Lean/Meta/SynthInstance.lean), which unfolds
//! definitions whose reducibility status is `reducible` or
//! `instanceReducible` (`src/Lean/Meta/GetUnfoldableConst.lean`).
//! The status is decoded from the pin's `reducibilityCore` extension.
//!
//! A local `[OfNat α 1]` elaborates its `1` as `@OfNat.ofNat Nat 1 (instOfNatNat 1)`,
//! while the numeral's goal is `OfNat α 1` with a raw literal. Equating them needs
//! `instOfNatNat` unfolded, which is `instanceReducible`. Both a plain `def`
//! and an `[implicit_reducible]` one must stay folded in this explicit index.
//!
//! The pinned Reference gives each verdict below on the identical file, after
//! `prelude` and `import Init.Prelude`:
//!
//! ```text
//! ulimit -v 40000000
//! ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean file.lean
//! ```
//!
//! Typed SKIP without the pin; `FLN_REQUIRE_REFERENCE=1` makes absence fail.
#![forbid(unsafe_code)]

use fln::source_check::modules::imported::SourceOleanImportLimits;
use fln::{
    Budget, Engine, EngineAdmissionLimits, Environment, KVMap, Name, OleanCheckLimits,
    OleanDecodeLimits, OleanModuleInput, Outcome, SourceCheckLimits, olean_module_imports,
};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

const STACK: usize = 256 * 1024 * 1024;

/// The pin accepts each alone.
const ACCEPTED: &[&str] = &[
    "def z {α : Type} [OfNat α 1] : α := 1",
    "def z {α : Type} [OfNat α (OfNat.ofNat 1)] : α := 1",
    "@[instance_reducible] def myOne : Nat := 1\ndef z {α : Type} [OfNat α myOne] : α := 1",
];

/// Both fail with lean.synthInstanceFailed for OfNat α 1 at the pin.
const REFUSED: &[&str] = &[
    "def myOne : Nat := 1\ndef z {α : Type} [OfNat α myOne] : α := 1",
    "@[implicit_reducible] def myOne : Nat := 1\ndef z {α : Type} [OfNat α myOne] : α := 1",
];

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

/// `Init.Prelude` admitted through the council with its metadata activated, and
/// the number of reducibility statuses activated.
fn import_prelude(lib: &Path) -> (Engine, usize) {
    let name = Name::from_components(["Init", "Prelude"]);
    let base = lib.join("Init").join("Prelude").with_extension("olean");
    let read = |path: PathBuf| std::fs::read(&path).expect("pinned olean part");
    let [exported, server, private] = [
        read(base.clone()),
        read(base.with_extension("olean.server")),
        read(base.with_extension("olean.private")),
    ];
    let inputs = [OleanModuleInput {
        name: &name,
        artifact: &exported,
        server_artifact: Some(&server),
        private_artifact: Some(&private),
    }];
    let limits = SourceOleanImportLimits::new(OleanCheckLimits::new(
        256 * 1024 * 1024,
        Budget::for_stack_bytes(STACK),
    ));
    match Engine::from_environment(Environment::new()).import_olean_modules_for_source(
        &inputs,
        std::slice::from_ref(&name),
        &KVMap::new(),
        limits,
    ) {
        Ok(Outcome::Complete(imported)) => {
            let statuses = imported
                .modules
                .iter()
                .map(|module| module.reducibility)
                .sum();
            (imported.engine, statuses)
        }
        other => panic!("the pinned Prelude passes the council: {other:?}"),
    }
}

#[test]
fn instance_selection_respects_the_pinned_prelude_and_explicit_index_transparency() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent (set FLN_REQUIRE_REFERENCE=1 to fail)");
        return;
    };
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let (engine, statuses) = import_prelude(&lib);
            assert_eq!(
                statuses, 1133,
                "the Prelude's reducibilityCore entries are activated"
            );
            // Lean 4.36, reducibilityCoreExt.getModuleEntries for Init.Prelude.
            use fln_elab::reducibility::{Reducibility, known_status};
            assert_eq!(
                known_status(engine.environment(), &Name::from_components(["instOfNatNat"])),
                Ok(Some(Reducibility::InstanceReducible))
            );
            let limits =
                SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)));
            for source in ACCEPTED {
                let checked =
                    engine.check_source_files(&[source.as_bytes()], &KVMap::new(), limits);
                assert!(
                    matches!(checked, Ok(Outcome::Complete(_))),
                    "{source} must be admitted: {checked:?}"
                );
            }
            let before = engine.logical_root(&KVMap::new());
            for source in REFUSED {
                let refused = engine.check_source_files(&[source.as_bytes()], &KVMap::new(), limits);
                let Err(error) = refused else {
                    panic!("{source} must be refused");
                };
                assert!(
                    matches!(
                        &error,
                        fln::SourceCheckError::Command { command: 1, error, .. }
                            if matches!(error.as_ref(), fln::EngineExecutionError::Frontend(
                                fln::DefinitionFrontendError::Elaborate(
                                    fln_elab::NatDefinitionElabError::Inference(
                                        fln_elab::source::SourceInferenceError::InstanceSynthesisRequired(_)
                                    )
                                )
                            ))
                    ),
                    "{source} must fail in instance search: {error:?}"
                );
                assert_eq!(engine.logical_root(&KVMap::new()), before);
            }
        })
        .expect("spawn the checking thread")
        .join()
        .expect("the checking thread completes");
}

/// `module`'s pinned import closure, admitted through the council for source checking.
fn import_closure(lib: &Path, module: &str) -> Engine {
    let root = Name::from_components(module.split('.'));
    let mut pending = vec![root.clone()];
    let mut seen = BTreeSet::new();
    let mut names = Vec::new();
    let mut parts = Vec::new();
    while let Some(module) = pending.pop() {
        if !seen.insert(module.clone()) {
            continue;
        }
        let base = module
            .to_display_string()
            .split('.')
            .fold(lib.to_path_buf(), |path, part| path.join(part))
            .with_extension("olean");
        let exported = std::fs::read(&base).expect("pinned exported artifact");
        pending.extend(
            olean_module_imports(&exported, OleanDecodeLimits::new(exported.len()))
                .expect("pinned module imports"),
        );
        parts.push([
            exported,
            std::fs::read(base.with_extension("olean.server")).expect("pinned server artifact"),
            std::fs::read(base.with_extension("olean.private")).expect("pinned private artifact"),
        ]);
        names.push(module);
    }
    let inputs: Vec<_> = names
        .iter()
        .zip(&parts)
        .map(|(name, [exported, server, private])| OleanModuleInput {
            name,
            artifact: exported,
            server_artifact: Some(server),
            private_artifact: Some(private),
        })
        .collect();
    match Engine::from_environment(Environment::new()).import_olean_modules_for_source(
        &inputs,
        std::slice::from_ref(&root),
        &KVMap::new(),
        SourceOleanImportLimits::new(OleanCheckLimits::new(
            256 * 1024 * 1024,
            Budget::for_stack_bytes(STACK),
        )),
    ) {
        Ok(Outcome::Complete(imported)) => imported.engine,
        other => panic!("the pinned {module} closure passes the council: {other:?}"),
    }
}

/// The pin accepts this under `prelude` and `import Init.GetElem`. `rw` tries `as[i]` against
/// the rule's `(drop ?xs)[?i]` first. At `instances` transparency the shared head `getElem` has
/// its arguments compared before it unfolds, and that comparison gives up at the first argument
/// it cannot settle (`as =?= drop ?xs`), as the pin's `isDefEqArgs` does. Retrying it through
/// the worklist instead exhausted the 100,000-step unification limit here.
const SHARED_HEAD_GIVES_UP: &str = "axiom drop : Array α → Array α\n\
axiom bound {xs : Array α} {i : Nat} (h : i < (drop xs).size) : i < xs.size\n\
axiom getElemDrop {xs : Array α} {i : Nat} (h : i < (drop xs).size) : (drop xs)[i] = xs[i]'(bound h)\n\
theorem ex {as : Array α} (h : i < as.size) (hlt : i < (drop as).size) : as[i] = (drop as)[i] := by\n  \
rw [getElemDrop]";

#[test]
fn a_shared_head_argument_comparison_gives_up_at_its_first_unsettled_argument() {
    let Some(lib) = pinned_lib() else {
        eprintln!("SKIP: pinned Reference lib/lean absent (set FLN_REQUIRE_REFERENCE=1 to fail)");
        return;
    };
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let engine = import_closure(&lib, "Init.GetElem");
            let limits =
                SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(STACK)));
            let checked = engine.check_source_files(
                &[SHARED_HEAD_GIVES_UP.as_bytes()],
                &KVMap::new(),
                limits,
            );
            assert!(
                matches!(checked, Ok(Outcome::Complete(_))),
                "the pin's program must be admitted: {checked:?}"
            );
        })
        .expect("spawn the checking thread")
        .join()
        .expect("the checking thread completes");
}
