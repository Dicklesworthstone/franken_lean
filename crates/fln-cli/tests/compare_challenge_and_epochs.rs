//! Real-binary CLI integration tests for multi-epoch `--olean-epoch` verification
//! (`v4.32.0`, `v4.33.1`, `v4.34.0-rc2`, `v4.34.1`, `v4.35.0`, `v4.36.0`) and
//! `fln compare-challenge` (`comparator.json`-compatible dual-kernel statement,
//! transitive-definition anti-spoofing, and strict axiom closure verifier).

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use fln::{
    AxiomVal, BinderInfo, ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, Expr, Level,
    Name, OLEAN_ACCEPTED_VERSIONS, OLEAN_REGION_ALIGN, OleanModuleWriteInput, OleanWriteBudget,
    OleanWriteHeader, ReducibilityHints, TheoremVal, encode_olean_module,
};
use fln_olean::pin::RECOGNIZED_EPOCHS;
use fln_olean::region::ModuleImport;

static NEXT_SCRATCH: AtomicU64 = AtomicU64::new(0);

struct TempScratch {
    root: PathBuf,
}

impl TempScratch {
    fn new(tag: &str) -> Self {
        let seq = NEXT_SCRATCH.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "fln-cli-compare-challenge-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root).expect("create scratch dir");
        Self { root }
    }

    fn path(&self) -> &Path {
        &self.root
    }
}

impl Drop for TempScratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn name(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

fn encode_epoch_module(
    lean_version: &str,
    githash: &str,
    imports: &[Name],
    constants: &[ConstantInfo],
) -> Vec<u8> {
    let import_rows: Vec<ModuleImport> = imports
        .iter()
        .cloned()
        .map(|module| ModuleImport {
            module,
            import_all: false,
            is_exported: true,
            is_meta: false,
        })
        .collect();
    encode_olean_module(
        OleanModuleWriteInput {
            is_module: false,
            imports: &import_rows,
            constants,
            extra_const_names: &[],
        },
        OleanWriteHeader {
            version: OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version,
            githash,
            base_addr: (OLEAN_REGION_ALIGN as u64) * 2,
        },
        OleanWriteBudget::default(),
    )
    .expect("encode fixture .olean")
    .bytes
}

fn bv(idx: u32) -> Expr {
    Expr::bvar(idx).expect("bvar")
}

/// `∀ P : Prop, P → P`
fn prop_id_type() -> Expr {
    Expr::forall_e(
        name(&["P"]),
        Expr::sort(Level::zero()),
        Expr::forall_e(name(&["h"]), bv(0), bv(1), BinderInfo::Default),
        BinderInfo::Default,
    )
}

/// `fun (P : Prop) (h : P) => h`
fn prop_id_proof() -> Expr {
    Expr::lam(
        name(&["P"]),
        Expr::sort(Level::zero()),
        Expr::lam(name(&["h"]), bv(0), bv(0), BinderInfo::Default),
        BinderInfo::Default,
    )
}

/// `∀ P : Prop, ∀ Q : Prop, P → P`
fn prop_other_type() -> Expr {
    Expr::forall_e(
        name(&["P"]),
        Expr::sort(Level::zero()),
        Expr::forall_e(
            name(&["Q"]),
            Expr::sort(Level::zero()),
            Expr::forall_e(name(&["h"]), bv(1), bv(2), BinderInfo::Default),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    )
}

#[test]
fn multi_epoch_olean_flag_accepts_all_recognized_epochs_and_fails_closed_by_default() {
    let scratch = TempScratch::new("epochs");
    let thm_name = name(&["EpochMod", "keep"]);
    let thm = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: thm_name,
            level_params: Vec::new(),
            type_: prop_id_type(),
        },
        value: prop_id_proof(),
        all: Vec::new(),
    });

    for epoch in RECOGNIZED_EPOCHS {
        let dir = scratch.path().join(epoch.tag);
        fs::create_dir_all(&dir).expect("mkdir epoch dir");
        let bytes = encode_epoch_module(
            epoch.lean_version,
            epoch.githash,
            &[],
            std::slice::from_ref(&thm),
        );
        fs::write(dir.join("EpochMod.olean"), &bytes).expect("write EpochMod.olean");

        // Explicit --olean-epoch <tag> MUST succeed with K1 + independent checker!
        let ok = Command::new(env!("CARGO_BIN_EXE_fln"))
            .args([
                "check-module",
                "--json",
                "--olean-epoch",
                epoch.tag,
                "EpochMod",
            ])
            .arg(&dir)
            .output()
            .expect("run fln check-module");
        assert_eq!(ok.status.code(), Some(0), "epoch {}: {ok:?}", epoch.tag);
        let stdout = String::from_utf8(ok.stdout).expect("utf8");
        assert!(stdout.contains("\"authority\":true"), "{stdout}");

        // Non-default epochs MUST still fail closed when --olean-epoch is omitted!
        if epoch.tag != fln_olean::pin::PINNED_EPOCH.tag {
            let refused = Command::new(env!("CARGO_BIN_EXE_fln"))
                .args(["check-module", "--json", "EpochMod"])
                .arg(&dir)
                .output()
                .expect("run fln check-module default pin");
            assert_eq!(
                refused.status.code(),
                Some(1),
                "non-pinned epoch {} must fail closed by default: {refused:?}",
                epoch.tag
            );
        }
    }

    // Unrecognized epoch tag -> exit 2 (usage error).
    let bad = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-module", "--olean-epoch", "v4.99.0", "EpochMod"])
        .arg(scratch.path())
        .output()
        .expect("run fln check-module bad epoch");
    assert_eq!(bad.status.code(), Some(2), "{bad:?}");
}

#[test]
fn compare_challenge_verifies_valid_proof_and_kills_all_six_adversarial_mutants() {
    let scratch = TempScratch::new("mutants");
    let v435 = RECOGNIZED_EPOCHS
        .iter()
        .find(|e| e.tag == "v4.35.0")
        .expect("v4.35.0 epoch");

    // Base module declaring standard `propext` plus a `sorryAx` axiom (which
    // Challenge.lean uses for its sorry placeholder, while Solution MUST NOT!).
    let sorry_ax_name = name(&["sorryAx"]);
    let sorry_ax_type = Expr::forall_e(
        name(&["P"]),
        Expr::sort(Level::zero()),
        bv(0),
        BinderInfo::Default,
    );
    let propext_name = name(&["propext"]);
    let propext_type = prop_id_type();
    let custom_ax_name = name(&["CustomEvilAxiom"]);
    let reduce_bool_name = name(&["Lean", "ofReduceBool"]);

    let base_mod = encode_epoch_module(
        v435.lean_version,
        v435.githash,
        &[],
        &[
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: sorry_ax_name.clone(),
                    level_params: Vec::new(),
                    type_: sorry_ax_type.clone(),
                },
                is_unsafe: false,
            }),
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: propext_name.clone(),
                    level_params: Vec::new(),
                    type_: propext_type,
                },
                is_unsafe: false,
            }),
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: custom_ax_name.clone(),
                    level_params: Vec::new(),
                    type_: sorry_ax_type.clone(),
                },
                is_unsafe: false,
            }),
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: reduce_bool_name.clone(),
                    level_params: Vec::new(),
                    type_: sorry_ax_type,
                },
                is_unsafe: false,
            }),
        ],
    );

    let spec_def_name = name(&["TargetSpec"]);
    let target_thm_name = name(&["MainGoal"]);
    let target_type = Expr::const_(spec_def_name.clone(), Vec::new());

    // Challenge defines `def TargetSpec : Prop := ∀ P : Prop, P → P` and
    // `theorem MainGoal : TargetSpec := sorryAx TargetSpec`.
    let challenge_spec_def = ConstantInfo::Defn(DefinitionVal {
        base: ConstantVal {
            name: spec_def_name.clone(),
            level_params: Vec::new(),
            type_: Expr::sort(Level::zero()),
        },
        value: prop_id_type(),
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: vec![spec_def_name.clone()],
    });
    let challenge_thm = ConstantInfo::Thm(TheoremVal {
        base: ConstantVal {
            name: target_thm_name.clone(),
            level_params: Vec::new(),
            type_: target_type.clone(),
        },
        value: Expr::app(
            Expr::const_(sorry_ax_name.clone(), Vec::new()),
            target_type.clone(),
        ),
        all: Vec::new(),
    });
    let challenge_mod = encode_epoch_module(
        v435.lean_version,
        v435.githash,
        &[name(&["Base"])],
        &[challenge_spec_def.clone(), challenge_thm],
    );

    let write_case =
        |case_tag: &str, sol_consts: &[ConstantInfo], cfg_json: &str| -> (PathBuf, PathBuf) {
            let dir = scratch.path().join(case_tag);
            fs::create_dir_all(&dir).expect("mkdir case");
            fs::write(dir.join("Base.olean"), &base_mod).expect("write Base.olean");
            fs::write(dir.join("Challenge.olean"), &challenge_mod).expect("write Challenge.olean");
            let sol_bytes = encode_epoch_module(
                v435.lean_version,
                v435.githash,
                &[name(&["Base"])],
                sol_consts,
            );
            fs::write(dir.join("Solution.olean"), &sol_bytes).expect("write Solution.olean");
            let cfg = dir.join("comparator.json");
            fs::write(&cfg, cfg_json).expect("write comparator.json");
            (dir, cfg)
        };

    let standard_cfg = r#"{
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": ["MainGoal"],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
    }"#;

    // 0. Valid solution -> exit 0, verified, authority:true!
    let (valid_dir, valid_cfg) = write_case(
        "valid",
        &[
            challenge_spec_def.clone(),
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: target_thm_name.clone(),
                    level_params: Vec::new(),
                    type_: target_type.clone(),
                },
                value: prop_id_proof(),
                all: Vec::new(),
            }),
        ],
        standard_cfg,
    );
    let ok = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "compare-challenge",
            "--json",
            "--olean-epoch",
            "v4.35.0",
            "--config",
        ])
        .arg(&valid_cfg)
        .arg(&valid_dir)
        .output()
        .expect("run valid compare-challenge");
    assert_eq!(ok.status.code(), Some(0), "{ok:?}");
    let ok_stdout = String::from_utf8(ok.stdout).expect("utf8");
    assert!(
        ok_stdout.contains("\"outcome\":\"verified\""),
        "{ok_stdout}"
    );
    assert!(ok_stdout.contains("\"authority\":true"), "{ok_stdout}");
    assert!(
        ok_stdout.contains("\"oleanEpoch\":\"v4.35.0\""),
        "{ok_stdout}"
    );
    assert!(
        ok_stdout.contains("\"forbiddenAxiomsFound\":[]"),
        "{ok_stdout}"
    );

    // Mutant 1: Statement spoofing (different theorem type).
    let (m1_dir, m1_cfg) = write_case(
        "mutant1-stmt",
        &[
            challenge_spec_def.clone(),
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: target_thm_name.clone(),
                    level_params: Vec::new(),
                    type_: prop_other_type(),
                },
                value: Expr::lam(
                    name(&["P"]),
                    Expr::sort(Level::zero()),
                    Expr::lam(
                        name(&["Q"]),
                        Expr::sort(Level::zero()),
                        Expr::lam(name(&["h"]), bv(1), bv(0), BinderInfo::Default),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
                all: Vec::new(),
            }),
        ],
        standard_cfg,
    );
    let m1 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "compare-challenge",
            "--json",
            "--olean-epoch",
            "v4.35.0",
            "--config",
        ])
        .arg(&m1_cfg)
        .arg(&m1_dir)
        .output()
        .expect("run mutant 1");
    assert_eq!(m1.status.code(), Some(1), "{m1:?}");
    assert!(
        String::from_utf8_lossy(&m1.stdout).contains("statement-mismatch"),
        "{m1:?}"
    );

    // Mutant 2: Axiom masquerading as target Theorem.
    let (m2_dir, m2_cfg) = write_case(
        "mutant2-axiom-as-thm",
        &[
            challenge_spec_def.clone(),
            ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: target_thm_name.clone(),
                    level_params: Vec::new(),
                    type_: target_type.clone(),
                },
                is_unsafe: false,
            }),
        ],
        standard_cfg,
    );
    let m2 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "compare-challenge",
            "--json",
            "--olean-epoch",
            "v4.35.0",
            "--config",
        ])
        .arg(&m2_cfg)
        .arg(&m2_dir)
        .output()
        .expect("run mutant 2");
    assert_eq!(m2.status.code(), Some(1), "{m2:?}");
    assert!(
        String::from_utf8_lossy(&m2.stdout).contains("statement-mismatch"),
        "{m2:?}"
    );

    // Mutant 3: sorryAx smuggled inside solution proof.
    let (m3_dir, m3_cfg) = write_case(
        "mutant3-sorry",
        &[
            challenge_spec_def.clone(),
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: target_thm_name.clone(),
                    level_params: Vec::new(),
                    type_: target_type.clone(),
                },
                value: Expr::app(Expr::const_(sorry_ax_name, Vec::new()), target_type.clone()),
                all: Vec::new(),
            }),
        ],
        standard_cfg,
    );
    let m3 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "compare-challenge",
            "--json",
            "--olean-epoch",
            "v4.35.0",
            "--config",
        ])
        .arg(&m3_cfg)
        .arg(&m3_dir)
        .output()
        .expect("run mutant 3");
    assert_eq!(m3.status.code(), Some(1), "{m3:?}");
    assert!(
        String::from_utf8_lossy(&m3.stdout).contains("forbidden-axiom"),
        "{m3:?}"
    );

    // Mutant 4: Lean.ofReduceBool smuggled even if listed in comparator.json!
    let evil_cfg = r#"{
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": ["MainGoal"],
        "permitted_axioms": ["propext", "Lean.ofReduceBool"]
    }"#;
    let (m4_dir, m4_cfg) = write_case(
        "mutant4-reducebool",
        &[
            challenge_spec_def.clone(),
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: target_thm_name.clone(),
                    level_params: Vec::new(),
                    type_: target_type.clone(),
                },
                value: Expr::app(
                    Expr::const_(reduce_bool_name, Vec::new()),
                    target_type.clone(),
                ),
                all: Vec::new(),
            }),
        ],
        evil_cfg,
    );
    let m4 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "compare-challenge",
            "--json",
            "--olean-epoch",
            "v4.35.0",
            "--config",
        ])
        .arg(&m4_cfg)
        .arg(&m4_dir)
        .output()
        .expect("run mutant 4");
    assert_eq!(m4.status.code(), Some(1), "{m4:?}");
    assert!(
        String::from_utf8_lossy(&m4.stdout).contains("unconditionally forbidden"),
        "{m4:?}"
    );

    // Mutant 5: Definition spoofing (TargetSpec redefined to a trivially different Prop
    // so theorem type `TargetSpec` looks textually identical while meaning changed!).
    let spoofed_spec_def = ConstantInfo::Defn(DefinitionVal {
        base: ConstantVal {
            name: spec_def_name,
            level_params: Vec::new(),
            type_: Expr::sort(Level::zero()),
        },
        value: prop_other_type(),
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
        all: vec![name(&["TargetSpec"])],
    });
    let (m5_dir, m5_cfg) = write_case(
        "mutant5-def-spoof",
        &[
            spoofed_spec_def,
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: target_thm_name.clone(),
                    level_params: Vec::new(),
                    type_: target_type.clone(),
                },
                value: Expr::lam(
                    name(&["P"]),
                    Expr::sort(Level::zero()),
                    Expr::lam(
                        name(&["Q"]),
                        Expr::sort(Level::zero()),
                        Expr::lam(name(&["h"]), bv(1), bv(0), BinderInfo::Default),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
                all: Vec::new(),
            }),
        ],
        standard_cfg,
    );
    let m5 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "compare-challenge",
            "--json",
            "--olean-epoch",
            "v4.35.0",
            "--config",
        ])
        .arg(&m5_cfg)
        .arg(&m5_dir)
        .output()
        .expect("run mutant 5");
    assert_eq!(m5.status.code(), Some(1), "{m5:?}");
    assert!(
        String::from_utf8_lossy(&m5.stdout).contains("definition-mismatch"),
        "{m5:?}"
    );

    // Mutant 6: Custom disallowed axiom reachable from solution proof.
    let (m6_dir, m6_cfg) = write_case(
        "mutant6-custom-axiom",
        &[
            challenge_spec_def.clone(),
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: target_thm_name.clone(),
                    level_params: Vec::new(),
                    type_: target_type.clone(),
                },
                value: Expr::app(
                    Expr::const_(custom_ax_name, Vec::new()),
                    target_type.clone(),
                ),
                all: Vec::new(),
            }),
        ],
        standard_cfg,
    );
    let m6 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "compare-challenge",
            "--json",
            "--olean-epoch",
            "v4.35.0",
            "--config",
        ])
        .arg(&m6_cfg)
        .arg(&m6_dir)
        .output()
        .expect("run mutant 6");
    assert_eq!(m6.status.code(), Some(1), "{m6:?}");
    assert!(
        String::from_utf8_lossy(&m6.stdout).contains("CustomEvilAxiom"),
        "{m6:?}"
    );

    // Mutant 7: Solution defines an extra theorem `ExtraUnchallengedGoal` in a
    // solution-only module, while `Challenge` does NOT declare it; requesting
    // it in `theorem_names` must NOT silently match `sol_env`.
    let extra_thm_name = name(&["ExtraUnchallengedGoal"]);
    let m7_cfg_json = r#"{
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": ["MainGoal", "ExtraUnchallengedGoal"],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
    }"#;
    let (m7_dir, m7_cfg) = write_case(
        "mutant7-unchallenged-solution-only-theorem",
        &[
            challenge_spec_def,
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: target_thm_name,
                    level_params: Vec::new(),
                    type_: target_type.clone(),
                },
                value: prop_id_proof(),
                all: Vec::new(),
            }),
            ConstantInfo::Thm(TheoremVal {
                base: ConstantVal {
                    name: extra_thm_name,
                    level_params: Vec::new(),
                    type_: target_type,
                },
                value: prop_id_proof(),
                all: Vec::new(),
            }),
        ],
        m7_cfg_json,
    );
    let m7 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "compare-challenge",
            "--json",
            "--olean-epoch",
            "v4.35.0",
            "--config",
        ])
        .arg(&m7_cfg)
        .arg(&m7_dir)
        .output()
        .expect("run mutant 7");
    assert_eq!(m7.status.code(), Some(1), "{m7:?}");
    assert!(
        String::from_utf8_lossy(&m7.stdout).contains("challenge closure does not declare"),
        "{m7:?}"
    );

    // Mutant 8: Standalone mode with a missing `--definition` must report exit 1
    // (`definition-mismatch`), never exit 4 (`internal-fault`).
    let m8 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "compare-challenge",
            "--json",
            "--olean-epoch",
            "v4.35.0",
            "--solution-module",
            "Solution",
            "--definition",
            "DoesNotExistDef",
        ])
        .arg(&valid_dir)
        .output()
        .expect("run mutant 8");
    assert_eq!(m8.status.code(), Some(1), "{m8:?}");
    let m8_out = String::from_utf8_lossy(&m8.stdout);
    assert!(
        m8_out.contains("\"class\":\"definition-mismatch\""),
        "{m8_out}"
    );

    // A theorem is not a definition: --definition must never silently verify
    // a checked theorem simply because the requested name exists.
    let wrong_kind = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "compare-challenge",
            "--json",
            "--olean-epoch",
            "v4.35.0",
            "--solution-module",
            "Solution",
            "--definition",
            "MainGoal",
        ])
        .arg(&valid_dir)
        .output()
        .expect("run mismatched definition kind");
    assert_eq!(wrong_kind.status.code(), Some(1), "{wrong_kind:?}");
    let wrong_kind_out = String::from_utf8_lossy(&wrong_kind.stdout);
    assert!(
        wrong_kind_out.contains("definition-mismatch"),
        "{wrong_kind_out}"
    );
    assert!(
        wrong_kind_out.contains("is not a definition"),
        "{wrong_kind_out}"
    );

    // Mutant 9: Empty dot-separated component in `--theorem` must be rejected as usage error (exit 2).
    let m9 = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "compare-challenge",
            "--json",
            "--solution-module",
            "Solution",
            "--theorem",
            "Foo..Bar",
        ])
        .arg(&valid_dir)
        .output()
        .expect("run mutant 9");
    assert_eq!(m9.status.code(), Some(2), "{m9:?}");
    assert!(
        String::from_utf8_lossy(&m9.stdout).contains("empty dot-separated component"),
        "{m9:?}"
    );
}

#[test]
fn compare_challenge_rejects_axiom_masquerading_as_challenge_theorem() {
    let scratch = TempScratch::new("challenge-axiom");
    let epoch = RECOGNIZED_EPOCHS
        .iter()
        .find(|e| e.tag == "v4.35.0")
        .unwrap();
    let target = name(&["MainGoal"]);
    let ty = prop_id_type();
    let challenge = encode_epoch_module(
        epoch.lean_version,
        epoch.githash,
        &[],
        &[ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: target.clone(),
                level_params: Vec::new(),
                type_: ty.clone(),
            },
            is_unsafe: false,
        })],
    );
    let solution = encode_epoch_module(
        epoch.lean_version,
        epoch.githash,
        &[],
        &[ConstantInfo::Thm(TheoremVal {
            base: ConstantVal {
                name: target,
                level_params: Vec::new(),
                type_: ty,
            },
            value: prop_id_proof(),
            all: Vec::new(),
        })],
    );
    fs::write(scratch.path().join("Challenge.olean"), challenge).unwrap();
    fs::write(scratch.path().join("Solution.olean"), solution).unwrap();
    let config = scratch.path().join("comparator.json");
    fs::write(
        &config,
        r#"{
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": ["MainGoal"],
        "permitted_axioms": []
    }"#,
    )
    .unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args([
            "compare-challenge",
            "--json",
            "--olean-epoch",
            "v4.35.0",
            "--config",
        ])
        .arg(&config)
        .arg(scratch.path())
        .output()
        .expect("compare challenge axiom");
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("\"class\":\"statement-mismatch\""),
        "{stdout}"
    );
    assert!(stdout.contains("not a Theorem"), "{stdout}");
}
