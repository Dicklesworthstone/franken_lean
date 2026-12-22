//! Installed commands must use the context receipt, not the full ambient engine.
#![forbid(unsafe_code)]
use super::*;

fn lake(project: &Project, targets: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_lake"))
        .arg("--dir")
        .arg(&project.0)
        .args(["--json", "build"])
        .args(targets)
        .env("LEAN_PATH", project.0.join("objects"))
        .env("FLN_IMPORT_REUSE_DIR", project.0.join(".records"))
        .output()
        .unwrap()
}

fn separate_sources(project: &Project) {
    project.write("Left.lean", "prelude\nimport A\ndef leftUse [d : Class] : Class := d\nnoncomputable def left : Family leftUse := valueA\n");
    project.write("Right.lean", "prelude\nimport B\ndef rightUse [d : Class] : Class := d\nnoncomputable def right : Family rightUse := valueB\n");
    project.write("Main.lean", "prelude\nimport Left\nimport Right\nnoncomputable def checkLeft : Family a := left\nnoncomputable def checkRight : Family b := right\n");
}

#[test]
fn installed_distinct_sibling_contexts_check_without_lending_names_or_instances() {
    let project = fixture();
    project.module(
        "A",
        &[axiom("onlyA", c("Class"))],
        &["Core"],
        vec![(INSTANCE, vec![instance("a", 1000)])],
    );
    separate_sources(&project);
    let report = project.success();
    assert!(report.contains("\"commands\":6"), "{report}");
    assert!(report.contains("\"files\":3"), "{report}");
    for source in [
        "prelude\nimport B\nnoncomputable def bad : Class := onlyA\n",
        "prelude\nimport Core\ndef use [d : Class] : Class := d\ndef bad : Class := use\n",
        "prelude\nimport B\ndef use [d : Class] : Class := d\nnoncomputable def bad : Family use := valueA\n",
    ] {
        project.write("Right.lean", source);
        let refused = project.run();
        assert!(!refused.status.success(), "{refused:?}");
        assert!(refused.stdout.is_empty());
    }
    separate_sources(&project);
    project.success();
}

#[test]
fn installed_source_and_artifact_journals_preserve_interleaved_import_order() {
    let project = fixture();
    project.write(
        "Local.lean",
        "prelude\nimport A\nnoncomputable instance localChoice : Class := a\n",
    );
    for (order, value) in [("Local\nimport B", "valueB"), ("B\nimport Local", "valueA")] {
        project.write("Main.lean", source(order, value));
        project.success();
        let wrong = if value == "valueA" {
            "valueB"
        } else {
            "valueA"
        };
        project.write("Main.lean", source(order, wrong));
        let refused = project.run();
        assert!(!refused.status.success(), "{refused:?}");
        assert!(refused.stdout.is_empty());
    }
}

#[test]
fn installed_lake_builds_distinct_contexts_reimports_and_preserves_prior_outputs_on_failure() {
    let project = compiled_fixture();
    project.module(
        "A",
        &[axiom("onlyA", c("Class"))],
        &["Core"],
        vec![(INSTANCE, vec![instance("a", 1000)])],
    );
    project.write("lakefile.toml", "name = \"contexts\"\n[[lean_lib]]\nname = \"Main\"\nroots = [\"Main\", \"Left\", \"Right\"]\n");
    separate_sources(&project);
    let report = success(lake(&project, &["+Main:olean"]));
    assert!(report.contains("\"modules_built\":3"), "{report}");
    let files: Vec<_> = ["Left", "Right", "Main"]
        .iter()
        .map(|name| project.0.join(format!(".lake/build/lib/lean/{name}.olean")))
        .collect();
    let prior: Vec<_> = files
        .iter()
        .map(|path| std::fs::read(path).unwrap())
        .collect();
    success(lake(
        &project,
        &["+Right:olean", "+Main:olean", "+Left:olean"],
    ));
    for (path, prior) in files.iter().zip(&prior) {
        assert_eq!(std::fs::read(path).unwrap(), *prior);
    }
    project.write("Consumer.lean", "prelude\nimport Main\nnoncomputable def useLeft : Family a := checkLeft\nnoncomputable def useRight : Family b := checkRight\n");
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["check-source", "--json"])
        .arg(project.0.join("Consumer.lean"))
        .env(
            "LEAN_PATH",
            std::env::join_paths([
                project.0.join(".lake/build/lib/lean"),
                project.0.join("objects"),
            ])
            .unwrap(),
        )
        .output()
        .unwrap();
    success(output);
    // This constant exists in the complete closure but is not imported by Right.
    project.write(
        "Right.lean",
        "prelude\nimport B\nnoncomputable def right : Class := onlyA\n",
    );
    let refused = lake(&project, &["+Main:olean"]);
    assert!(!refused.status.success(), "{refused:?}");
    assert!(refused.stdout.is_empty());
    for (path, prior) in files.iter().zip(&prior) {
        assert_eq!(std::fs::read(path).unwrap(), *prior);
    }
    assert!(
        !project
            .0
            .join(".lake/build/lib/lean/.fln-olean-build.lock")
            .exists()
    );
}

#[test]
fn installed_distinct_contexts_keep_shared_dependency_reuse_across_targets() {
    // A fresh project per target order: the subject is reuse within one invocation,
    // not the records an earlier invocation left (bead `franken_lean-z8j.1.1`).
    for targets in [
        ["+Main:olean", "+Second:olean"],
        ["+Second:olean", "+Main:olean"],
    ] {
        let project = compiled_fixture();
        separate_sources(&project);
        project.write("Second.lean", "prelude\nimport Left\nimport Right\nnoncomputable def secondLeft : Family a := left\nnoncomputable def secondRight : Family b := right\n");
        project.write("lakefile.toml", "name = \"contexts\"\n[[lean_lib]]\nname = \"Main\"\nroots = [\"Main\", \"Second\", \"Left\", \"Right\"]\n");
        let report = success(lake(&project, &targets));
        assert!(report.contains("\"modules_built\":4"), "{report}");
        assert!(report.contains("\"module_elaborations\":4"), "{report}");
        assert!(report.contains("\"module_checks_reused\":2"), "{report}");
        assert!(report.contains("\"modules_cached\":0"), "{report}");
    }
}
