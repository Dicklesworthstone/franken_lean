//! Installed source doors preserve private implementations and exposed module APIs.
#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static NEXT: AtomicUsize = AtomicUsize::new(0);
struct Project(PathBuf);
impl Project {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "fln-module-visibility-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        std::fs::create_dir(&path).unwrap();
        let project = Self(path);
        project.write("Markers.lean", MARKERS);
        project
    }
    fn write(&self, path: &str, source: &str) {
        std::fs::write(self.0.join(path), source).unwrap();
    }
    fn fln(&self, command: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_fln"))
            .args([command, "--json", "Main.lean"])
            .current_dir(&self.0)
            .env("LEAN_PATH", &self.0)
            .output()
            .unwrap()
    }
    fn complete(&self, command: &str) -> String {
        let output = self.fln(command);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stderr.is_empty());
        let result = String::from_utf8(output.stdout).unwrap();
        assert!(result.contains("\"outcome\":\"complete\""), "{result}");
        result
    }
    fn refused(&self, command: &str) -> String {
        let output = self.fln(command);
        assert!(!output.status.success());
        assert!(
            output.stdout.is_empty(),
            "failed module exposed partial output"
        );
        String::from_utf8(output.stderr).unwrap()
    }
    fn lean(&self) -> Output {
        Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg("Main.lean")
            .current_dir(&self.0)
            .env("LEAN_PATH", &self.0)
            .output()
            .unwrap()
    }
    fn lean_complete(&self) -> String {
        let output = self.lean();
        assert!(
            output.status.success(),
            "stdout={}\nstderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stderr.is_empty());
        String::from_utf8(output.stdout).unwrap()
    }
}
impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The pin compiles every definition, and a type-dependent signature names these markers. A
/// `prelude` world has none until a module declares them publicly.
const MARKERS: &str = "module\nprelude\npublic unsafe axiom lcErased : Type\npublic unsafe axiom lcAny : Type\npublic unsafe axiom lcVoid : Type";
const ID: &str = "def identity.{u} {A : Sort u} (x : A) : A := x";
const PRIVATE_ID: &str = "module\nprelude\nimport Markers\ndef identity.{u} {A : Sort u} (x : A) : A := x\ndef again.{u} {A : Sort u} (x : A) : A := identity x";

/// A dependency of a `module` file must be one too, and must export its declarations.
const EXPOSED: &str = "module\nprelude\nimport Markers\n@[expose] public ";

#[test]
fn installed_check_run_and_lean_accept_private_module_commands() {
    let p = Project::new();
    p.write("Main.lean", PRIVATE_ID);
    p.complete("check-source");
    p.complete("run");
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg("Main.lean")
        .current_dir(&p.0)
        .env("LEAN_PATH", &p.0)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
    p.write("Main.lean", &format!("{PRIVATE_ID}\n#check identity"));
    assert!(p.complete("run").contains("\"checks\":1"));
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg("Main.lean")
        .current_dir(&p.0)
        .env("LEAN_PATH", &p.0)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"identity.{u} {A : Sort u} (x : A) : A\n");
    assert!(output.stderr.is_empty());
    // A module-system prelude receives no synthetic Nat declarations.
    p.write("Main.lean", "module\nprelude\ndef seedLeak : Nat := 0");
    p.refused("check-source");
    p.refused("run");
    p.write("Main.lean", PRIVATE_ID);
    p.complete("check-source");
}

#[test]
fn installed_imports_keep_private_siblings_and_transitive_imports_hidden() {
    let p = Project::new();
    p.write("A.lean", PRIVATE_ID);
    p.write("B.lean", PRIVATE_ID);
    p.write("Main.lean", "prelude\nimport A\nimport B");
    assert!(p.complete("check-source").contains("\"files\":4"));
    p.complete("run");
    p.write(
        "Main.lean",
        "prelude\nimport A\nimport Markers\ndef stolen.{u} {A : Sort u} (x : A) : A := identity x",
    );
    p.refused("check-source");
    p.refused("run");
    p.write(
        "A.lean",
        &format!("module\nprelude\nimport Markers\n@[expose] public {ID}"),
    );
    p.write(
        "B.lean",
        "module\nprelude\nimport Markers\nimport A\ndef localUse.{u} {A : Sort u} (x : A) : A := identity x",
    );
    p.write(
        "Main.lean",
        "module\nprelude\nimport Markers\npublic import B\npublic def use.{u} {A : Sort u} (x : A) : A := identity x",
    );
    p.refused("check-source");
    p.refused("run");
    p.write(
        "Main.lean",
        "module\nprelude\nimport Markers\npublic import B\npublic import A\npublic def use.{u} {A : Sort u} (x : A) : A := identity x",
    );
    p.complete("check-source");
    p.complete("run");
}

#[test]
fn installed_module_uses_actual_init_and_prelude_suppresses_it() {
    let p = Project::new();
    p.write("Init.lean", &format!("{EXPOSED}{ID}"));
    p.write(
        "Main.lean",
        "module\ndef use.{u} {A : Sort u} (x : A) : A := identity x",
    );
    // `Markers`, `Init` and `Main`.
    assert!(p.complete("check-source").contains("\"files\":3"));
    p.complete("run");
    p.write(
        "Main.lean",
        "module\nprelude\ndef use.{u} {A : Sort u} (x : A) : A := identity x",
    );
    p.refused("check-source");
    p.refused("run");
}

#[test]
fn installed_public_imports_reexport_the_selected_api_without_private_names() {
    let p = Project::new();
    p.write("Api.lean", &format!("{EXPOSED}{ID}"));
    p.write(
        "Secret.lean",
        &format!("{EXPOSED}def hidden.{{u}} {{A : Sort u}} (x : A) : A := x"),
    );
    p.write(
        "Wrapper.lean",
        "module\nprelude\nimport Markers\nimport Secret\npublic import Api\ndef localUse.{u} {A : Sort u} (x : A) : A := hidden (identity x)",
    );
    p.write("Facade.lean", "module\nprelude\npublic import Wrapper");
    p.write(
        "Main.lean",
        "module\nprelude\nimport Markers\npublic import Facade\npublic def use.{u} {A : Sort u} (x : A) : A := identity x",
    );
    assert!(p.complete("check-source").contains("\"files\":6"));
    p.complete("run");
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg("Main.lean")
        .current_dir(&p.0)
        .env("LEAN_PATH", &p.0)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
    for declaration in ["hidden", "localUse"] {
        p.write(
            "Main.lean",
            &format!("module\nprelude\nimport Markers\npublic import Facade\npublic def stolen.{{u}} {{A : Sort u}} (x : A) : A := {declaration} x"),
        );
        p.refused("check-source");
        p.refused("run");
    }
}

#[test]
fn installed_public_data_and_exposed_definitions_preserve_reduction_and_section_defaults() {
    let p = Project::new();
    p.write(
        "Api.lean",
        "module\nprelude\nnamespace API\n@[expose] public section Exported\ninductive Token where\n | left\n | right\nstructure Box where\n value : Token\nprivate def hidden (x : Token) : Token := x\ndef boxed : Box := { value := Token.left }\ndef unwrap (b : Box) : Token := b.value\ndef flip (x : Token) : Token := match x with\n | Token.left => Token.right\n | Token.right => Token.left\nend Exported\ndef after (x : Token) : Token := x\nend API",
    );
    // These dependent signatures require the imported exposed bodies,
    // constructors, recursor, and record projection to reduce correctly.
    let consumer = "prelude\nimport Api\ndef verifies (P : API.Token -> Prop) (h : P API.Token.left) : P (API.unwrap API.boxed) := h\ndef checksMatch (P : API.Token -> Prop) (h : P API.Token.left) : P (API.flip (API.Box.mk API.Token.right).value) := h";
    p.write("Main.lean", consumer);
    assert!(p.complete("check-source").contains("\"files\":2"));
    p.complete("run");
    assert!(p.lean_complete().is_empty());
    p.write("Main.lean", &format!("{consumer}\n#check API.unwrap"));
    assert!(p.complete("run").contains("\"checks\":1"));
    let displayed = p.lean_complete();
    assert!(displayed.contains("API.unwrap"), "{displayed}");
    assert!(displayed.contains("API.Box"), "{displayed}");
    assert!(displayed.contains("API.Token"), "{displayed}");
    assert!(!displayed.contains("_private"), "{displayed}");
    for hidden in ["hidden", "after"] {
        p.write(
            "Main.lean",
            &format!("{consumer}\ndef stolen (x : API.Token) : API.Token := API.{hidden} x"),
        );
        p.refused("check-source");
        p.refused("run");
        assert!(!p.lean().status.success());
    }
}

#[test]
fn installed_public_signatures_and_exposed_bodies_cannot_use_private_dependencies() {
    let p = Project::new();
    p.write("Main.lean", "prelude\nimport Api");
    p.write("Secret.lean", &format!("{EXPOSED}{ID}"));
    for invalid in [
        "module\nprelude\ninductive Secret where | mk\n@[expose] public def reveal (x : Secret) : Secret := x",
        "module\nprelude\nimport Markers\ndef hidden.{u} {A : Sort u} (x : A) : A := x\n@[expose] public def reveal.{u} {A : Sort u} (x : A) : A := hidden x",
        "module\nprelude\nimport Markers\nimport Secret\n@[expose] public def reveal.{u} {A : Sort u} (x : A) : A := identity x",
        "module\nprelude\nimport Markers\n@[expose] public def wrong (A B : Type) (x : A) : B := x",
    ] {
        p.write("Api.lean", invalid);
        p.refused("check-source");
        p.refused("run");
        let refused = p.lean();
        assert!(!refused.status.success(), "{invalid}");
    }
    // The same private implementation is still available to private commands.
    p.write(
        "Api.lean",
        "module\nprelude\nimport Markers\nimport Secret\nprivate def localUse.{u} {A : Sort u} (x : A) : A := identity x\n@[expose] public def reveal.{u} {A : Sort u} (x : A) : A := x",
    );
    p.write(
        "Main.lean",
        "prelude\nimport Api\ndef use.{u} {A : Sort u} (x : A) : A := reveal x",
    );
    p.complete("check-source");
    p.complete("run");
    assert!(p.lean_complete().is_empty());
}

#[test]
fn installed_public_deriving_exports_the_checked_dictionary_and_its_helper() {
    let p = Project::new();
    p.write(
        "Core.lean",
        "module\nprelude\nimport Markers\npublic section\nuniverse u\nclass Inhabited (A : Sort u) where\n default : A",
    );
    p.write(
        "Api.lean",
        "module\nprelude\npublic import Core\npublic inductive Token where\n | left\n | right\n deriving Inhabited",
    );
    p.write(
        "Main.lean",
        "prelude\nimport Api\ndef chosen : Token := Inhabited.default\ntheorem verifies (P : Token -> Prop) (h : P Token.left) : P chosen := h",
    );
    p.complete("check-source");
    p.complete("run");
    assert!(p.lean_complete().is_empty());
}

const SCOPED_BASE: &str = "module\nprelude\nimport Markers\n@[expose] public section\ninductive Token where\n | first\n | second\n | third\nclass Pick where\n value : Token\ndef pickInstance [i : Pick] : Pick := i\ninstance fallback : Pick := Pick.mk Token.first\nnamespace Chosen\ndef dictionary : Pick := Pick.mk Token.second\nattribute [scoped instance] dictionary\nnamespace Nested\ndef dictionary : Pick := Pick.mk Token.third\nattribute [scoped instance] dictionary\nend Chosen.Nested";
const SCOPED_HIDDEN: &str = "module\nprelude\nimport Markers\npublic import Base\n@[expose] public section\nclass Hidden where\n value : Token\ninstance hidden : Hidden := Hidden.mk Token.third\ninstance hiddenPick : Pick := Pick.mk Token.third";

#[test]
fn installed_module_scopes_keep_separate_instance_journals_and_restore_dotted_frames() {
    let p = Project::new();
    p.write("Base.lean", SCOPED_BASE);
    p.write("Hidden.lean", SCOPED_HIDDEN);
    p.write(
        "Library.lean",
        "module\nprelude\nimport Markers\npublic import Base\nimport Hidden\nnamespace Chosen.Nested\n@[expose] public def nested : Pick := pickInstance\nprivate def localNested : Pick := pickInstance\nprivate def checkNested (P : Token -> Prop) (h : P Token.third) : P localNested.value := h\nend Nested\n@[expose] public def parent : Pick := pickInstance\nprivate def localParent : Pick := pickInstance\nprivate def checkParent (P : Token -> Prop) (h : P Token.second) : P localParent.value := h\nend Chosen\n@[expose] public def outside : Pick := pickInstance\nprivate def localOutside : Pick := pickInstance\nprivate def checkOutside (P : Token -> Prop) (h : P Token.third) : P localOutside.value := h\nopen scoped Chosen in @[expose] public def temporary : Pick := pickInstance\n@[expose] public def afterTemporary : Pick := pickInstance\n@[expose] public section\nopen Chosen in def publicTemporary : Pick := pickInstance\nprivate def stillPrivate : Pick := pickInstance\nprivate def checkStillPrivate (P : Token -> Prop) (h : P Token.third) : P stillPrivate.value := h\nend",
    );
    p.write(
        "Main.lean",
        "prelude\nimport Library\ndef checkNested (P : Token -> Prop) (h : P Token.third) : P Chosen.Nested.nested.value := h\ndef checkParent (P : Token -> Prop) (h : P Token.second) : P Chosen.parent.value := h\ndef checkOutside (P : Token -> Prop) (h : P Token.first) : P outside.value := h\ndef checkTemporary (P : Token -> Prop) (h : P Token.second) : P temporary.value := h\ndef checkAfterTemporary (P : Token -> Prop) (h : P Token.first) : P afterTemporary.value := h\ndef checkPublicTemporary (P : Token -> Prop) (h : P Token.second) : P publicTemporary.value := h",
    );
    p.complete("check-source");
    p.complete("run");
    assert!(p.lean_complete().is_empty());
}

#[test]
fn installed_public_scoped_instances_keep_activation_before_later_global_registrations() {
    let p = Project::new();
    p.write("Base.lean", SCOPED_BASE);
    p.write("Hidden.lean", SCOPED_HIDDEN);
    p.write(
        "Library.lean",
        "module\nprelude\nimport Markers\npublic import Base\nimport Hidden\nsection\nopen scoped Chosen\n@[expose] public def before : Pick := pickInstance\nprivate def privateLater : Pick := Pick.mk Token.third\nattribute [instance] privateLater\n@[expose] public def afterPrivate : Pick := pickInstance\nprivate def selectedPrivate : Pick := pickInstance\nprivate def checkPrivate (P : Token -> Prop) (h : P Token.third) : P selectedPrivate.value := h\n@[expose] public section\ndef publicLater : Pick := Pick.mk Token.first\nattribute [instance] publicLater\ndef afterGlobal : Pick := pickInstance\nprivate def privateAfterGlobal : Pick := pickInstance\nprivate def checkPrivateAfter (P : Token -> Prop) (h : P Token.first) : P privateAfterGlobal.value := h\nend\nend\nopen scoped Chosen in @[expose] public def reopened : Pick := pickInstance\n@[expose] public def afterReopened : Pick := pickInstance\nnamespace Fresh\n@[expose] public section\ndef newDictionary : Pick := Pick.mk Token.second\nattribute [scoped instance] newDictionary\ndef afterRegistration : Pick := pickInstance\nprivate def localChoice : Pick := pickInstance\nprivate def checkLocal (P : Token -> Prop) (h : P Token.second) : P localChoice.value := h\nend\nend Fresh",
    );
    p.write(
        "Main.lean",
        "prelude\nimport Library\ndef checkBefore (P : Token -> Prop) (h : P Token.second) : P before.value := h\ndef checkAfterPrivate (P : Token -> Prop) (h : P Token.second) : P afterPrivate.value := h\ndef checkGlobal (P : Token -> Prop) (h : P Token.first) : P afterGlobal.value := h\ndef checkReopened (P : Token -> Prop) (h : P Token.second) : P reopened.value := h\ndef checkAfterReopened (P : Token -> Prop) (h : P Token.first) : P afterReopened.value := h\ndef checkFresh (P : Token -> Prop) (h : P Token.second) : P Fresh.afterRegistration.value := h",
    );
    p.complete("check-source");
    p.complete("run");
    assert!(p.lean_complete().is_empty());
}

#[test]
fn meta_imports_resolve_missing_modules_and_expose_is_no_modifier() {
    let p = Project::new();
    for clause in [
        "meta import Missing",
        "public meta import Missing",
        "meta import all Missing",
    ] {
        p.write(
            "Main.lean",
            &format!("\u{feff}module\r\nprelude\r\n{clause}"),
        );
        for command in ["check-source", "run"] {
            let error = p.refused(command);
            assert!(error.contains("Missing"), "{error}");
            assert!(!error.contains("not implemented"), "{error}");
        }
    }
    p.write("Main.lean", "module\nprelude\nimport all Missing");
    for command in ["check-source", "run"] {
        let error = p.refused(command);
        assert!(error.contains("Missing"), "{error}");
        assert!(
            !error.contains("`import all` private import visibility"),
            "{error}"
        );
        assert!(!error.contains("not implemented"), "{error}");
    }
    // `expose` is an attribute (`@[expose]`), not a modifier.
    p.write(
        "Main.lean",
        &format!("module\nprelude\nimport Markers\nexpose {ID}"),
    );
    p.refused("check-source");
    p.refused("run");
    assert!(!p.lean().status.success());
    for modifiers in ["meta", "public meta"] {
        p.write(
            "Main.lean",
            &format!("module\nprelude\nimport Markers\n{modifiers} {ID}"),
        );
        p.complete("check-source");
        p.complete("run");
        assert!(p.lean_complete().is_empty());
    }
    // A public definition as the control: not every modifier is refused.
    p.write(
        "Main.lean",
        &format!("module\nprelude\nimport Markers\npublic {ID}"),
    );
    // `check-source` counts the three marker axioms too; `run` reports each module's own.
    for (command, commands) in [
        ("check-source", "\"files\":2,\"commands\":4,"),
        ("run", "{\"module\":\"Main\",\"commands\":1,"),
    ] {
        let report = p.complete(command);
        assert!(report.contains("\"authority\":true"), "{report}");
        assert!(report.contains(commands), "{report}");
    }
    assert!(p.lean_complete().is_empty());
    p.write("Main.lean", PRIVATE_ID);
    p.complete("check-source");
}

#[test]
fn installed_source_doors_accept_meta_imports_without_leaking_private_dependencies() {
    let p = Project::new();
    p.write("Api.lean", &format!("{EXPOSED}{ID}"));
    p.write(
        "Secret.lean",
        &format!("{EXPOSED}def hidden.{{u}} {{A : Sort u}} (x : A) : A := x"),
    );
    // Only code of the `meta` phase may run a `meta` import, so the users here are not compiled.
    p.write(
        "Wrapper.lean",
        "module\nprelude\nimport Markers\npublic meta import Api\nmeta import Secret\n\
         noncomputable def localUse.{u} {A : Sort u} (x : A) : A := hidden (identity x)",
    );
    p.write(
        "Main.lean",
        "module\nprelude\nimport Markers\npublic meta import Wrapper\n\
         public noncomputable def use.{u} {A : Sort u} (x : A) : A := identity x",
    );
    p.complete("check-source");
    p.complete("run");
    assert!(p.lean_complete().is_empty());
    p.write(
        "Main.lean",
        "module\nprelude\nimport Markers\npublic meta import Wrapper\n\
         public noncomputable def leak.{u} {A : Sort u} (x : A) : A := hidden x",
    );
    for command in ["check-source", "run"] {
        let error = p.refused(command);
        assert!(error.contains("hidden"), "{error}");
    }
    assert!(!p.lean().status.success());
}

/// Which definitions of an import the compiler may use (`checkMeta`,
/// `src/Lean/Compiler/LCNF/Visibility.lean:62-125`). The expected output is the pinned
/// `lean` v4.36.0's own, on these files.
#[test]
fn compiled_definitions_use_only_imports_of_their_own_phase() {
    const LIB: &str = "module\nprelude\nimport Markers\n\
        public inductive B : Type where\n  | on\n  | off\n\
        public def flip (b : B) : B := b\n\
        @[expose] public def keep.{u} {A : Sort u} (x : A) : A := x\n\
        public opaque op (b : B) : B := b\n";
    const MID: &str =
        "module\nprelude\npublic import Lib\npublic def viaLib (b : B) : B := flip b\n";
    const USE: &str = "def g (b : B) : B := flip b";
    let refused = |column: usize, name: &str, module: &str| {
        format!(
            "Main.lean:5:{column}: error: Invalid definition `g`, may not access declaration \
             `{name}` imported as `meta`; consider adding `import {module}`\n"
        )
    };
    let p = Project::new();
    p.write("Lib.lean", LIB);
    p.write("Mid.lean", MID);
    p.write("MetaMid.lean", "module\nprelude\npublic meta import Lib\n");
    for (imports, body, expected) in [
        ("meta import Lib", USE, Some(refused(4, "flip", "Lib"))),
        ("import Lib", USE, None),
        ("import all Lib", USE, None),
        ("meta import all Lib", USE, None),
        ("meta import Mid", USE, Some(refused(4, "flip", "Lib"))),
        ("import MetaMid", USE, Some(refused(4, "flip", "Lib"))),
        ("import Mid", USE, None),
        (
            "meta import Lib",
            "def g : B := B.on",
            Some(refused(4, "B.on", "Lib")),
        ),
        (
            "meta import Lib",
            "def g (b : B) : B := op b",
            Some(refused(4, "op", "Lib")),
        ),
        // The smallest name in the pin's order is reported, not the first use.
        (
            "meta import Mid",
            "def g (b : B) : B := viaLib (flip b)",
            Some(refused(4, "viaLib", "Mid")),
        ),
        (
            "public meta import Lib",
            "public def g (b : B) : B := flip b",
            Some(refused(11, "flip", "Lib")),
        ),
        // Types are erased, and what is never compiled has no phase.
        ("meta import Lib", "def g (b : B) : B := b", None),
        (
            "meta import Lib",
            "noncomputable def g (b : B) : B := flip b",
            None,
        ),
        ("meta import Lib", "axiom a : B → B", None),
    ] {
        p.write(
            "Main.lean",
            &format!("module\nprelude\nimport Markers\n{imports}\n{body}\n"),
        );
        let output = p.lean();
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stdout,
            expected.as_deref().unwrap_or(""),
            "{imports}; {body}: {stderr}"
        );
        assert_eq!(stderr, "", "{imports}; {body}");
        assert_eq!(output.status.code(), Some(i32::from(expected.is_some())));
    }
    // A definition reached both ways has both phases, in either order and at any depth. The
    // phase of the direct import still decides for what that module declares itself.
    for (imports, body, expected) in [
        ("import Lib\nmeta import Lib", USE, ""),
        ("meta import Lib\nimport Lib", USE, ""),
        ("import Mid\nmeta import Mid", USE, ""),
        ("meta import Mid\nimport Mid", USE, ""),
        ("meta import Lib\nimport Mid", USE, ""),
        (
            "import Lib\nmeta import Mid",
            "def g (b : B) : B := viaLib b",
            "Main.lean:6:4: error: Invalid definition `g`, may not access declaration `viaLib` \
             imported as `meta`; consider adding `import Mid`\n",
        ),
    ] {
        p.write(
            "Main.lean",
            &format!("module\nprelude\nimport Markers\n{imports}\n{body}\n"),
        );
        let output = p.lean();
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            expected,
            "{imports}"
        );
        assert_eq!(String::from_utf8_lossy(&output.stderr), "", "{imports}");
        assert_eq!(output.status.code(), Some(i32::from(!expected.is_empty())));
    }
}

/// `importModulesCore` (`src/Lean/Environment.lean:2480-2484`) lets a `module` file import
/// only `module` files directly, and reports the first that is not at the file's header.
#[test]
fn a_module_file_refuses_a_direct_import_of_a_file_that_is_not_one() {
    let p = Project::new();
    p.write("Plain.lean", "prelude\naxiom P : Type\n");
    for (header, line) in [
        ("module\nprelude\nimport Plain\n", 1),
        ("module\nprelude\nimport Markers\npublic import Plain\n", 1),
        (
            "/- a comment -/\n\nmodule\nprelude\npublic meta import Plain\n",
            3,
        ),
    ] {
        p.write("Main.lean", header);
        let output = p.lean();
        assert_eq!(output.status.code(), Some(1), "{header}");
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            format!("Main.lean:{line}:0: error: cannot import non-`module` Plain from `module`\n"),
            "{header}"
        );
        assert!(output.stderr.is_empty());
        assert!(
            p.refused("check-source")
                .contains("cannot import non-`module` Plain from `module`")
        );
    }
    // A file that is not a `module` may import either kind.
    p.write(
        "Main.lean",
        "prelude\nimport Plain\nimport Markers\naxiom use : P\n",
    );
    assert_eq!(p.lean_complete(), "");
}

const PHASE_LIB: &str = "module\nprelude\nimport Markers\n\
    public inductive B : Type where\n  | on\n  | off\n\
    public def flip (b : B) : B := b\n\
    @[expose] public def keep.{u} {A : Sort u} (x : A) : A := x\n";

/// `meta` declarations and `meta section` (`src/Lean/Compiler/MetaAttr.lean:75-97`,
/// `src/Lean/Compiler/LCNF/Visibility.lean:62-125`). The expected output is the pinned `lean`
/// v4.36.0's own, on these files.
#[test]
fn meta_declarations_and_sections_follow_the_pins_phase_rules() {
    let p = Project::new();
    p.write("Lib.lean", PHASE_LIB);
    p.write(
        "Met.lean",
        "module\nprelude\nimport Markers\npublic import Lib\npublic meta import Lib\n\
         public meta def mflip (b : B) : B := flip b\n\
         public meta inductive M : Type where\n  | one\n  | two (b : B)\n\
         public def plain (b : B) : B := b\n\
         public meta section\ndef inSection (b : B) : B := mflip b\nend\n",
    );
    for (imports, body, expected) in [
        ("meta import Lib", "meta def g (b : B) : B := flip b", ""),
        (
            "import Lib",
            "meta def g (b : B) : B := flip b",
            "Main.lean:5:9: error: Invalid `meta` definition `g`, `flip` is not accessible here; consider adding `public meta import Lib`\n",
        ),
        (
            "import Lib\nmeta import Lib",
            "meta def g (b : B) : B := flip b",
            "",
        ),
        (
            "import Lib\nmeta import Lib",
            "meta def f (b : B) : B := b\ndef g (b : B) : B := f b",
            "Main.lean:7:4: error: Invalid definition `g`, may not access declaration `f` marked as `meta`\n",
        ),
        (
            "import Lib\nmeta import Lib",
            "meta def f (b : B) : B := b\nmeta def g (b : B) : B := f b",
            "",
        ),
        (
            "import Lib\nmeta import Lib",
            "def f (b : B) : B := b\nmeta def g (b : B) : B := f b",
            "Main.lean:7:9: error: Invalid `meta` definition `g`, `f` not marked `meta`\n",
        ),
        (
            "public import Lib\nmeta import Lib",
            "public meta def g (b : B) : B := flip b",
            "",
        ),
        (
            "meta import Lib",
            "public meta def g : B := flip B.on",
            "Main.lean:5:20: error(lean.unknownIdentifier): Unknown identifier `B`\n\nNote: A public declaration `B` exists but is imported privately; consider adding `public import Lib`.\n",
        ),
        (
            "public meta import Lib",
            "public meta def g (b : B) : B := flip b",
            "",
        ),
        (
            "public import Lib\nmeta import Lib",
            "meta def f (b : B) : B := flip b\npublic meta def g (b : B) : B := f b",
            "",
        ),
        (
            "public import Lib",
            "public meta def g (b : B) : B := flip b",
            "Main.lean:5:16: error: Invalid `meta` definition `g`, `flip` is not accessible here; consider adding `public meta import Lib`\n",
        ),
        (
            "public import Lib\npublic meta import Lib\nimport Met",
            "public meta def g (b : B) : B := mflip b",
            "Main.lean:7:16: error: Invalid public `meta` definition `g`, `mflip` is not accessible here; consider adding `public import Met`\n",
        ),
        (
            "import Lib\nimport Met",
            "meta def g (b : B) : B := mflip b",
            "",
        ),
        (
            "import Lib\nimport Met",
            "def g (b : B) : B := mflip b",
            "Main.lean:6:4: error: Invalid definition `g`, may not access declaration `mflip` marked as `meta`\n",
        ),
        (
            "import Lib\nimport Met",
            "def g (b : B) : B := inSection b",
            "Main.lean:6:4: error: Invalid definition `g`, may not access declaration `inSection` marked as `meta`\n",
        ),
        (
            "import Lib\nimport Met",
            "def g : M := M.one",
            "Main.lean:6:4: error: Invalid definition `g`, may not access declaration `M.one` marked as `meta`\n",
        ),
        ("import Lib\nimport Met", "meta def g : M := M.one", ""),
        (
            "import Lib\nimport Met",
            "meta def g (b : B) : B := plain b",
            "Main.lean:6:9: error: Invalid `meta` definition `g`, `plain` is not accessible here; consider adding `public meta import Met`\n",
        ),
        (
            "",
            "meta inductive I : Type where\n  | x\n  | y\ndef f : I := I.y\nmeta def g : I := I.x",
            "",
        ),
        (
            "import Lib\nmeta import Lib",
            "meta section\ndef f (b : B) : B := b\ndef g (b : B) : B := f b\nend\ndef h (b : B) : B := g b",
            "Main.lean:10:4: error: Invalid definition `h`, may not access declaration `g` marked as `meta`\n",
        ),
        (
            "import Lib\nmeta import Lib",
            "meta section Foo.Bar\ndef f (b : B) : B := b\nend Foo.Bar\ndef h (b : B) : B := f b",
            "Main.lean:9:4: error: Invalid definition `h`, may not access declaration `f` marked as `meta`\n",
        ),
        (
            "import Lib\nmeta import Lib",
            "def p (b : B) : B := b\nnoncomputable meta section\ndef f (b : B) : B := p b\nend",
            "Main.lean:8:4: error: Invalid `meta` definition `f`, `p` not marked `meta`\n",
        ),
        (
            "public import Lib\npublic meta import Lib",
            "public meta section\ndef f (b : B) : B := b\nend\n@[expose] public meta section\ndef g (b : B) : B := f b\nend\npublic def h (b : B) : B := g b",
            "Main.lean:12:11: error: Invalid definition `h`, may not access declaration `g` marked as `meta`\n",
        ),
        (
            "import Lib\nmeta import Lib",
            "inductive E (a : B) : Prop where\n  | mk : E a\nmeta theorem t : E B.on := E.mk",
            "Main.lean:8:5: error: 'meta' theorems are not allowed, 'meta' is a code generation directive\n",
        ),
        (
            "import Lib\nmeta import Lib",
            "inductive E (a : B) : Prop where\n  | mk : E a\nmeta section\ntheorem t : E B.on := E.mk\nend",
            "",
        ),
        (
            "import Lib\nmeta import Lib",
            "meta abbrev A : Type := B\ndef g (b : A) : B := b",
            "",
        ),
        (
            "import Lib\nmeta import Lib",
            "meta opaque op (b : B) : B := b\ndef g (b : B) : B := op b",
            "Main.lean:7:4: error: Invalid definition `g`, may not access declaration `op` marked as `meta`\n",
        ),
        ("import Lib\nmeta import Lib", "meta axiom a : B", ""),
        (
            "import Lib",
            "@[expose] public def g := flip B.on",
            "Main.lean:5:26: error(lean.unknownIdentifier): Unknown identifier `flip`\n\nNote: A public declaration `flip` exists but is imported privately; consider adding `public import Lib`.\n",
        ),
        (
            "import Lib",
            "public inductive Q where\n  | q (b : B)",
            "Main.lean:6:11: error(lean.unknownIdentifier): Unknown identifier `B`\n\nNote: A public declaration `B` exists but is imported privately; consider adding `public import Lib`.\n",
        ),
        (
            "import Lib\nmeta import Lib",
            "meta structure S : Type where\n  a : B\nmeta def mk1 (b : B) : S := S.mk b\nmeta def a1 (s : S) : B := s.a\ndef a2 (s : S) : B := s.a",
            "",
        ),
        (
            "import Lib\nmeta import Lib",
            "meta class K (A : Type) where\n  k : A\nmeta instance i : K B := K.mk B.on\nmeta def g : B := K.k\ndef h : B := i.k",
            "Main.lean:10:4: error: Invalid definition `h`, may not access declaration `i` marked as `meta`\n",
        ),
        (
            "import Lib\nmeta import Lib",
            "def p (b : B) : B := b\nmeta example : B := B.on\nmeta example : B := p B.on",
            "Main.lean:8:5: error: Invalid `meta` definition `_example`, `p` not marked `meta`\n",
        ),
        (
            "",
            "mutual\nmeta inductive X : Type where\n  | x (y : Y)\ninductive Y : Type where\n  | y\nend",
            "Main.lean:4:0: error: A mix of `meta` and non-`meta` declarations in the same `mutual` block is not supported\n",
        ),
        (
            "",
            "mutual\nmeta inductive X : Type where\n  | x (y : Y)\nmeta inductive Y : Type where\n  | y\nend\ndef d : Y := Y.y",
            "",
        ),
        (
            "public import Lib\npublic meta import Lib",
            "public meta section\nprivate def f (b : B) : B := b\ndef g (b : B) : B := f b\nend",
            "",
        ),
        (
            "import Lib\nmeta import Lib",
            "noncomputable def n (b : B) : B := b\nmeta def g (b : B) : B := n b",
            "Main.lean:7:9: error(lean.dependsOnNoncomputable): failed to compile definition, consider marking it as 'noncomputable' because it depends on 'n', which is 'noncomputable'\n",
        ),
        (
            "import Lib\nmeta import Lib",
            "def p (b : B) : B := b\nmeta def g (b : B) : B := p b\nmeta def h (b : B) : B := p b",
            "Main.lean:7:9: error: Invalid `meta` definition `g`, `p` not marked `meta`\nMain.lean:8:9: error: Invalid `meta` definition `h`, `p` not marked `meta`\n",
        ),
    ] {
        let imports = if imports.is_empty() {
            String::new()
        } else {
            format!("{imports}\n")
        };
        p.write(
            "Main.lean",
            &format!("module\nprelude\nimport Markers\n{imports}{body}\n"),
        );
        let output = p.lean();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            expected,
            "{imports}{body}: {stderr}"
        );
        assert_eq!(stderr, "", "{imports}{body}");
        assert_eq!(output.status.code(), Some(i32::from(!expected.is_empty())));
    }
}

/// A public signature cannot see a private name, and must say so instead of auto-binding it as
/// a new implicit variable (`throwUnknownIdWithSuggestions`, `src/Lean/Elab/App.lean`). A
/// private name another namespace owns does not count, and neither does an ambiguous one.
#[test]
fn public_declarations_report_a_private_name_instead_of_auto_binding_it() {
    let p = Project::new();
    for (body, expected) in [
        (
            "inductive Secret : Type where\n  | a\npublic inductive Q : Type 1 where\n  | q (x : Secret)",
            Some((7, 11)),
        ),
        (
            "inductive Secret : Type where\n  | a\npublic inductive Q where\n  | q (x : Secret)",
            Some((7, 11)),
        ),
        (
            "inductive Secret : Type where\n  | a\npublic inductive Q : Secret -> Type where\n  | q (x : Secret) : Q x",
            Some((6, 21)),
        ),
        (
            "inductive Secret : Type where\n  | a\npublic inductive Q (x : Secret) : Type where\n  | q",
            Some((6, 24)),
        ),
        (
            "inductive Secret : Type where\n  | a\nmutual\npublic inductive Q : Type 1 where\n  | q (x : Secret)\npublic inductive R : Type 1 where\n  | r (x : Q)\nend",
            Some((8, 11)),
        ),
        (
            "inductive Secret : Type where\n  | a\npublic structure S : Type 1 where\n  x : Secret",
            Some((7, 6)),
        ),
        (
            "inductive Secret : Type where\n  | a\npublic structure S (x : Secret) : Type 1 where\n  y : Type",
            Some((6, 24)),
        ),
        (
            "inductive Secret : Type where\n  | a\npublic class S (x : Secret) : Type 1 where\n  y : Type",
            Some((6, 20)),
        ),
        (
            "inductive Secret : Type where\n  | a\npublic axiom ax : Secret",
            Some((6, 18)),
        ),
        (
            "inductive Secret : Type where\n  | a\npublic def f (x : Secret) : Secret := x",
            Some((6, 18)),
        ),
        (
            "inductive Secret : Type where\n  | a\npublic abbrev A (x : Secret) : Type 1 := Type",
            Some((6, 21)),
        ),
        (
            "inductive Secret : Type where\n  | a\npublic section\ninductive Q : Type 1 where\n  | q (x : Secret)\nend",
            Some((8, 11)),
        ),
        (
            "namespace N\ninductive Secret : Type where\n  | a\npublic inductive Q : Type 1 where\n  | q (x : Secret)\nend N",
            Some((8, 11)),
        ),
        (
            "namespace N\ninductive Secret : Type where\n  | a\nend N\npublic inductive Q : Type 1 where\n  | q {x : Secret}",
            None,
        ),
        (
            "namespace N\ninductive Secret : Type where\n  | a\nend N\nnamespace M\ninductive Secret : Type where\n  | a\nend M\nopen N M\npublic inductive Q : Type 1 where\n  | q {x : Secret}",
            None,
        ),
    ] {
        p.write(
            "Main.lean",
            &format!("module\nprelude\nimport Markers\n{body}\n"),
        );
        let expected = expected.map_or(String::new(), |(line, column)| {
            format!(
                "Main.lean:{line}:{column}: error(lean.unknownIdentifier): Unknown identifier \
                 `Secret`\n\nNote: A private declaration `Secret` (from the current module) \
                 exists but would need to be public to access here.\n"
            )
        });
        let output = p.lean();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            expected,
            "{body}: {stderr}"
        );
        assert_eq!(stderr, "", "{body}");
        assert_eq!(output.status.code(), Some(i32::from(!expected.is_empty())));
    }
}
