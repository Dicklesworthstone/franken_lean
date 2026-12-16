# Native Lake boundaries

`lake build +Module:olean` now builds the checked `.olean` facet of a module
owned by a declared TOML or supported native Lean `lean_lib`. It reads the complete local source import
closure, checks modules in dependency order through K1 and the independent
checker, and emits one pinned-format artifact per module. Each artifact contains
only that module's declarations and its actual imports. Source seeds and full
environment snapshots are never substituted for module products.

Each module's output directory is its owning package's `buildDir/lib/lean`,
normally `.lake/build/lib/lean`. Package `srcDir`, library `srcDir`, and library
`roots` determine source paths. TOML builds can follow transitive local path
requirements, including sibling packages. Modules outside the requested import
closure are not compiled. A module can be selected without `+` when its name
does not also name a declared target in any selected package.

Checked source simp registrations can accompany those artifacts. The supported
slice includes forward equality theorems and unfolding for definitions marked
`reducible` before their simp registration. The artifact retains each rule's
priority, discrimination keys and reflexivity flags as they were at registration
time. Later reducibility changes do not rewrite an earlier registration; adding
the attribute again captures the new state. Each module exports its own additions,
including when dependencies form a diamond or a build reuses persisted records.

An ordinary definition may need generated, checked equation theorems before its
simp registration can be exported. That generation, reverse or non-equality
rules needing auxiliary proofs, erasures, and imported-theorem re-registration
remain unsupported in this artifact path. Unsupported indexing or exhausted
metadata budgets also refuse artifact production. These export limits do not
remove existing native source simp support, and metadata never substitutes for
checking the underlying declarations.

This example builds without an installed Reference toolchain: `prelude` makes
the files' lack of implicit `Init` explicit, and all declarations use the core
type theory.

```sh
mkdir -p Proofs
cat > lakefile.toml <<'EOF'
name = "checked_proofs"
defaultTargets = ["Proofs"]

[[lean_lib]]
name = "Proofs"
EOF
cat > Proofs/Base.lean <<'EOF'
prelude
noncomputable def Proofs.identity (A : Type) (a : A) : A := a
theorem Proofs.keep (P : Prop) (h : P) : P := h
EOF
cat > Proofs.lean <<'EOF'
prelude
import Proofs.Base
noncomputable def Proofs.again (A : Type) (a : A) : A := Proofs.identity A a
EOF

lake build +Proofs:olean
fln olean inspect --constants .lake/build/lib/lean/Proofs/Base.olean
fln olean inspect --constants .lake/build/lib/lean/Proofs.olean

# Check a downstream source against the emitted artifacts, not the source files.
mkdir -p consumer
cat > consumer/Use.lean <<'EOF'
prelude
import Proofs
theorem imported (P : Prop) (h : P) : P := Proofs.keep P h
EOF
LEAN_PATH="$PWD/.lake/build/lib/lean" fln check-source consumer/Use.lean
```

### Build a local toolchain with a small native base library

From the repository root after the [source build](../README.md#installation),
choose a new output directory. The builder uses the four local binaries and
the vendored Lean sources. It runs Lake with an isolated home, binary search
path and import store. It checks the resulting library again under the release
policy before installing the binaries into the prefix.

```bash
bash scripts/build_local_toolchain.sh target/release ./local-build
export FLN_BIN="$PWD/local-build/toolchain/bin"
unset LEAN_PATH LEAN_SYSROOT
cd local-build
mkdir client
cd client
cat > Answer.lean <<'EOF'
prelude
import Init.Prelude

def increment (n : Nat) : Nat := Nat.succ n
theorem correct : Eq (increment 41) 42 := Eq.refl 42
def answer : Nat := increment 41
EOF
"$FLN_BIN/lean" Answer.lean
"$FLN_BIN/fln" run --emit-flbc answer.flbc --emit-sidecar answer.meta Answer.lean
"$FLN_BIN/fln" flbc run --json --sidecar answer.meta answer.flbc
```

The replay returns scalar `42`. You can move the whole `toolchain` directory.
The sibling `build` directory contains the two Lake packages, import records
and JSON reports. A failed build leaves its inputs there for inspection.

The six modules are `Init.Prelude`, `Init.Coe`, `Init.Data.Cast`,
`Init.Data.Option.Coe`, `Init.Data.OfScientific.Basic` and
`Init.MethodSpecsSimp`. Use explicit imports after `prelude`. Ordinary files
with implicit `Init` still need a full library on `LEAN_PATH`. This development
prefix lacks the full compiler signatures, macro census, native headers and
link libraries required for general Lean development.

The native loader validates a plain package version such as `v!"0.1.0"` in
a declarative package header. This covers the generated Lean project templates.
Interpolation, computed versions, and earlier Lean declarations that could
change version decoding require the full version elaborator.

A package configured with `lakefile.lean` can use checked Lean definitions and
file-local notation to compute its source directories, build directory, and
library module roots:

```lean
import Lake
open System Lake DSL

def sourceFolder (part : String) : FilePath := FilePath.mk ("sources/" ++ part)
def libraryRoots (suffix : String) : Array Lean.Name :=
  #[Lean.Name.str Lean.Name.anonymous ("Pro" ++ suffix), `Support]

package checked_proofs where
  srcDir := sourceFolder "lean"
  buildDir := FilePath.mk (".lake/" ++ "native")

@[default_target] lean_lib Bundle where
  srcDir := "library"
  roots := libraryRoots "ofs"
```

Here `lake build +Proofs:olean` reads `sources/lean/library/Proofs.lean` and
writes `.lake/native/lib/lean/Proofs.olean`. The same library also owns `Support`
and its submodules. Its declared name `Bundle` is not an additional root.
Without a `roots` field, a library's default root is its declared name; an
explicit `roots := #[]` instead leaves it with no roots. Root order and
duplicates are preserved. `@[default_target]` selects the ordered default-target list.
Without explicit fields, package `srcDir` is `.`, `buildDir` is `.lake/build`,
and library `srcDir` is `.`. When both configuration files exist, TOML retains
precedence.

The native adapter handles `import Lake`, `package`, `lean_lib`, and `lean_exe` itself.
It loads the real pinned `Init.System.FilePath` artifact closure using the
selected import posture; that closure must be available through `LEAN_PATH`
or the installed pinned toolchain. Every ordinary declaration and generated
field definition is checked before any configuration expression executes.
Directory fields have the actual `System.FilePath` type, including the imported
String coercion; library `roots` has type `Array Lean.Name`, and executable
`root` has type `Lean.Name`. Only the selected directory fields' String
projections and structural name projections execute on Golem;
unused closed definitions are checked but are not evaluated. No upstream Lake
elaborator or loader executes, and no replacement logical FilePath is seeded.
Names are read component by component, so the single quoted component `«A.B»`
cannot become the hierarchical module `A.B`. Anonymous names, numeric components,
and components containing dots, path separators, or other unsupported characters
are refused. Each roots field is bounded to 256 names, 128 components per name,
and 64 KiB of aggregate returned text. Execution budget exhaustion remains
inconclusive rather than being accepted as an empty configuration.

This configuration slice supports the ordinary `import Lake` header,
top-level `package`, `lean_lib`, and `lean_exe` after `open Lake DSL`, package
`srcDir` and `buildDir`, library `srcDir` and `roots`, executable `srcDir`
and `root`, and the test/lint driver fields described below. An executable's
default root is its target name. Executable targets
must have distinct roots, even when their source directories differ.
`@[default_target]` also accepts executable targets. Layout `where` fields and
empty configurations are supported. Additional imports, scripts, other fields,
arbitrary declaration attributes,
same-line field separators, and trailing local `where` declarations are
explicitly refused. All configured directories must remain within the package.
Bad types, invalid later declarations, unsafe execution, or failed evaluation
prevent artifact publication.

External imports are read from `LEAN_PATH` first, then the installed
`lib/lean` directory under `LEAN_SYSROOT` or the prefix containing `bin/lake`.
Without either search location, development builds look under the pinned
toolchain in `ELAN_HOME` or `~/.elan`. How their `.olean` closure
reaches the environment is the import posture (bead `fln-uyuz`), and every
report names it per closure (`import_posture`, and `imports[]` with `trust`,
`admission`, `closureKey`, `record`, `recordWrite`):

- `--import-posture reuse-verified`, the default here, for `fln check-source`, and
  for editor sessions (`fln serve-lsp`, `lean --server`; see
  NATIVE_EDITOR_PROOFS.md).
  The closure is keyed by one digest over every byte of every imported part, the
  import roots, the options and the admission authority: a build-time digest of
  the kernel, checker and decoder crates and the toolchain the binary was built
  from (`fln_admission::AUTHORITY`), so a rebuild that changes only the
  elaborator keeps its records. If a binary with that authority admitted those
  exact bytes before, its record is read back, the closure is
  rebuilt from the bytes, and it is used only if it reaches every logical root
  that admission reached (each module's, the declarations', and the result after
  metadata); otherwise both checkers admit it and the admission is recorded.
  Records live in `FLN_IMPORT_REUSE_DIR`, else `$XDG_CACHE_HOME/fln/import-reuse`,
  else `~/.cache/fln/import-reuse`. A record is a cache over a council admission,
  as trustworthy as the store it sits in; this is D6's single named carve-out.
- `--import-posture recheck` admits the whole closure again with both checkers
  and never reads or writes a record. `fln check-olean`, its `--continue` frontier
  and its receipts take no posture at all: G1 evidence is always `recheck`.
- `trust-producer` (plan §7.2) is refused as not implemented.

Lean configurations additionally report their own checked import closure in
`configuration_imports[]`, separately from the compiled modules' `imports[]`.
This report is present even when every package module uses `prelude` and thus
has no external imports. `lake check-build --json` reports the configuration
closure as well.

Every source file without `prelude` requires
the real `Init` import; absence or rejection of that dependency fails the build.
External dependencies can be inherited through local source imports. Builds
whose source modules require different external environments currently refuse
instead of exposing an unrelated sibling's imports.

Source modules are reused across builds by content, under the same posture
(bead `franken_lean-z8j.1.1`). Under `reuse-verified`, every module a successful
build elaborates leaves a record in the record directory's `source-modules/`.
The record is keyed by one digest over:
- the running binary's identity;
- the options;
- the logical root of the external import world;
- the module's name and source bytes;
- the ordered steps that build its imported environment, each local dependency
  named by the logical root of its checked environment.

A later build that reaches a module with that exact key re-admits the module from
its record instead of elaborating it:
- the recorded artifact's declarations are planned as `fln check-olean` plans
  them;
- both checkers admit them onto the module's real imported environment, which
  must have the recorded root;
- the recorded journal rows are replayed, and the result must reach the
  recorded root;
- re-encoding the result must give the recorded artifact byte for byte.

Any other record is refused by name (`refused:seal`, `refused:key`,
`refused:result-root`, ...): a damaged or misfiled record, one from another
binary, or one that fails any of those checks. The module is then elaborated
and its record rewritten. So:
- a no-op build, or a build after an mtime-only touch, elaborates nothing;
- a body edit elaborates the edited module and every module whose imported
  environment changed with it;
- an edit that leaves a module's checked declarations unchanged, such as a
  comment, elaborates that module only;
- a source edit with its old mtime restored still rebuilds.

Existing output files, their timestamps and old placeholder contents never take
part: a hit republishes the re-encoded artifact without reading the build
directory.

Re-admission does not show that the recorded declarations are the ones the
source elaborates to. Like an import record, a module record is only as
trustworthy as the store it sits in. Re-admission also still needs the module's
imported environment, so a module under the implicit `Init` pays for the reused
`Init` closure even when nothing changed. `--import-posture recheck` elaborates
every module and reads and writes no record.

### Running declared executables

`lake exe TARGET [ARGS...]` and its `lake exec` alias run a declared
`lean_exe` through the checked native Golem pipeline. The target may come from
`lakefile.toml` or the supported typed `lakefile.lean` configuration slice.
The entry source path combines package `srcDir`, target `srcDir`, and the
target's exact hierarchical root module name.

For example:

```toml
name = "native_program"
srcDir = "src"

[[lean_exe]]
name = "runner"
root = "App.Main"
srcDir = "application"
```

Place this program in `src/application/App/Main.lean`:

```lean
def main (args : List String) : IO UInt32 := do
  for value in args do
    IO.println value
  pure 7
```

With the pinned imports available, `lake exe runner --help "" "hello world"`
passes those three arguments to the program and preserves its nonzero status.
Every word after the target belongs to the program, including `--`, option-like
arguments, empty strings, and Unicode. Lake options, including `--dir`,
`--jobs`, `--import-posture`, `--fln-max-steps`, and `--fln-max-frames`, must
precede the target. Invalid UTF-8 and oversized argv are refused before any
Lean configuration is evaluated.

Local dependencies must belong to declared libraries with their configured
roots and source directories. Loose source files and other executable targets
do not become ambient libraries. The captured source closure goes through the
same import admission, module checking, and `main` contract as `lean --run`.
Implicit `Init` is loaded for ordinary files. Changes to local dependencies
are checked on the next invocation. A failed dependency prevents `main` from
running; completed frontend output precedes the single `main` invocation.

TOML artifact builds and executables can use libraries from local packages. For
example, the root package can declare a sibling whose own `lakefile.toml`
declares a `Shared` library:

```toml
[[require]]
name = "shared"
path = "../shared"
```

An executable or library module can then `import Shared` through the dependency's
configured package and library source directories. Local requirements are resolved
transitively before source checking. The resolver matches the pin's reverse
breadth-first selection: a package name selected earlier keeps its chosen path
when another requirement names it. Diamonds share that selection. The
requirement name determines package identity; a different `name` in the
dependency's own TOML does not rename it. Package dependency cycles and modules
claimed by distinct source owners are refused before checking or publication.

Each source path remains confined to its owning package. Explicitly naming a
sibling dependency does not permit a package's `srcDir` to escape its root.
Resolution is bounded to 64 packages and 4096 declared requirement edges, in
addition to the source-closure limits.

When the root has no `lake-manifest.json`, the first checked artifact build
publishes a version 1.3.0 root manifest before writing artifacts. The `exe`,
`exec`, `test` and `lint` commands publish it after selecting the program and
before running it. A later program or artifact failure can leave the manifest
in place. Creation refuses to overwrite a concurrent writer's file. The build
snapshot records the digest of the installed bytes.

Direct path requirements take precedence over entries inherited from child
manifests. An inherited path is relative to the package that supplied the
entry. Repeated direct declarations appear in the lock in resolution order.
Each missing child manifest produces a warning on that first load, before
program stderr. A JSON artifact build reports these in `manifest_warnings`.
`--quiet` and `-q` suppress the text build summary and preserve diagnostics,
query results, JSON output and program streams.
Child manifests remain untouched. Subsequent commands use the root lock and
skip the initial warnings. Use `lake update` to reselect changed paths.

Automatic first loads handle local paths with supported TOML or Lean
configurations. They refuse malformed child locks, custom child manifest
selectors, package overrides, copied dependencies and Git fetches. A root
lock can select an existing Git checkout at its recorded revision.
`query`, `lean`, `env` and `build explain` leave manifests unchanged.

The same selected package graph serves `exe`, `exec`, explicit module artifact
builds, and `build explain`. A dependency module can be selected directly:

```sh
lake build +Shared:olean
fln build explain --json +Shared:olean
```

Root modules importing `Shared` build its source closure automatically, with
each artifact published in its owning package's output directory. Explicit
`:ir` targets also follow local requirements,
subject to the module-system and compiler limits below. Configuration changes,
package reselection, and output moves are included in rebuild explanations.

Supported executable entry types are `IO Unit`, `IO UInt32`, and either of those with
one `List String` argument. Existing compiler, runtime-capability, and resource
limits still apply. VM exhaustion remains an inconclusive result.

The `exe`/`exec` route executes source and does not emit a linked binary or a Lake build
snapshot. It inherits the caller's working directory and environment; Lake's
augmented subprocess environment is not installed. Native executable build
facets, linking, dependency fetching, and full Lake configuration remain
outside this execution path.

### Running test and lint drivers

`lake test -- [ARGS...]` and `lake lint -- [ARGS...]` run configured executable
drivers through the same checked source closure and Golem main path as `lake exe`.
For example, a TOML package can select an executable declared in that package:

```toml
name = "project"
testDriver = "tests"
testDriverArgs = ["--configured", "two words"]
lintDriver = "tests"
lintDriverArgs = ["--lint"]

[[lean_exe]]
name = "tests"
root = "TestMain"
```

`lake test -- --help ""` passes four arguments to `main`, in order:
`--configured`, `two words`, `--help`, and an empty string. Only arguments after
`--` belong to the driver; options before it belong to Lake. Driver stdout,
stderr and its exit status are retained. A failed source dependency prevents
main from running, and VM limits remain typed inconclusive outcomes.

Lean package configurations support the same fields as checked `String` and
`Array String` terms, including computed values. An executable may instead carry
`@[test_driver]` or `@[lint_driver]`, including both tags on the same executable
and combinations with `@[default_target]`. Two targets tagged for the same
driver, or a nonempty explicit driver field combined with its tag, are errors.
An explicitly empty driver field permits its corresponding tag. Computed
argument arrays retain empty elements and ordering, with a 64 KiB bound on
returned argument text and element count; the combined program argv is also
subject to the ordinary source runner's input limit.

An unqualified driver is resolved only in the root package. A driver such as
`"tools/testRunner"` selects the package identity assigned by a requirement,
while configured driver arguments still come from the root package. Driver
components use Lean name syntax: a hyphenated component must be quoted, for
example `"«tool-package»/testRunner"`. Build-selector shorthands such as `@tools/`
and `/` do not apply to drivers. Local and materialized locked dependencies use
the existing checked package resolution and source containment rules.

This path executes source without emitting a native executable or build
snapshot. It inherits the caller's environment and working directory, as the
existing `lake exe` source path does. Script drivers, library test drivers
requiring default build facets, and builtin environment linting remain
explicitly unsupported. Test and lint configuration does not weaken the
requirements for checked imports or executable source.

### Querying module sources and artifacts

Use the source facets to inspect a workspace before compiling it.

```sh
lake query +Proofs:lean
lake query --json +Proofs:imports +Proofs:transImports
lake query --json Proofs:modules
```

`:lean` returns the selected source file's absolute path. `:imports` lists
direct workspace imports in source order, keeping the first occurrence of
each. `:transImports` visits dependencies first, emits shared dependencies
once, and fails on cycles and missing local sources. External imports such as
the toolchain's `Init` are outside these lists. In text mode each name occupies
one line and an empty list produces a blank line. JSON mode emits one array per
import request. These queries read headers without elaborating the body.
They can be mixed with artifact requests. The compiler uses the captured
source bytes and only the artifact requests become build roots.

`Library:modules` follows the selected library's imports in dependency order.
It visits the configured roots or globs in order and emits each module once.
`Lib.*` selects `Lib.lean` and all Lean sources under `Lib/`. `Lib.+` selects
only the descendants. Both require the directory to exist. As in Lake,
directory entries are visited depth first in filesystem order, which can
vary across copies of a project. Imports from other libraries are omitted.
The query refuses symlinks and limits discovery to 32,768 directory entries
per invocation, 128 name components and 256 source modules.

`lake build +Proofs:lean` checks the source file exists. A bare build with
no configured default targets succeeds with a warning unless `--allow-empty`
is supplied. Neither operation compiles modules or replaces the last checked
build snapshot. A configured default still needs its complete build facets.

`lake query` builds the same checked module facets as `lake build` and prints
their actual output paths. For example:

```sh
lake query +Proofs:olean
lake query --json @dependency/+Support:olean +Proofs:olean
```

Results follow the requested target order, including duplicate requests.
`--json` (or `-J`) emits one JSON string per path, and `--text` selects
plain paths. The last format option takes effect. Package-qualified selections
retain the selected package's source and output directories. Dependencies are
built as needed but do not add result lines unless explicitly requested.
Supported queries include `:olean`, checked editor metadata through `:ilean`,
and the executable `:ir` facet described below. Each artifact query uses the checked module records and writes build provenance
for `fln build explain`. A failed target or compilation emits no result paths
and does not replace the previous module products or successful snapshot.

With no explicit targets and no configured defaults, query succeeds with no
results. Default library or executable facets, additional artifact facets, and
`--no-build` remain unsupported; query does not invent paths for unavailable
products.

### Checked editor metadata

`lake build +Module:ilean` emits the pinned-format editor metadata for the
requested module and its local source dependencies. Each `.ilean` is generated
from checked source and actual identifier resolution, with original source
positions, declaration owners, and import visibility. It is published together
with the matching `.olean` and, for module-system sources, its server and private
companions.

```sh
lake build +Proofs:ilean
lake query --json +Proofs:ilean +Proofs:olean
fln ilean inspect --json .lake/build/lib/lean/Proofs.ilean
fln build explain --json +Proofs:ilean
```

Metadata generation uses its own bounded source observations; an existing
`.ilean` file or a cached module artifact cannot supply missing reference data.
Supported forms include the native declaration, binder, application, lambda,
and let paths, plus proof scripts using `exact`, `apply`, `refine`, `intro`,
`intros`, and `assumption`, with `first` and `try` alternatives. Nested proofs
and indented, parenthesized, or braced tactic sequences retain the resolved
global references from their checked terms. Failed alternatives preserve their
observed references and resource charges; unvisited branches and local
hypotheses add no references. Other tactic controls, tactic-selected lemmas,
imported macro execution, patterns, and unsupported reference forms refuse the
requested facet before any output is replaced. The native metadata path's
existing restrictions still apply; this is not complete InfoTree or
source-language coverage.

Mixed `:olean`, `:ilean`, and `:ir` requests share the same checked build and
publication rollback unit. A later build that would replace a module's logical
artifacts without regenerating an existing `.ilean` is refused, so old editor
positions cannot silently accompany new declarations. Request the `:ilean`
facet again to replace that family coherently. Metadata paths and their exact
hashes participate in build snapshots and output-change explanations.

### Executable module companions

`lake build +Module:ir` additionally compiles native executable IR for that
module and every local source dependency. It requires module-system source
files (those beginning with `module`) and publishes each `.ir` together with
the checked `.olean`, `.olean.server`, and `.olean.private` family. The logical
companions also carry the signatures needed by downstream Lean compilation.
Mixed
`:ir` and `:olean` targets are supported; an admission-only target outside an
executable target's dependency closure does not acquire an IR requirement.

For example, a module under a declared `Demo` library root can contain:

```lean
module
prelude
public import Init.Notation
public def Demo.choose (flag : Bool) (left right : Nat) : Nat :=
  if flag then left else right
public def Demo.increment (n : Nat) : Nat := Nat.add n 1
public opaque Demo.answer : Nat := 42
```

With the pinned imports available, `lake build +Demo:ir` produces executable
companions under `.lake/build/lib/lean`. The compiler consumes the exact
checked implementation environment, including private bodies, on both fresh
and reused builds. It does not recover compiler authority from output files.
Supported source signatures use Nat, String, Bool, and the compiler's supported
function carriers; the backend handles pure closures, acyclic branches, and
the vetted explicit Nat operations and `String.append`. Imported typeclass
dictionaries, including the dictionary used by ordinary `n + 1`, can require
unsupported runtime layouts; use the explicit primitive when it has the same
intended operation. Source-body analysis also conservatively refuses some
multiargument calls and local Boolean bindings when it cannot establish the
pinned reduced calling convention. Supported carriers alone do not make every
pure body compilable. Unsupported definitions refuse the entire facet before
any existing output is replaced. Explicit noncomputable definitions and
theorem bodies need no executable entries.

Safe opaque definitions use their checked private implementation for code
generation while their logical declarations remain opaque. Compilation rechecks
the body through a fresh private alias, preserves the original exported ABI,
and never publishes that alias or changes the declaration's logical
transparency. Downstream execution consumes the emitted `.ir`; logical
consumers still cannot unfold the opaque body with `rfl`.

For legacy files without the initial `module` keyword, request `+Module:olean`.
Lake uses the same compiler as `lean -o` to embed executable declarations and
signatures in that single file. This lets downstream Lean programs call supported
definitions without access to the original source. The standalone `:ir` facet
still requires the module system.

The legacy `:olean` facet guarantees logical admission. If the compiler reports
an unsupported capability, Lake publishes the checked logical file alone and
reports the reason in the build summary. In `lake --json build`, legacy module
rows carry `embeddedIr` and, when false, `embeddedIrReason`. Check every legacy
dependency before relying on execution. Use `lean -o` for a single-file build
that must fail on unsupported code generation. Exhausted budgets and internal
faults stop both commands before publication.

This remains a bounded compiler facet. Unsafe or partial exports, definitions
carrying executable-replacement or extern attributes, unsupported source
carriers, and cyclic control flow are also refused. Native object-code
generation, linking, and executable build facets remain unavailable.

The JSON report uses `fln.lake-build/2`, identifies `ir` when executable
companions are produced, `ilean` when only editor companions are produced, and
otherwise `olean`. It lists every emitted path.
It also reports:

- `executable_modules`: modules with an emitted `.ir` companion;
- `metadata_modules`: modules with an emitted `.ilean` companion;
- `modules_cached`: modules re-admitted from records;
- `module_elaborations`;
- `module_checks_reused`: modules reused from an earlier target of the same
  invocation;
- `module_records`: `on`, `off`, or `unavailable` with
  `module_records_reason`;
- `modules[]`: each module's `decision` (`elaborated`, `cached` or
  `reused-in-session`), `key`, `record` lookup and `recordWrite`.

All selected module closures must finish checking and encoding before output
replacement starts. Parse, elaboration, kernel, import, and encoding failures
leave prior artifacts unchanged. All package output destinations are preflighted
together, including collisions between artifact paths. Native builders hold a
publication lock for every affected output directory and save the previous
artifact bytes before the first replacement. File replacements use the existing
atomic writer; ordinary publication errors roll back the whole build across
package directories. This is not a crash-atomic multi-file generation protocol.
An interrupted publication can leave locks and requires inspection before
retrying. A failed rollback is reported explicitly and retains the locks. Source
and output symlinks are refused.

The current limits are 64 KiB of configuration, 1 MiB of source, 256 source
modules, 4,096 import rows, and 64 MiB of emitted artifacts. Compiler and checker
work also use the ordinary bounded source-check budgets. Resource exhaustion
is reported as non-authoritative failure, never as successful compilation.

Bare `lake build` of a library still refuses: its default `leanArts` facet also
requires the complete artifact set, including compiler outputs beyond the
explicit facets above. Executable
build facets and native linking, dependency fetching, custom globs, custom compiler
options, Lake configuration outside the slice above, and native
extension metadata without a pinned export encoding remain unsupported.
Unsupported TOML build settings are rejected rather than silently ignored.
These boundaries are not full Lake compatibility, fresh-artifact byte identity
with the Reference, or a claim that the Lake convergence bead is complete.

Every successful build writes a snapshot, `buildDir/fln-build.snapshot`, in the
invoking package (bead `franken_lean-z8j.1.2`). Schema
`fln.lake-build-snapshot/5` records the path and exact content hash of every
selected TOML configuration. For every module it records the source path and
content hash, the ordered imports, the output family paths and content hashes,
the record key and the decision. It also records the content hash of every
external `.olean` in the closure, with that module's imports. Paths within the
invoking package are relative; sibling package paths are absolute. The report
says `"snapshot":"written"`, or
`"failed"` with `snapshot_reason`; a failed write does not fail a published
build. A failed build leaves the last successful snapshot in place. No build
reads the snapshot: module reuse is decided by the record store alone.

`fln build explain [--dir D] [--json] [MODULE]` compares that snapshot with the
current tree and reports why each module of the recorded build (or of `MODULE`'s
closure) would rebuild. It elaborates and admits nothing, so this command still
requires a TOML configuration and explicitly refuses `lakefile.lean`. It resolves
the current selected packages and their source and output owners again; recorded
paths never authorize reading arbitrary artifacts. A build requested by source path records
its resolved package and module, so the explanation works from another directory.
For an older snapshot with an ambiguous relative source path, a fresh build
records the missing identity. It writes no artifacts,
manifests, or snapshots. `+Module:olean`, `+Module:ilean`, and `+Module:ir` can
select the recorded module's closure.

- The Reference decision follows Lake's file-cone model. A module rebuilds when
  its source bytes, its ordered imports, or the bytes of an external `.olean` in
  its import cone changed, or when a local import rebuilds.
- A changed, added, or removed selected TOML configuration conservatively
  rebuilds the entire recorded build. Source-only edits retain the narrower
  import-cone behavior, leaving unrelated branches up to date.
- A missing output rebuilds that module alone. A changed output is listed under
  changed outputs and changes no decision. An output route change is reported
  separately as `output-path`; output bytes are read only from the current
  owner's configured directory.
- Each changed input is named with its old and new content hashes.
- The native decision is reported as `unavailable (no Ledger records)`: it would
  need Ledger demand records, which do not exist.

Source timestamps and special text markers such as `-- fln-interface-change`
have no invalidation meaning: source edits are compared by content hash.
`--faithful-invalidation` is accepted and changes nothing,
because the Reference decision is already the file-cone model.

Exit codes: 0 with a decision. 5 when no snapshot exists, or when the decision
cannot be computed because an input cannot be read; the report then says which,
with status `incomplete` and decision `unknown`. 1 for a malformed snapshot or a
module outside the recorded build. Older snapshots without configuration
identities also yield `unknown` with exit 5; a successful build refreshes them.
A recorded module no longer owned by a selected package is explicitly
unavailable. JSON uses `fln.build-explain/2`.

`lake check-build` has the narrow meaning in the pinned Reference's
`Lake/CLI/Help.lean` and `Lake/CLI/Main.lean`: load the configuration, then return
zero exactly when default build targets are specified. It does not build targets
or check package sources, freshness, or artifacts. Empty or omitted
`defaultTargets` stay empty; a package name is
not a default target. Human success is silent. The native JSON extension labels
its check `default-target-presence`. Additional target arguments are rejected.

The same checked native Lean configuration slice serves `check-build`,
`build`, and `exe`; unsupported configuration is never replaced with metadata guessed
from its directory name. Supported declarative `lakefile.toml` configuration
remains available. Malformed default-target array elements are rejected, not
silently filtered out.

`lake clean` removes the `buildDir` that `lakefile.toml` names, `.lake/build`
when it names none, and nothing else. A `buildDir` that is absolute, empty, or
leaves the package through `..` is refused with exit 1 and nothing is removed;
the pin removes whatever the configuration names, and this does not delete
outside the package on a configuration's say-so. A package configured only by
`lakefile.lean` gets exit 5, because its build directory is not known without
evaluating it; again nothing is removed.

`lake new NAME [TEMPLATE]` and `lake init [NAME] [TEMPLATE]` write the pin's
`std`, `lib`, and `exe` templates. The CLI writes a TOML configuration by default.
Use `.lean`, `lib.lean`, or `exe.lean` for a Lean configuration, for example
`lake new demo lib.lean`. When the pinned toolchain is installed,
`lake_new_writes_the_tree_the_pinned_lake_writes` in
`crates/fln-cli/tests/cli_personalities_and_verbs.rs` compares the tree with the
one the pinned `lake new` writes, byte for byte, apart from `lean-toolchain` and
`.git`. The `math-lax` and `math` templates are refused with exit 5 before anything is created.
An unknown one gets the pin's own error and exit 1. Two things the pin does are
not done: no git repository is initialized, because git is spawned only to fetch
dependencies, and an existing `lean-toolchain` is left as it is.

`lake env` reports the sysroot from `LEAN_SYSROOT`, or from the toolchain layout
around the running binary. A binary outside a toolchain layout with
`LEAN_SYSROOT` unset gets exit 5 instead of an invented sysroot.

Installed-command tests in `crates/fln-cli/tests/lake_module_build.rs` inspect
every emitted artifact, import it into a separate downstream build, and check
proofs against the resulting artifact closure. Negative cases cover invalid
source, missing or cyclic imports, sibling-name leakage, unsupported facets and
settings, forged artifacts, source changes with preserved mtimes, output
preflight failures, symlinks, and source resource limits. Existing refusal and
build-provenance tests remain active.

`crates/fln-cli/tests/lake_lean_config.rs` exercises the installed binaries over
actual pinned FilePath imports: computed directories choose different source
trees, emitted artifacts decode and can be imported by a separate client, and
invalid configuration preserves previous outputs. The companion internal
configuration test bounds Golem instructions so accidentally evaluating an
unused ten-million-step computation fails, while the selected fields complete.

`crates/fln-cli/tests/lake_executable.rs` exercises installed Golem execution,
computed Lean executable roots and source directories, raw argv, local source
changes, output ordering, main types, exit status, import failures, and
nonpublication. Pin-dependent cases include actual Reference Lake consumers;
configuration controls retain type, name, duplicate-root, safety, and resource
refusals. The module artifact suite additionally checks opaque IR execution,
logical opacity in both readers, cache stability, and unsafe-export rollback.
