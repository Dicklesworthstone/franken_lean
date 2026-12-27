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

The prefix includes eleven modules. The base is `Init.Prelude`. The second
package builds `Init.Coe`, `Init.Data.Cast`, `Init.Data.Option.Coe`,
`Init.Data.OfScientific.Basic`, `Init.MethodSpecsSimp`, `Init.Notation`,
`Init.LetFun`, `Init.Grind.Annotated`, `Init.Internal.Order.Tactic` and
`Init.Control.Lawful.MonadLift.Basic`. Use explicit imports after `prelude`. Ordinary files
with implicit `Init` still need a full library on `LEAN_PATH`. This development
prefix lacks the full compiler signatures and compiled standard libraries
required for general Lean development.

### Link generated C on 64-bit little-endian Linux

For C clients, build Marrow as a static library alongside the four programs
and request it explicitly when assembling the prefix.

```bash
cargo rustc --offline --locked -p fln-unsafe-abi --crate-type staticlib --release
bash scripts/build_local_toolchain.sh --with-marrow target/release ./native-build
./native-build/build/marrow
```

The installer puts `libfln_unsafe_abi.a` in `toolchain/lib/lean` and the
native C interface in `toolchain/include/lean`. It uses Python 3 to extract
declarations and layouts from the pinned ABI inventory, checking the inventory
and both Rust contracts first. The inline operations in `lean.h` use Marrow.
The installer links `build/marrow.c` through the staged driver before building
the Lean sources. The last command above runs the program, which checks large
natural numbers, single and counted retains (`lean_inc_n` and
`lean_inc_ref_n`), balanced releases and a string with an embedded NUL.
The default source-only installation skips these steps.

The installed `leanc` finds the headers and archive relative to its executable
or an explicit `LEAN_SYSROOT`. For a self-contained library rooted at `Lib`,
run these commands in the package directory with `toolchain/bin` on `PATH`.
The C client supplies `main` and calls the module initializer.

```bash
lake build
leanc -O2 -c .lake/build/ir/Lib.c -o Lib.o
leanc -O2 main.c Lib.o -o demo
./demo
```

Include every imported module's C object on the link line. The installed
header covers the emitted subset, including object projections, constructor
allocation and field stores, string literals and borrowed binary natural number operations.
An import such as `Init.Notation` still requires a compiled initializer
that the source-built prefix does not provide.

### Inspect the installed source modules

The builder requests the `:ir` target for each of the ten modules built
against the source-built Prelude. Each installs `.ir` and `.ir.sig` beside
the three logical files. Prelude itself has no standalone IR file. Its
logical files carry compiler information for downstream builds, including
the numeric instance `instOfNatNat`. After erasure its one-field constructor
returns the original natural number. The compiler exports that identity in
the monomorphic phase and records the borrowed argument and boxed adapter.
This lets a downstream compiler eliminate the dictionary when compiling
a natural number literal. The source declaration keeps its dependent type.
For a closed value that lowers to a single immediate natural number, the
native IR returns the tagged value directly under the source name. Larger
numbers retain the separate value producer and its ownership adapter.

The same lowering handles other definitions of the form
`fun n : Nat => D.mk Nat n n` when the checked constructor layout reduces
to that field. Only definitions exposed in the checked public interface
receive an inline body. A changed field expression or an executable replacement
does not qualify. Requesting `+Init.Prelude:ir` still stops at the computed fields
of `Lean.Name`.

### Export and consume optional values

With the installed prefix on `PATH`, start in a fresh directory. This
example uses only the source-built library in that prefix.

```bash
cat > lakefile.toml <<'EOF'
name = "capsule"
[[lean_lib]]
name = "Client"
EOF
cat > Client.lean <<'EOF'
module
prelude
public import Init.Data.Cast
public import Init.Data.Option.Coe
public section

def answer : Nat := @Nat.cast Nat instNatCastNat 42
def wrapped : Option Nat := @Coe.coe Nat (Option Nat) (@optionCoe Nat) answer
theorem answer_ok : Eq wrapped (@Option.some Nat 42) := Eq.refl (@Option.some Nat 42)
EOF
lake --json build +Client:ir
fln ir inspect --json --declarations .lake/build/lib/lean/Client.ir
```

The IR exports both `answer` and `wrapped`. The checked theorem stays in
the logical module. A downstream module can import `Client` and use
`answer_ok` directly. A second identical Lake build reuses the module.

The compiler accepts uniform sums with an initial nullary constructor,
at least one constructor with fields, and a fixed representation across
instantiations. Each field must be a type parameter or a direct recursive
occurrence. Source signatures can instantiate the parameters with `Nat`,
`String` or `Bool`. Generic fields occupy object slots, including a Boolean
in `Option Bool`. A user-defined sum of this shape also exports its generated
constructor index and eliminators. Nested parameter applications, proof
fields and mixed fixed-width fields remain outside this executable profile.

`Init.MethodSpecsSimp` and `Init.Data.OfScientific.Basic` have empty function
inventories. Use `fln ir inspect --json FILE.ir` to count functions in each
module. The release-policy check in `build/checked.json` checks logical
declarations. The Lake tests exercise coercions, option construction and
natural number casts under fresh names and withhold IR as a control.

For compiled macro imports, run `bash scripts/extract/census_materialize.sh`
before building the prefix. The builder installs `contracts/builtin_partition.tsv`
under `share/franken_lean` and checks the copy against the digest in
`contracts/EXTERN_BUILTIN_ENVIRONMENT.txt`. A mismatched file stops the build.
If the file is absent, the builder warns that compiled macro imports need it.
To test a compiled macro, run the client in a separate directory with the
producer's build output on `LEAN_PATH`. A nearby producer source file can
otherwise satisfy the import without exercising the compiled macro.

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

### Source commands and reuse

An explicit artifact build can contain queries such as `#check` alongside
declarations. Lake runs the checked command stream in dependency order.
For example, append `#check Prop` to the `Proofs.lean` example above and run
`lake build +Proofs:olean`. Look for `Prop : Type` before the build summary.
With `--json`, the corresponding module row carries the text in
`commandOutput`. A successful `lake query` still prints only its requested
results. A failed command or message guard stops publication of the entire
build, including artifacts of earlier targets.

Source records cannot replay command output or validate a guard. Lake
rechecks a target's source closure when it contains these commands. Adjacent
overlapping command targets with the same ordered external imports can share
one execution. Each module still sees only its own imports. The JSON report
uses `disabled-source-commands` for this path and `partial-source-commands`
when another target also uses source records. Imported macro execution
retains its own `disabled-imported-macros` status. Checked external import
records remain separate. Editor metadata for a command closure is unsupported.

Ordinary declaration builds reuse source modules by content under the same
posture (bead `franken_lean-z8j.1.1`). Under `reuse-verified`, a successful
build stores eligible modules in the record directory's `source-modules/`.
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

When several targets in one session share a checked dependency, Lake can
reuse its logical file bytes, including the fresh encoding that verified a
persisted record. The cache holds up to 64 MiB per generation. The compiler
input must be the same in-memory snapshot. Each request charges the public,
server and private regions against its remaining byte and object limits.
Changing a source or a dependency invalidates the snapshot. A failed or
cancelled build leaves the previous generation intact.

Re-admission does not show that the recorded declarations are the ones the
source elaborates to. Like an import record, a module record is only as
trustworthy as the store it sits in. Re-admission also still needs the module's
imported environment, so a module under the implicit `Init` pays for the reused
`Init` closure even when nothing changed. `--import-posture recheck` elaborates
every module and reads and writes no record.

### Rebuild on demand in one Lake process

`lake build --watch=stdin` builds immediately. Press Enter after a save to
request another build with the same targets and options. End input to exit
with the last build's status. A caller can send LF or CRLF. Other input
ends the session with an error. The caller decides when to rebuild, so
Lake does no filesystem polling between requests.

For example, run this from the Proofs package above. The initial build
and the two blank lines produce three JSON results.

```sh
printf '\n\n' | lake --json build --watch=stdin +Proofs:olean
```

In this mode `--json` writes one `fln.lake-build/2` result per build to
stdout, including build errors. Wait for a result before editing inputs
for the next request. A source error keeps the process available for a
correction. The normal one-shot command still writes errors to stderr.

Each request reloads configuration, resolves the graph, reads sources and
checks the output set. Under `reuse-verified`, Lake retains at most one
ordinary declaration context. Reuse requires the same ordered import roots
and a matching digest over the newly read external object parts, including
server and private data. Source and dependency identities still control
each local check. When automatic discovery finds only builtin registrations,
Lake can reuse that determination for the identical import closure. It
reads and verifies the installed census again on every such hit.
The first request still pays for admission or record
verification. A failed build drops the context. Source commands and
imported macro execution take their usual fresh paths. Use
`--import-posture recheck` to disable reuse across requests.

A context hit adds `"reused_build_context":true`. The `imports` list
reports only fresh admission or record work for this request.
`module_checks_reused` includes local checks reused in memory and
`modules_cached` counts re-admissions from disk. Reuse saves checking
work but still goes through artifact generation and publication.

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

Executable drivers run source without emitting a native executable or build
snapshot. They inherit the caller's environment and working directory as
`lake exe` does. Script drivers and builtin environment linting remain
unsupported.

For `lake test`, a driver can also name a declared library. With
`testDriver = "Proofs"`, the command builds the root package's `Proofs`
library. With `testDriver = "tools/Proofs"`, it builds the library in the
selected dependency. It uses the same checked `leanArts` path, manifest,
artifact transaction and snapshot as a named build. The test succeeds
when the build succeeds. Library drivers take no configured or command-line
arguments. They are unavailable to `lake lint`.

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
per invocation and 128 name components. The default source budget allows
256 modules.

`lake build` builds the libraries named by `defaultTargets`. Use
`lake build Hello` or `lake build Hello:leanArts` to select a declared library.
The build selects its configured roots or globs, then follows their imports
across local packages. A root named `Hello` needs a `Hello.lean` file even if
the `Hello/` directory exists. Directory selections are sorted for compilation.

For example, with the full `Init` library data on the search path, the following
commands build the generated package and check its default target again.

```sh
lake new hello lib
cd hello
lake build
lake --json build Hello
```

To compile one module and its imports, use `lake build +Hello`,
`lake build +Hello:leanArts` or `lake build +Hello:c`. A source path such
as `Hello.lean:c` also selects the module. All three facets build the
complete family. The C facet selects the generated source for linking.

Many ordinary modules cannot be built this way yet: C is generated only for modules
without runtime declarations and with selected literal constants, and the editor
data (`.ilean`) of some field notation is refused. The build then exits with 5 and
publishes nothing. For the checked `.olean` files alone use

```sh
lake build --fln-lean-only Hello
```

Here `leanArts`, whether named or implied by a default target, means the `.olean`
files of each module. FrankenLean and the pinned toolchain both import them, for
statements, proofs, definitions and instances. They hold no compiled code, so in
the pinned toolchain a file that imports them cannot run their definitions with
`#eval` and cannot be compiled to C. FrankenLean compiles such definitions again.
A module that declares a `notation` is still refused (exit 3): its syntax cannot
be written to an `.olean` file yet. Any other facet you name keeps its meaning.

Each module in the local closure has `.olean` and `.ilean` files under
`lib/lean` and `.c` and `.setup.json` files under `ir`, relative to the
owning package's build directory. Files beginning with `module` also have
`.olean.server`, `.olean.private`, `.ir.sig` and `.ir` files. The setup
lists visible local dependencies. A normal import sees the public and
server objects and both IR files. An `import all` edge also selects the
private object. The C initializer calls direct imports in source order.
Each object, IR file, editor file and C file has a Lake-format `.hash`
companion. Each module also has a `.trace` with a native dependency hash
covering the emitter version, source, setup and checked environment. The
native record store controls reuse. A trace confers no admission authority.

`lake build +Proofs:lean` checks the source file exists. A bare build with
no configured default targets succeeds with a warning unless `--allow-empty`
is supplied. Neither operation compiles modules or replaces the last checked
build snapshot.

`lake query` builds the same checked module facets as `lake build` and prints
their actual output paths. For example:

```sh
lake query +Proofs:olean
lake query --json @dependency/+Support:olean +Proofs:olean
lake query --json +Proofs:c
```

Results follow the requested target order, including duplicate requests.
`--json` (or `-J`) emits one JSON string per path, and `--text` selects
plain paths. An aggregate module query (`+Proofs` or `+Proofs:leanArts`)
returns JSON `null` or a blank text line. The last format option takes effect. Package-qualified selections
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

After re-admitting an ordinary source module, a one-shot `reuse-verified` build
can reuse a complete editor observation from the per-user `source-ilean/`
record directory. The executable, checking limits, imports, checked result
and every source byte in the module's dependency closure must match.
Lake checks the record's checksum, module name and canonical encoding.
The checksum detects damage, but a writer with access to the store can
forge metadata. Editor records and build outputs confer no admission authority.
Missing, invalid or oversized records (over 4 MiB of metadata or 524,288 JSON
values) trigger fresh source observation. Watch mode and
`--import-posture recheck` bypass disk editor records. Source commands and imported macro
execution still cannot produce this facet.

Supported forms include the native declaration, binder, application, lambda,
and let paths, plus proof scripts using `exact`, `apply`, `refine`, `intro`,
`intros`, and `assumption`, with `first` and `try` alternatives. Nested proofs
and indented, parenthesized, or braced tactic sequences retain the resolved
global references from their checked terms. Failed alternatives preserve their
observed references and resource charges; unvisited branches and local
hypotheses add no references.

For ordinary structures with named fields, the record owns the definition
sites of its fields and any explicitly named constructor. The implicit
`.mk` has no definition site. Its uses still refer to the checked declaring
module. Field types resolve in the record's binder scope. Inheritance, field
defaults and deriving clauses remain outside this metadata path.

Single inductives can have parameters and constructor fields. Field types
refer to their resolved globals, including the family itself for recursive
fields. A flat constructor match such as `match x with | .none => 0 | .some n => n`
records the written constructor heads, including their dots, under the enclosing
declaration. The bound `n` stays local. Use `lean -o File.olean -i File.ilean File.lean`
or request both `+File:ir` and `+File:ilean` from Lake. Nested patterns and
unresolved heads, other tactic controls, tactic-selected lemmas,
imported macro execution and unsupported reference forms refuse the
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
Mixed `:ir` and `:olean` targets are supported. An admission-only target outside
an executable target's dependency closure does not acquire an IR requirement.

#### Compile notation and a dependent function from source

From the repository root, set `FLN_BIN` to the absolute path of the installed
FrankenLean bin directory. The following Bash example builds three unchanged
modules in a fresh package and runs a separate client. It copies only the
installed native Prelude into the import directory so that the installed
copies of Coe, Notation and LetFun cannot satisfy the build. To compare with
the reference fixture, repeat in a fresh directory and use the three
`crates/fln-conformance/fixtures/tag_attributes/prelude.olean*` files instead.

```bash
set -eu
repo=$PWD
mkdir notation-build
cd notation-build
mkdir -p inputs/Init Init client
for part in olean olean.server olean.private; do
    cp "$FLN_BIN/../lib/lean/Init/Prelude.$part" \
        "inputs/Init/Prelude.$part"
done
cp "$repo/vendor/lean4-src/src/Init/"{Coe,Notation,LetFun}.lean Init/
cat > lakefile.toml <<'EOF'
name = "foundation"
[[lean_lib]]
name = "Selected"
roots = ["Init.Coe", "Init.Notation", "Init.LetFun"]
EOF
LEAN_PATH="$PWD/inputs" "$FLN_BIN/lake" --json build +Init.LetFun:ir
cp -R .lake/build/lib/lean imports
cp inputs/Init/Prelude.olean* imports/Init/
"$FLN_BIN/fln" check-olean --json --policy release imports
export LEAN_PATH="$PWD/imports"
cd client
cat > Main.lean <<'EOF'
prelude
import Init.Notation
import Init.LetFun

theorem pipe_ok : Eq ((41 : Nat) |> Nat.succ) 42 := rfl
def answer : Nat := Nat.succ $ (41 : Nat)
EOF
"$FLN_BIN/lean" Main.lean
"$FLN_BIN/fln" run --emit-flbc answer.flbc --emit-sidecar answer.meta Main.lean
LEAN_PATH='' "$FLN_BIN/fln" flbc run --json --sidecar answer.meta answer.flbc
```

Each of the three local modules should have five files, including `.ir` and
`.ir.sig`. The replay should return 42. The checker verifies the logical
family. Runtime tests use fresh declaration names so a builtin in the
reference interpreter cannot mask missing code. Supported conversions
include unboxing and rewrapping typed syntax, singleton lists with checked
layouts, and direct application of a dependent callback to its argument.
This does not establish equivalence of all private helper names or layouts.

#### Other supported declarations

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
the vetted explicit Nat operations and `String.append`. The standard Nat
instances for `+`, `-` and `*` can also use those operations when the compiler
verifies the closed dictionary and its selected native implementation.
Other imported dictionaries can require unsupported runtime layouts.
Source-body analysis also conservatively refuses some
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

When an imported module defines a public opaque extern that takes a type
and a value of that type and returns `Nat`, the logical module can carry
its compiler interface even if the whole module cannot produce IR. This
lets a downstream compiler generate constructor indices using the Prelude's
`getObjTagNat`. The type slot is erased. The value is boxed. Borrowing and
the result representation come from the checked declaration and its
attributes at compilation time. Exporting a signature grants no permission
to call an arbitrary foreign function.

This remains a bounded compiler facet. Unsupported unsafe bodies, partial
exports, source carriers and cyclic control flow are refused. Native object-code
generation, linking, and executable build facets remain unavailable.

The JSON report uses `fln.lake-build/2` and lists every emitted path.
Library builds report `leanArts`. Explicit module builds report the requested
facet, giving precedence to `ir`, `ir.sig` and then `ilean` for mixed requests.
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

By default, `lake build`, `lake query` and `fln build explain` allow 1 MiB of
local source and 256 source modules. For a larger library, set both limits
explicitly on each invocation that needs them. For example,

```sh
lake query --max-bytes 33554432 --max-modules 1024 +Lib:transImports
lake build --max-bytes 33554432 --max-modules 1024 +Lib:olean
fln build explain --max-bytes 33554432 --max-modules 1024
```

Both options take positive decimal integers, up to 67,108,864 bytes and
4,096 modules. A mixed query counts each shared source once. Each
`--watch=stdin` generation gets a fresh budget. A snapshot cannot grant a
larger budget to a later invocation. Exceeding a source limit returns exit
code 3 with a non-authoritative resource result before publication.

For an entry file with local imports, `fln check-source --max-bytes 33554432
--max-modules 1024 Lib.lean` checks that source closure without building
artifacts. The count includes the entry file. This command retains its
existing byte-limit syntax.

Separate limits still apply to configuration (64 KiB), build targets (256),
import rows (4,096), emitted artifacts (64 MiB) and checker work. Raising
the source budget does not change which Lean constructs the compiler supports.

Library builds require complete artifacts. The C emitter accepts modules
with no runtime declarations, nullary string and small natural number literals,
their retained exports, and checked argument projections. The following
self-contained `Lib.lean` also builds and links with the installed Marrow runtime.

```lean
prelude
inductive Token where
  | atom
  | more (tail : Token)
  | pair (left right : Token)
def leaf : Token := Token.atom
def wrap (x : Token) : Token := Token.more x
def twin (x : Token) : Token := Token.pair (Token.more x) (Token.more x)
def pooled : Token := Token.more Token.atom
def deep : Token := Token.more (Token.more Token.atom)
def reuse (x : Token) : Token := Token.pair x pooled
```

Here `leaf` is an immediate tag. Both functions consume their input. The
compiler allocates the shared child of `twin` once and retains it for the
second field. This path requires a checked monomorphic layout with object
fields, all parameters used and no packed scalar payload.

For closed constructor trees over immediate tags, the C backend reserves
static storage for each distinct node. It uses the same flexible array
initializer extension as Lean's C backend on GCC and Clang. The module
initializer fills the fields in dependency order using the runtime's
tag representation. The nodes have persistent reference counts.
Call the module initializer before reading any exports. In this example
`deep` and the second field of `reuse x` share the object exported by
`pooled`. A repeated module initialization leaves its address unchanged.
The compiler also handles one private nullary producer used by a checked
constructor body. More general initialization actions remain unsupported.
For equal subtrees in separate definitions, helper names can differ from
the pin. The native compiler chooses an owner deterministically even when
the cache supplies declarations in a different order.

The emitter also accepts straight-line expressions of pure binary `Nat` primitives that borrow both
operands and return an owned result. For example, the following declarations
work in a library module with `prelude` and `import Init.Prelude`.

```lean
def triple (n : Nat) : Nat := Nat.add (Nat.add n n) n
def affine (x y z : Nat) : Nat := Nat.add (Nat.mul x y) z
def shared (x y : Nat) : Nat := let s := Nat.add x y; Nat.add (Nat.add s s) s
```

With `import Init.Notation`, the same examples can use ordinary operators.

```lean
def triple (n : Nat) : Nat := n + n + n
def affine (x y z : Nat) : Nat := x * y + z
def shared (x y : Nat) : Nat := let s := x + y; s + s + s
```

The compiler shares identical pure calls and immediate literals. Each heap
temporary is released after its last use. The boxed entry also releases its
owned inputs. Ordinary `let` bindings are supported in editor metadata.
The source compiler still needs to establish which parameters survive
specialization. Some expressions, such as `Nat.mul x 0`, stop at this step.
For small fieldless enums, functions returning one of their byte arguments
export direct and boxed entry points. The example below needs no imports.

```lean
module
prelude
public inductive Token where
  | left
  | right
@[expose] public def chooseSecond (_x y : Token) : Token := y
```

The C file for a `module` source exports separate runtime and meta
initializers. Both call the runtime entry points of their respective
direct imports. The combined initializer initializes direct dependencies
and then both local phases. Call the combined entry before using exports.
The generated IR and C come from the same checked compilation.

Unsupported functions, local meta initialization, initialization actions and unknown external
initializer packages stop the build before publication. An explicit module
rebuild also refreshes an existing library artifact family. The publisher
leaves byte-identical files untouched, including their modification times.
Verified record hits still require import loading, metadata work and encoding.

Executable build facets and native linking, dependency fetching, custom compiler
options, Lake configuration outside the slice above, and native
extension metadata without a pinned export encoding remain unsupported.
Unsupported TOML build settings are rejected rather than silently ignored.
These boundaries are not full Lake compatibility, fresh-artifact byte identity
with the Reference, or a claim that the Lake convergence bead is complete.

Every successful build generates a snapshot, `buildDir/fln-build.snapshot`, in the
invoking package (bead `franken_lean-z8j.1.2`). Schema
`fln.lake-build-snapshot/6` records the path and exact content hash of every
selected TOML configuration. Schema `/7` adds hashes for the C file, setup,
three hash companions and trace when library outputs are present.
For every module the snapshot records the source path and
content hash, the ordered imports, the output family paths and content hashes,
the record key and the decision. It also records the content hash of every
external `.olean` in the closure, with that module's imports. Paths within the
invoking package are relative; sibling package paths are absolute. The report
says `"snapshot":"written"`, or
`"failed"` with `snapshot_reason`; a failed write does not fail a published
build. A failed build leaves the last successful snapshot in place.

Only the record store decides module reuse. After publishing the outputs,
Lake serializes a fresh snapshot. On Unix, if the existing file has a single
link and matches the new bytes exactly, Lake can sync the file and its
directory without replacing it. This preserves the timestamp on repeated
builds. A change from elaboration to re-admission changes the snapshot and
still requires an atomic replacement.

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
