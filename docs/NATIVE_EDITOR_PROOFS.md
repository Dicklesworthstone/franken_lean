# Native editor proof checking and module reuse

`fln serve-lsp` and `lean --server` check supported declarations and proofs through
the native source-library checker. Namespaces, records, inductives, instances,
coercions and registered simp rules use the same admission path as `fln check-source`.
Every newly admitted declaration crosses K1 and the independent checker. The
server does not manufacture axioms or invoke the Reference toolchain.

## Editor source authority

On each accepted open, change or save, the checker receives a borrowed view of
all open documents from the dispatcher's existing versioned session. An open
import uses its latest accepted unsaved text, not the saved file. Open documents
whose source is invalid or unavailable block the import with a nonauthoritative
outcome; the checker must not fall back to disk. Closing an imported document
makes its disk source eligible again on the importer's next check.

A local `file:` entry resolves `import A.B` as `A/B.lean` beneath its own directory.
The entry and final imported files can be unsaved and not yet exist on disk;
parent directories must exist. Closed imports are read afresh as bounded snapshots
on every check. Quoted structural names, percent-escaped file URIs and Unicode
source positions retain their identities. Path traversal components, symlinked
imports and ambiguous open URI aliases are refused. Import-free and untitled
documents require no filesystem resolution. Resolution is not a race-proof
filesystem sandbox.

An import with no open buffer and no source file beneath the entry's directory
is an `.olean` import, resolved exactly as `fln check-source` resolves it: on
`LEAN_PATH`, else the pinned toolchain's `lib/lean` (bead `fln-uyuz`). The world
is obtained under the `reuse-verified` posture, with no explicit `Init` added,
as for `check-source`:
- An earlier admission of the identical bytes by the same admission authority
  (the kernel, checker and decoder crates this binary was built from) has a
  record. The record is read back and the closure rebuilt and re-proved by
  logical root.
- Otherwise both checkers admit the closure and the admission is recorded.

Every check reads the closure's bytes afresh. The worker keeps the world's
session only while those bytes are identical, and holds at most one `.olean`
world at a time, beside the seed session for import-free documents. A rebuilt
or replaced `.olean` is obtained again on the next check; a damaged one is
refused, never answered from the previous world. `.olean` files are not
watched, so the change takes effect at the importer's next check.

Where an `.olean` import's source file would live is part of the importer's
dependency set. Creating or opening that file turns the import into a source
import and rechecks the importer. `$/frankenLean/sourceCheck` reports:
- `importWorld`: `obtained` by this check, or `retained` from an earlier one;
- `imports[]`: the posture fields of the admission that produced the world
  (`trust`, `admission`, `closureKey`, `record`, `recordWrite`). `imports` is
  empty when the document has no `.olean` import.

Accepted dependency opens, changes and saves, rejected edits that invalidate
source, and closes now automatically recheck affected open importers before
the next request is processed. Transitive consumers are selected from the
resolver's complete source closure and checked once in deterministic URI
order. Incomplete resolution and dependency-retention pressure fall back to
conservative rechecking, never silently missing an edge. The dependency
index retains at most 16,384 paths and 4 MiB of path bytes, in addition to
session-bounded document identities; these are not allocator RSS limits.
Old diagnostic frontiers are replaced even when the importer version has
not changed. Unavailable importer text produces a nonanswer, not disk fallback.
Legacy callback APIs keep their original single-document behavior; embedders
opt into `serve_workspace` with a typed `WorkspaceChecker`.
Closed-file changes are handled through `workspace/didChangeWatchedFiles`.
When the client advertises dynamic registration, the server requests one
`**/*.lean` watcher for create/change/delete events after initialization.
A declined registration leaves ordinary editor checking available. Clients
with preconfigured watchers may also send notifications without registration.
Notification batches are structurally validated and bounded to 4,096 events
and 1 MiB before any rechecking; repeated URIs are coalesced. File and folder
observations trigger dependency rechecks, not document text/version changes.
Actual bounded disk snapshots and current open buffers remain the authority.
No filesystem polling, external watcher process or source writes are added.
Cursor goal inspection, semantic hover/completion/definition and Lean RPC
sessions remain separate work.
An error in a dependency is reported on the importing document
with the module and original dependency offset in the error text; it is not a
claim of dependency-local editor range projection.

## Reusing checked modules

The server uses one long-lived native worker with an explicitly calibrated stack.
Its source seed, options and checking limits are fixed. `SourceModuleSession`,
also available to embedders from `fln::source_check::modules`, retains immutable
successful module snapshots. Cache hits require exact source bytes and private
identities of all checked imports. Changed source invalidates that module and its
transitive consumers; unrelated siblings remain reusable. Cache hits reuse a
previously checked environment, not caller-authored or deserialized proof claims.

A failed graph or cancellation does not update the cache or return its old success
as the new answer. Cached modules still count toward aggregate command limits,
and reserve their original module-work and metadata-byte charges. Retention has
separate module and source-byte bounds; these are not allocator RSS measurements.
Only the current successful closure is retained. Dependency identity stamps own
no engine worlds, so eviction does not keep old environments alive transitively.

This is process-local. Imported files are kept by module. Of an open document the
server also keeps what each command found when its turn came, for up to eight
documents: a check after an edit begins with the first command that is no longer
what it was, and what was shown of the commands before it still holds. The commands
after an edit are checked again even where the edit does not concern them. There is
no durable Ledger/CAS cache, and closing the server releases all of this. The
optional-to-consume FrankenLean-specific `$/frankenLean/sourceCheck` notification
reports actual reused/elaborated module counts, actual declaration replays, and
whether the document was `executed`; it is not a Reference protocol method or a
proof certificate.

## Execution and nonanswers

An open document is run as `lean` runs a file, and the same messages are shown: the
output of `#eval`, `#check` and `#print`, warnings, and errors, each at its command.
An `#eval` runs on Golem with an empty standard input. A document whose imports
declare macros that have to run is checked by the older path, which runs no `#eval`
and says `executed:false`.

A command that FrankenLean has no answer for gets a warning that says so, never an
error, and the commands after it are checked all the same. Where the whole check
stops, a warning at that place says that the rest has not been checked. The texts and
positions of some errors, among them type mismatches and unsolved goals, are not
the Reference's yet, and the end of a message's range is the end of the first token.

The aggregate source limit is 1 MiB, with 256 modules and 4,096 import rows.
Resource exhaustion, invalidated imported buffers and worker failures remain
inconclusive/internal-fault outcomes, not successful proofs or user type errors.
Existing incremental UTF-16 text synchronization and diagnostic wait/version
handling remain in the dispatcher.

## Focused verification

```sh
cargo test --locked -p fln --test source_module_session --test source_module_check
cargo test --locked -p fln-server
cargo test --locked -p fln-cli --test lsp_proof_modules --test lsp_stdio_e2e
cargo check --locked --workspace --all-targets
```
