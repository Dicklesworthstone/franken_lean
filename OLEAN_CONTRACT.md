# OLEAN_CONTRACT.md — the `.olean`/`.ilean` format at the pin

> **@generated** by `scripts/extract/gen_olean_contract.py` (Rule D5/D9, plan Appendix B). DO NOT EDIT.
> Format constants are derived, never remembered; regenerate with the script.
>
> pin: `leanprover/lean4` `v4.36.0` commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
> — tag and commit are **established here**: cross-checked against the pinned
>   Reference binary's `lean --version` and against every pinned `.olean`
>   artifact's `lean_version` and `githash` fields.
> — tree `0110413ada2cdec045b398b219cf2916dbcb8831` is transcribed from `SUITE.lock` and is now
>   **established at the producer**: every run, before anything is
>   rendered, invokes the one predicate in this repository that establishes
>   it — `scripts/evidence.py vendor-binding`, the same one
>   `scripts/verify_vendor_tree.sh` runs lane-side — which recomputes the
>   staged `vendor/lean4-src` tree and refuses unless it equals the pinned
>   tree. The extractor calls that predicate rather than reimplementing
>   tree hashing, so no second copy of it exists.
> — the **outcome is typed on stderr and is deliberately NOT rendered
>   here**, in three states: `established`; `inconclusive`, where the
>   repository `.git` is absent or is not a directory so the predicate
>   cannot run at all — an FL-INV-07 environment fault, never a verdict
>   about the tree and never a silent pass; and a hard failure, which *is*
>   a verdict and stops extraction. These bytes do not vary with that
>   outcome on purpose: a cold root built by `git archive` has no `.git`,
>   so an artifact that varied would report `--check` DRIFT for the
>   ENVIRONMENT rather than for the contract. The artifact states the rule;
>   the run states the result.
> — so what remains UNESTABLISHED here is narrow and named: a run whose
>   establishment came back `inconclusive` renders these same bytes, and
>   only its stderr says so. Bead
>   `franken_lean-contract-pin-tree-producer-side-f8zo`.
> — what IS bound here is *content*: a sha256 is recorded below for **every**
>   vendored source this extractor reads, and that set is DERIVED from the
>   extractor's own path constants rather than listed, so it cannot fall
>   behind the reads. A change to any of them is caught; a staged tree
>   differing from the pin in a file this extractor does not read is not.
> inventory: `contracts/olean_inventory.json` sha256 `22c3be8bb34f9620f42431869b290a4f492c8e0c4ace0eef7e1bc69d24a2ad00`
> rust: `crates/fln-olean/src/format.rs` (rendered from the same inventory)
>
> sources:
> - `vendor/lean4-src/src/runtime/compact.cpp` (688 lines, sha256 `d2243af4a8d6d774d47cdf781cb15de56e257111b9c84dcd028110c601e75bae`)
> - `vendor/lean4-src/src/runtime/compact.h` (148 lines, sha256 `01dd04a27a3761c3855e2a271c1267c1b1c2e87948c293800c8a33edf8097a2e`)
> - `vendor/lean4-src/src/Lean/CompactedRegion.lean` (111 lines, sha256 `56ef2a63c2394faefe590b58a5e3bd239589ddb6657a8523e5b0385800043f94`)
> - `vendor/lean4-src/src/Lean/Environment.lean` (3280 lines, sha256 `e7b97a029388b84c3f69c58e8df9e30064415e34a863781e1843e8c6c15e0e8f`)
> - `vendor/lean4-src/src/Lean/Elab/Frontend.lean` (420 lines, sha256 `623d22758bdda950ad706bda028c482356b909af9b462a398bcc195707399a56`)
> - `vendor/lean4-src/src/Lean/Data/Lsp/Internal.lean` (426 lines, sha256 `ebcd1850babf4c78f50d03f76d7d1b15b0bd1f3506a8fb8b29db39682a53f6c2`)
> - `vendor/lean4-src/src/library/module.cpp` (648 lines, sha256 `9b85a9a7610e73f240282fe288ad81c8b160fc975caa80bd5b13ddacdd6012a8`)
> - `vendor/lean4-src/src/Lean/Server/References.lean` (860 lines, sha256 `dd50dee7b2e8443e1a435eaa3f2eb41335aee41ad45b47c98f9a409cd2d0bbc1`)
> - `vendor/lean4-src/src/Lean/Setup.lean` (219 lines, sha256 `eff05a30636e084ecf7c52e4019a1f5497d48b5b023b73f0e979abde91d419a5`)

## 1. The fixed header

Magic `"olean"`; fixed size **88 bytes** on LP64
(`size_t` = 8; offsets computed under that law and verified
against the pin's packing `static_assert`). Struct at `vendor/lean4-src/src/library/module.cpp:107`.

| offset | size | field | C type | provenance |
|---|---|---|---|---|
| 0 | 5 | `marker` | `char[5]` | `vendor/lean4-src/src/library/module.cpp:109` |
| 5 | 1 | `version` | `uint8_t` | `vendor/lean4-src/src/library/module.cpp:113` |
| 6 | 1 | `flags` | `uint8_t` | `vendor/lean4-src/src/library/module.cpp:117` |
| 7 | 33 | `lean_version` | `char[33]` | `vendor/lean4-src/src/library/module.cpp:127` |
| 40 | 40 | `githash` | `char[40]` | `vendor/lean4-src/src/library/module.cpp:130` |
| 80 | 8 | `base_addr` | `size_t` | `vendor/lean4-src/src/library/module.cpp:132` |
| 88 | flexible | `data` | `size_t[]` | `vendor/lean4-src/src/library/module.cpp:141` |

Accepted versions: **2, 3**
(`vendor/lean4-src/src/library/module.cpp:490`). v2 is the default format:
compacted data begins immediately at the end of the fixed header. v3
(`CompactedRegion.save (allowClosures := true)`) appends length-prefixed
sections after the header: `size_t data_size`, the compacted data, a
`uint32 num_closure_offsets` + `uint64` array of data-relative closure
`m_fun` offsets, and a `uint32 num_libs` relocation table of
`(size_t base_addr, uint32 id_len, char id[id_len])` rows (documented in the
header comment block itself). `flags` bit 0 records whether persisted bignums
use the GMP encoding; bits 1–7 are reserved.

Region payload and base address are aligned to **65536**
bytes (`vendor/lean4-src/src/library/module.cpp:273`). The file is mmapped at
`base_addr` when possible; every interior pointer was rewritten at save time to
`buffer_offset + base_addr`, so the mmap fast path needs no fixup at all, and
the fallback walk relocates pointer-by-pointer.

## 2. The compacted object graph

There is no field-by-field serializer: the Lean object graph **is** the wire
format. The compactor copies objects into a contiguous buffer (8-byte aligned,
zero-initialized), dedups by pointer identity and structural sharing, stores
the root as the first word of the data region, and rejects external objects.
Mechanically-found anchors into the pinned implementation:

| anchor | role |
|---|---|
| `vendor/lean4-src/src/library/module.cpp:273` (`const size_t ALIGN = `) | region payload/base alignment |
| `vendor/lean4-src/src/runtime/compact.cpp:279` (`object_offset object_compactor::insert_string`) | string layout: header + inline UTF-8, no interior pointers |
| `vendor/lean4-src/src/runtime/compact.cpp:390` (`object_offset object_compactor::insert_mpz`) | bignum layout: limbs copied after the mpz object; one interior pointer rewritten |
| `vendor/lean4-src/src/runtime/compact.cpp:357` (`object_offset object_compactor::insert_closure`) | closure layout (v3 only): m_fun offsets recorded for the trailer relocation table |
| `vendor/lean4-src/src/runtime/compact.cpp:518` (`object * region_reader::fix_object_ptr`) | load-side pointer fixup: address mapped back to buffer by base-address search |
| `vendor/lean4-src/src/runtime/compact.cpp:615` (`object * region_reader::read()`) | load walk: mmap-at-base fast path, else sequential object walk with fixups |
| `vendor/lean4-src/src/runtime/compact.h:40` (`class LEAN_EXPORT object_compactor {`) | save-side compactor state |
| `vendor/lean4-src/src/runtime/compact.h:106` (`class LEAN_EXPORT region_reader {`) | load-side reader state |

## 3. Lean-side module structures

### `structure ModuleData` — `vendor/lean4-src/src/Lean/Environment.lean:109`

| # | field | type | default | line |
|---|---|---|---|---|
| 0 | `isModule` | `Bool` | — | 111 |
| 1 | `imports` | `Array Import` | — | 112 |
| 2 | `constNames` | `Array Name` | — | 119 |
| 3 | `constants` | `Array ConstantInfo` | — | 120 |
| 4 | `extraConstNames` | `Array Name` | — | 126 |
| 5 | `entries` | `Array (Name × Array EnvExtensionEntry)` | — | 127 |

### `structure Import` — `vendor/lean4-src/src/Lean/Setup.lean:25`

| # | field | type | default | line |
|---|---|---|---|---|
| 0 | `module` | `Name` | — | 26 |
| 1 | `importAll` | `Bool` | `false` | 28 |
| 2 | `isExported` | `Bool` | `true` | 30 |
| 3 | `isMeta` | `Bool` | `false` | 32 |

### `structure Ilean` — `vendor/lean4-src/src/Lean/Server/References.lean:206`

| # | field | type | default | line |
|---|---|---|---|---|
| 0 | `version` | `Nat` | `5` | 208 |
| 1 | `module` | `Name` | — | 210 |
| 2 | `directImports` | `Array Lsp.ImportInfo` | — | 212 |
| 3 | `references` | `Lsp.ModuleRefs` | — | 214 |
| 4 | `decls` | `Lsp.Decls` | — | 216 |

`.ilean` is a JSON document (`FromJson`/`ToJson`), format version
**5**. `EnvExtensionEntry` payloads are opaque by
construction — each extension defines its own encoding via `exportEntriesFn`;
Grimoire preserves unknown payloads losslessly and never guesses (bead
franken_lean-y24 consumes this contract).

