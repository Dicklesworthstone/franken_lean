# franken_lean

<div align="center">

[![License: MIT + Rider](https://img.shields.io/badge/License-MIT_+_OpenAI/Anthropic_Rider-blue.svg)](./LICENSE)
[![Rust Edition](https://img.shields.io/badge/Rust-2024_Edition-orange.svg)](https://doc.rust-lang.org/edition-guide/rust-2024/)
[![toolchain: pinned nightly](https://img.shields.io/badge/toolchain-pinned_nightly-purple.svg)](./SUITE.lock)
[![unsafe: forbidden*](https://img.shields.io/badge/unsafe-forbidden*-success.svg)](https://github.com/rust-secure-code/safety-dance/)
[![language: Lean 4 (drop--in)](https://img.shields.io/badge/language-Lean_4_drop--in-teal.svg)](https://github.com/leanprover/lean4)
[![kernel: ≤12 KLOC, dual engine](https://img.shields.io/badge/kernel-%E2%89%A412_KLOC_dual--engine-red.svg)](./COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md)
[![deps: closed universe](https://img.shields.io/badge/deps-closed_universe-black.svg)](./COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md)

**A ground-up, native-Rust reimplementation of the entire Lean 4 toolchain — parser, macro engine, elaborator, trusted kernel, metaprogram compiler and VM, runtime/ABI twin, build system, and language server — that is a drop-in replacement at the binary surfaces (`.olean`, the `lean_object` C ABI, the LSP wire dialect, the `lean`/`leanc`/`lake` CLIs) and deliberately better underneath: deterministic under parallelism, declaration-granular incremental, memory-shared, provenance-transparent, with a ≤ 12 KLOC dual-engine kernel that ships receipts.**

</div>

> **A note on tense (read this first).** This README is written in the **present tense, as if the entire design in [`COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md`](./COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md) is fully realized**: the 1.0 target state where every performance gate is green and every subsystem is live. This is a deliberate choice. It lets the document describe the *finished* system so it gets **trued-up in place as milestones land** (§22's gates G0→G6) rather than rewritten from scratch later. Where the plan itself stages something as genuinely future work or a frontier lane, the README says so plainly. Everything else below is the spec of the system this repository builds.

---

## TL;DR

**The problem.** Lean 4 is one of the most important software artifacts of the decade. Its *ideas* are superb: a small trusted kernel over a rich dependent type theory, an elaborator written in the language itself, hygienic user-extensible syntax all the way down, a metaprogramming model where `simp` and `grind` are just library code, and a 1.5-million-line mathematical corpus (mathlib: 115,000+ definitions, 232,000+ theorems) no other prover ecosystem can match. Its *substrate* is an accident of history: a C++ kernel and runtime nobody has verified, GMP under every literal, a vendored libuv, an external CaDiCaL binary behind `bv_decide`, a mandatory C compiler behind every executable, a bootstrap whose stage0 is megabytes of checked-in generated C, a pointer-dump object format, a process-per-file server that pays ~60 seconds and gigabytes of RSS to import mathlib *per worker*, file-granular invalidation that turns a one-line leaf edit into an afternoon, and an async elaboration mode documented to *change results depending on the schedule*. Both the mathematical community (the build treadmill) and the 2026 AI-for-math research program (per-branch import taxes, no cheap proof-state snapshots) are blocked on the substrate.

**The solution.** `franken_lean` replaces the substrate and keeps every idea. Native Rust end to end — no C++, no GMP, no libuv, no CaDiCaL, no stage0, no C compiler on the sovereign path — buildable by `cargo` from a cold checkout with no prior Lean in the universe. The upstream implementation never executes as a component: it is pinned inside the conformance apparatus as the **differential oracle** it deserves to be (the Oracle-Only Law). Mathlib's tactics run **unmodified** on our own VM against a natively-implemented `Lean.*` surface, and the Tribunal proves, symbol by symbol, that they cannot tell.

**Why `franken_lean`:**

| | `franken_lean` |
|---|---|
| Compatibility | Drop-in at six binary surfaces: source language, `.olean` (read *and* byte-compatible write), the `lean_object` C ABI (`lean.h` twin — existing native plugins load), `.ilean`/artifact chain, the `Lean.*` Meta API, and LSP + `$/lean/*` (vscode-lean4 connects unmodified). |
| Kernel | ≤ 12 KLOC `forbid(unsafe)` dual-engine checker (certified small-step + NbE accelerator, cross-checked), plus an independent in-repo checker and foreign witnesses. Disagreement halts; it never outvotes. |
| Receipts | Every checked declaration can emit a compressed proof certificate; attested checks append to a transparency log; `fln check-olean` re-checks all of mathlib in minutes on a kernel sharing no code with the thing it checks. |
| Determinism | Same input closure ⇒ same environment, same diagnostics, same artifacts, at any thread count — an invariant, tested at {1, 8, 32} threads on every commit **over the Prelude**; the corpus-scale comparison is a separate on-demand lane run at the pin (corpus matrix observations recorded: 1, latest observed 2026-12-12), so corpus schedule-independence is one observation rather than a measured invariant (beads `fln-8zsq`, `fln-corpus-thread-matrix-93te`). `--reproducible` yields bit-identical artifacts across the certified platform matrix. |
| Incrementality | The environment is a Merkle DAG of content-addressed declarations. A leaf edit re-elaborates its *true dependency cone* (seconds), not its file cone (hours). Whitespace, comments, and reordering invalidate nothing. |
| Server | One daemon, one shared immutable import heap. The ≈60 s × N workers × GBs × N multiplication becomes once-per-daemon; warm attach ≤ 2 s; thousands of O(1) proof-state forks per daemon. |
| Metaprogramming | The entire tactic ecosystem (mathlib, aesop, downstream) runs unmodified on Golem, our register VM whose values *are* ABI objects — one calling convention across interpreted code, JIT'd code, Reference-built plugins, and native builtins. |
| Decision procedures | `bv_decide` runs on Verdict, an owned CDCL solver with owned proof logging and an owned checker. The external-solver TCB is gone. |
| Numerics | Owned kernel-grade bignum (no GMP) and owned deterministic `Float` transcendentals (no platform libm): `#eval` and `native_decide`-class results replay bit-identically across platforms — which upstream cannot promise even to itself. |
| Agent-native | MCP tools over O(1) proof-state snapshots, semantic library search over the live environment, structured machine-readable goals, replayable elaboration traces. The substrate 2026's proof-search papers hand-roll per paper. |
| Provenance | Every declaration, instance selection, simp firing, and kernel verdict is a node in a typed causal graph: impact cones, semantic blame slices, semantic diff, `fln why-trusts`, and conflict-aware semantic merge that re-checks through the kernel. |
| Evidence | Compatibility is never a percentage: per-surface evidence levels L0–L4, per-release levels R0–R5, a machine-checked claim matrix, and documentation CI that rejects wording stronger than the evidence permits. |
| Safety | `forbid(unsafe_code)` everywhere except three named, ledgered boundary crates. The kernel crate contains zero project-authored unsafe. |
| Dependencies | The host `fln-cli` build uses asupersync for Lake, LSP and MCP. Envoy uses fastmcp-core, fastmcp-protocol, fastmcp-server and fastmcp-transport. The other pinned suite repositories are outside the CLI's normal dependency graph. No `fln-*` crate depends directly on serde, tokio, LLVM or gmp-sys. Suite dependencies such as serde enter through the reviewed allowlist. |

---

## Quick example

```bash
# 1.0 target: a drop-in, so your project, editor and lakefile stay unchanged. Today: see "Live today" below.
cd my-mathlib-project        # lakefile.lean, lean-toolchain, everything as-is
lake build                   # refuses modules it cannot generate C for; --fln-lean-only publishes the checked .olean files
code .                       # vscode-lean4 connects to the daemon and cannot tell

# Check the pinned toolchain, including executables with separate main declarations.
lib="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean"
fln check-olean --continue --jobs 8 --max-bytes 2147483648 --receipts toolchain.jsonl "$lib"
fln check-olean --continue --jobs 8 --max-bytes 2147483648 --verify-receipts toolchain.jsonl "$lib"

# What does this theorem actually trust?
fln why-trusts Mathlib.Analysis.SpecialFunctions.Log.Basic.log_pos .lake/build/lib/lean
#   → axioms: propext, Classical.choice · native_decide: none · plugins: none

# Why did that rebuild?
fln build explain Mathlib/Order/Basic.lean
#   → reference decision vs. native decision, changed inputs, cache outcomes

# The proof panel where your agents actually live (tmux/SSH)
fln goals MyFile.lean:142

# Semantic, not textual, diff of a change (1.0 target; today: fln diff LEFT.olean RIGHT.olean)
fln diff --level interface HEAD~1
#   → "proof-only change" is a checkable claim, not a reviewer's guess

# Serve the prover to agents over MCP: snapshots, tactics, search, budgets
fln serve-mcp --listen 127.0.0.1:8931
```

---

## The eight bets

No single trick makes this a leapfrog. The **composition** of eight bets does, each at or beyond the current frontier, each feasible only because the foundation libraries already exist.

| Bet | One-line statement |
|---|---|
| **B1 · The Ledger** | The environment is a Merkle DAG of content-addressed declarations; builds are memoized queries over it; a one-line leaf edit re-elaborates its true dependency cone (seconds), not its file cone (hours); the "cloud cache" is native CAS sync over atp, not a bolted-on download script. |
| **B2 · The Native Mirror** | The entire `Lean.*`/`Init`/`Std` builtin surface is served *natively*: toolchain-API symbols are Rust implementations registered under upstream names behind a census-generated façade; pure library code is upstream-authored *source* elaborated by our own toolchain; user metaprograms run on our VM and cannot tell. |
| **B3 · Kernel with receipts** | A ≤ 12 KLOC dual-engine trusted checker, deterministic fuel parity, compressed proof-certificate export by default, consensus receipts with an independent checker plus external witnesses, and CI-grade differential checking against foreign kernels — disagreement halts, never outvotes. |
| **B4 · Deterministic parallel elaboration** | Declaration-granular dataflow parallelism with speculative execution and deterministic merge: results are schedule-independent by construction, so parallelism is free to be aggressive. |
| **B5 · Rewriting at machine speed** | simp-compatible rewriting on compiled discrimination automata shipped as per-library indexes, an e-graph saturation lane with kernel-checked proof extraction, and owned decision procedures (Verdict CDCL) replacing the external-solver TCB. |
| **B6 · Agent-native by construction** | An MCP surface, semantic library search, structured machine-readable proof states, O(1) proof-state snapshots for search trees, and replayable elaboration traces — purpose-built for the 2026 reality in which frontier labs benchmark their reasoning models *inside Lean*. |
| **B7 · The causal proof graph** | Every declaration, instance selection, simp firing, macro expansion, capability use, kernel verdict, and build product is a node in a typed provenance graph with completeness classes; impact cones, semantic blame, semantic diff, fragility signals, and conflict-aware **semantic merge** become queries. |
| **B8 · Evidence-native engineering** | Every public claim is a row in a machine-checked claim matrix with an evidence state, a freshness bound, and a reproduction command; documentation CI rejects wording stronger than the matrix permits; compatibility is reported per-surface (L0–L4) and per-release (R0–R5), never as one percentage. |

---

## Design philosophy

These are the constitutional, non-negotiable constraints the whole system is built under. They read like restrictions; they are the moat.

1. **The Oracle-Only Law.** No upstream implementation code executes as a component of FrankenLean, ever — not the C++ kernel, not the self-hosted `Lean.*` elaborator sources, not stage0. The Reference (`leanprover/lean4` at the pinned epoch tag) appears in exactly one place: inside the Tribunal, as the differential oracle, fixture generator, and census-extraction source. The only Lean code FrankenLean ever *executes* is user code — because executing user metaprograms is what the Lean language *is*.
2. **The dependency universe is closed.** Allowed: `std`, the pinned Rust nightly, and the Dicklesworthstone-owned FrankenSuite: [`asupersync`](https://github.com/Dicklesworthstone/asupersync) (runtime, lab, RaptorQ, networking, capabilities), [`frankensqlite`](https://github.com/Dicklesworthstone/frankensqlite) (durable store), [`franken_networkx`](https://github.com/Dicklesworthstone/franken_networkx) (graph algorithms + the CGSE determinism doctrine), [`frankensearch`](https://github.com/Dicklesworthstone/frankensearch), [`frankentui`](https://github.com/Dicklesworthstone/frankentui), [`franken_markdown`](https://github.com/Dicklesworthstone/franken_markdown), [`fastmcp_rust`](https://github.com/Dicklesworthstone/fastmcp_rust), and [`atp`](https://github.com/Dicklesworthstone/atp), together with their reviewed transitive closure under a per-package allowlist. Everything else — bignum, allocator, region codec, Pratt engine, unifier, instance engine, IR pipeline, interpreter, JIT, discrimination automata, e-graph core, SAT solver and its proof checker, certificate formats, libm — is built in-house.
3. **Zero mandatory external tools.** Two optional tools, both inherited from the Reference's own contract: a system C compiler *only* for `--backend c` (the native Iron backend needs none) and system `git` *only* for Lake-compatible dependency fetching. No GMP, no libuv, no CaDiCaL, no LaTeX, no vendored C of any kind, ever.
4. **Memory safety is structural.** `#![forbid(unsafe_code)]` in every authoritative crate; project-authored `unsafe` lives only in three named boundary crates (`fln-unsafe-abi`, `fln-unsafe-region`, `fln-unsafe-jit`) with a ledger row per site. The kernel crate is `forbid(unsafe_code)` — the TCB contains zero project-authored unsafe. No unsafe crate can call into the kernel or export anything launderable into a checked declaration; CI proves both structurally.
5. **Determinism as a contract, not a hope.** Same input closure ⇒ same environment, same diagnostics, same artifacts, at any thread count, on any schedule. Wherever an order is semantically free, a registered CGSE policy pins it, and the pinned choice is part of the reproducibility closure.
6. **The kernel answers to no one — and shows receipts.** One authority: `check : Environment × Declaration → Verdict`. Nothing outside `fln-kernel` can admit a constant. Every performance engine is untrusted by construction; every checked declaration can emit a certificate; kernel disagreement with the Reference is release-blocking (with exactly one carve-out: logical soundness outranks bug-parity).
7. **Prohibited shortcuts are constitutional.** No MVP, no "phase where we shell out to real `lean` temporarily", no hosted C++ kernel, no upstream elaborator sources running on our VM as a stand-in, no hand-transcribed ABI constants (every layout is mechanically extracted from the pin), no benchmark claim without its corpus, machine, and claim state.

---

## How it works

`franken_lean` is eleven named subsystems plus four leapfrog surfaces, one mode system, and a conformance apparatus with the Reference sealed inside it.

```
                ┌──────────────────────── front doors ─────────────────────────┐
                │  lean / lake CLIs   ·   Rust API (fln)   ·   lean_* C ABI    │
                └───────┬───────────────────┬───────────────────┬──────────────┘
                        ▼                   ▼                   ▼
      ┌── LANTERN: the server daemon ──┐  ┌── LEDGER: build fabric ──────────┐
      │ LSP + $/lean/* · sessions ·    │  │ decl-granular CAS · Lake surface │
      │ shared import heap · widgets   │  │ frankensqlite store · atp sync   │
      └──────────────┬─────────────────┘  └──────────────┬───────────────────┘
                     ▼                                    ▼
      ┌────────────────── the elaboration pipeline ─────────────────────────┐
      │  VELLUM: parser & macros →  ATHANOR: elaborator (Synod instances)   │
      │                │                    │            ▲                  │
      │                │                    ▼            │ tactics          │
      │                │            GOLEM: user-metaprogram    ⇄  ANVIL:    │
      │                │            compiler & VM (Mirror façade   rewrite &│
      │                │            dispatches to native services) decision │
      │                └────────────┬───────┘            (Verdict CDCL)     │
      └─────────────────────────────┼────────────────────────────────────────┘
                                    ▼
                     CRUCIBLE: the trusted kernel (dual-engine, receipts)
                                    ▼
      ┌── GRIMOIRE: environment & module codec (.olean ⇄ olean-next) ───────┐
      └── MARROW: runtime & ABI twin (lean_object · regions · allocator) ──┘
      ─────────────────────────────────────────────────────────────────────
      PALIMPSEST: provenance, traces, time-travel (observes everything)
      TRIBUNAL (fln-conformance): ledger · differential rigs · gates
      Leapfrog surfaces: BLOODHOUND (search·repair) · FOLIO (docs) · ENVOY (MCP) · WASM Judge
```

- **Marrow** (`fln-rt`, `fln-unsafe-abi`): the runtime and ABI twin. The Reference's object model — headers, tags, scalar packing, tagged-pointer `Nat`s, tri-state reference counting, compacted regions — implemented exactly, with layout constants *mechanically extracted* from the pinned `lean.h` into generated contract tables. Reference-built native plugins `dlopen` into FrankenLean and vice versa; the strongest standing rig compiles upstream's own stage0-generated C against Marrow's exports and runs the upstream runtime suite through the membrane.
- **Grimoire** (`fln-env`, `fln-olean`): the environment (persistent maps with O(1) snapshots — the primitive under speculative parallelism, per-request server views, and agent search trees) and the module codec: byte-compatible `.olean` read *and write*, `.ilean`, plus **olean-next**, a content-addressed, mergeable, diffable frontier format with inline certificates.
- **Crucible** (`fln-kernel`, `fln-bignum`): the trusted kernel. Engine K1 is the certified evaluator a skeptical logician reads in an afternoon; K2 is the NbE accelerator that makes `decide` and mathlib's defeq-heavy corners fast; both implement the same judgment inventory (written down first as `KERNEL_CONTRACT.md`, rule-anchored to Reference source lines), continuously cross-checked, joined by `fln-checker` — a deliberately *different* second implementation on its own decoder — under a consensus policy where disagreement halts. Owned bignum replaces GMP; typed resource budgets make exhaustion a value (`Inconclusive`), never a hang and never a rejection.
- **Vellum** (`fln-parse`, `fln-syntax`): the extensible Pratt parser and hygiene-exact macro engine, preserving the parse/elaborate interleaving (commands install syntax used three lines later), byte-exact positions, and macro-scope observables — with lossless trees, grammar epochs for precise incremental reparse, and error recovery that never changes acceptance.
- **Athanor** (`fln-elab`, with **Synod**, the instance engine): the elaborator — the monadic tower's semantics, the unifier's exact approximation ladder (implemented against golden decision traces mined from an instrumented oracle at Corpus scale), match compilation, the native tactic framework, and the deterministic dataflow scheduler: speculative parallel elaboration with canonical-order commit, so the result is the sequential result, bit-for-bit, at any thread count.
- **Golem** (`fln-comp`, `fln-vm`, `fln-unsafe-jit`): the metaprogram compiler and VM. Elaborated terms → FIR (LCNF-class IR with borrow inference and constructor reuse) → FLBC, a register bytecode whose values *are* Marrow ABI objects — so interpreted code, Iron-JIT'd code, Reference-built plugins, and native builtins share one calling convention with zero conversion. `lakefile.lean`, `#eval`, and every user tactic run here.
- **Anvil** (`fln-anvil`) & **Verdict** (`fln-verdict`): simp with compiled per-library rewrite indexes, an e-graph lane with kernel-checked extraction, `norm_num`/`omega` cores, native `grind` machinery, and an owned CDCL SAT solver with owned proof logging and an owned checker behind `bv_decide`. Every engine is untrusted; every output enters the environment through a kernel-checked artifact.
- **Ledger** (`fln-ledger`, `fln-lake`): the build fabric. Content-addressed declaration records over frankensqlite, the true-cone invalidation law with early cutoff and a published, perturbation-validated invalidation matrix, the bit-compatible Lake surface, cache federation over atp, and epoch-stable caching so the monthly toolchain treadmill stops meaning "the world from zero."
- **Lantern** (`fln-server`): the language server — the identical wire dialect from a single daemon with one shared immutable import heap, snapshot-precise incrementality, structurally race-free diagnostics publication, replayable session bundles, and a machine session API: fork a proof state, apply a tactic, read goals — O(1) per branch, thousands of branches per daemon.
- **Palimpsest** (`fln-trace`): always-on structured provenance and the causal proof graph — typed edges with completeness classes (only Complete/Conservative edges may drive invalidation, welding provenance to soundness), minimal-disagreement unification forensics, instance "why not" trees, semantic diff and merge, fragility signals, time-travel replay, and repro bundles.
- **Tribunal** (`fln-conformance`): the verification apparatus and the program's second-largest subsystem. The Parity Ledger (row-per-symbol, evidence-leveled), differential elaboration at Corpus scale, the instrumented oracle's golden decision traces, codec round-trips, the ABI cross-load matrix, protocol rigs, mutation campaigns, fault drills, fuzzing, metamorphic laws, and the thread-matrix determinism closure.
- **The leapfrog surfaces:** **Bloodhound** (in-toolchain hybrid search, premise retrieval, proof repair, counterfactual analysis — every candidate untrusted until the kernel accepts it), **Folio** (doc-gen4-compatible native HTML/PDF documentation with native mathematics, as an incremental build facet), **Envoy** (the MCP door: budgeted, capability-scoped, receipt-carrying tools over proof-state snapshots), and the **WASM Judge** (the certified kernel in a browser tab: drag a sealed capsule, watch it re-check — zero-install third-party verification).

The full specification lives in [`COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md`](./COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md): the Reference anatomy, the foundation audit, the doctrine, every subsystem at full strength, the Tribunal, the performance gates, the workstreams, the risk register, and the normative appendices.

## How it compares

Honest framing. FrankenLean is not the first project to re-check Lean's kernel; it is the first program to rebuild the *entire toolchain* — elaborator, VM, ABI, formats, build system, server — as one native, deterministic, drop-in system.

| | `franken_lean` (1.0 target; today's state in [IMPLEMENTATION_STATUS](IMPLEMENTATION_STATUS.md)) | Lean 4 (Reference) | lean4lean / lean4checker | nanoda-class kernels |
|---|---|---|---|---|
| Scope | Full toolchain: parser → elaborator → kernel → VM → build → server | Full toolchain | Kernel re-check only | Kernel re-check only |
| Implementation | Native Rust, `cargo build` from cold checkout | C++ + self-hosted Lean + stage0 generated C | Lean (verified rules) / Lean | Rust |
| Bootstrap | **None** | stage0 treadmill, updated near-nightly | rides the Reference | n/a |
| Kernel TCB | ≤ 12 KLOC forbid-unsafe Rust + owned bignum, dual-engine + independent checker + receipts | ~300 KB C++ + GMP + libm | verified rules (kernel only) | small Rust (kernel only) |
| Runs mathlib's tactics | target: ✓ unmodified, on our VM. Today: no mathlib tactic has run on Golem | ✓ | ✗ | ✗ |
| `.olean` write / ABI / LSP | target: ✓ / ✓ / ✓ (byte-compatible). Today: pinned-format `.olean` emission for checked modules (`lake build +Module:olean`) and an LSP serving diagnostics, goals, hover, completion and definition for supported syntax; byte-identity with the Reference's output for the same source is not claimed | ✓ / ✓ / ✓ | ✗ | ✗ |
| Deterministic parallel elaboration | target: ✓ invariant, tested per commit. Today: `fln-elab`'s deterministic scheduler is tested on its own, but no front door uses it; `--jobs` parallelises `.olean` import admission only | ✗ (`Elab.async` is schedule-sensitive) | n/a | n/a |
| Incremental granularity | target: Declaration (true dependency cone). Today: module-granular import-reuse cache; declaration-granular Ledger invalidation remains open | File (import cone) | n/a | n/a |
| Server import cost | target: Once per daemon, shared pages. Today: per-process reuse-verified rebuild with in-process `LeanImportBaseCache`; shared-page daemon remains open | ≈60 s + GBs *per worker* | n/a | n/a |
| External tools | target: 0 mandatory (`cc`/`git` optional). Today: non-`prelude` builds load pinned Reference `Init` `.olean`s via `LEAN_PATH`/`~/.elan` until G3 builds `Init` from source; `cc`/`git` remain optional | cc mandatory for executables; git; CaDiCaL for `bv_decide` | — | — |
| Proof certificates / transparency log | target: ✓ by default. Today: receipts on request (`fln check-olean --receipts`) and sealed `.olean` capsules rechecked by the kernel and independent checker; certificate replay acceleration and a transparency log remain open | ✗ | export formats exist | partial |

## The `fln` CLI

> `lean`, `leanc`, and `lake` are flag-, exit-code-, and `--json`-compatible with the pin. The new capability lives under the `fln` multiplexer; robot output is versioned and pipeable.

```bash
# Drop-in personalities (flags, exit codes, --json shapes pinned to the Reference)
lean MyFile.lean
lake build && lake test
lean --server                      # the daemon behind the standard wire dialect

# The Independent Judge
fln check-olean --receipts run.jsonl modules/           # one closed set of imports
fln check-olean --verify-receipts run.jsonl modules/    # recheck the expected roots
fln seal-capsule --output proof.flnpack capsule-modules/  # check and pack a closed module set
fln verify-capsule --require-semantic --json proof.flnpack # re-check its declarations offline

# Trust & provenance
fln audit --tcb                    # axioms, native_decide sites, plugins, façade classes
fln why-trusts Mathlib.Data.Real.Basic.add_comm .lake/build/lib/lean
fln diff --level proof HEAD~1      # 1.0 target (today: fln diff A.olean B.olean)

# Build forensics
fln build explain Mathlib/Order/Basic.lean
fln doctor --sql                   # SQL REPL over the build database
fln replay MyFile.lean:203         # deterministic re-elaboration of one declaration

# Cache & modules
fln cache get                      # community-cache muscle memory, native CAS underneath
fln olean diff A.olean B.olean     # human-readable module diffs (un-opaqued at last)

# Interactive & agent surfaces
fln goals MyFile.lean:142          # terminal goal inspection (1.0 target: over daemon RPC)
fln serve-mcp                      # Envoy: snapshots, tactics, search, eval — budgeted
fln identity --json                # version, productRoot, modes, reference/corpus pins, rustChannel
```

> **Live today (bounded):** `fln check-olean [--receipts]`, `fln check-source`, `fln run`, `fln flbc run`, `fln olean inspect|diff|verify-rebuild`, `fln ilean inspect`, `fln ir inspect`, `fln audit --tcb`, `fln why-trusts`, `fln identity`, `fln goals`, `fln seal-capsule`, `fln verify-capsule`, `fln doctor` and `fln diff` (an alias of `fln olean diff LEFT RIGHT`; it has no `--level`) are implemented; see IMPLEMENTATION_STATUS for each command's evidence, exact scope and refusals. The `leanc` personality hands its arguments unchanged to the host C compiler (`LEAN_CC`, else `cc`); `--print-cflags` and `--print-ldflags` print the pin's flags, and those link flags name the Reference's runtime libraries (`-lleancpp -lLean -lInit -lleanrt -lgmp`), which FrankenLean does not build. Ordinary headerless files and standard input now use their implicit `Init` import, and each `prelude` source module suppresses its own implicit edge. The earlier bounded-seed probe accepted 15 of the 29 programs the pinned Reference accepted, all 15 with identical output, and none of the 8 it rejected (`cargo test -p fln-cli --release --test ordinary_lean_probe -- --nocapture`, 2026-10-07); that historical result is not a measurement of the new import route. Compiled imports, whether implicit or explicit, are read from `LEAN_PATH`, else from the pinned toolchain under `ELAN_HOME` or `~/.elan`, decoded and checked by both checkers. Ordinary import admission does not execute them; the explicit imported-macro checking mode below additionally runs selected user macros on the native VM. The first admission of a large closure is expensive, with cost depending on its size and the worker count; a later run reuses a verified record of it. The `lake` personality covers package `init`/`new`/`clean`, TOML discovery, `check-build`, and explicit module `:olean`/`:ir` builds under declared TOML library roots, including transitive local path requirements. These facets check the source import closure through K1 and the independent checker and emit importable pinned-format artifacts under each owning package’s `buildDir/lib/lean`; `:ir` additionally requires the supported module-system execution surface. A module whose source and imported environment are unchanged since a build by the same binary is not elaborated again. Both checkers re-admit it from a per-user record, and it is reported in `modules_cached`; `--import-posture recheck` elaborates every module. By default an external `.olean` import closure admitted before by a build with the same admission authority (a build-time digest of the kernel, checker and decoder crates and the toolchain, so a rebuild that changes only the elaborator keeps it) is rebuilt from its bytes and matched against a per-user admission record instead of being admitted again; `--import-posture recheck` admits it again with both checkers. Named and default library builds and argument-free library test drivers can produce complete legacy `leanArts` for modules without runtime declarations and selected literal constants. Native executable linking, general C lowering and unsupported extension exports still refuse. See [the working example and exact boundaries](docs/NATIVE_LAKE.md). `fln seal-capsule` and `fln verify-capsule --require-semantic` now check a complete sealed `.olean` closure through the kernel and independent checker; legacy capsules retain explicitly labeled integrity verification. See the capsule workflow below for the exact boundary. `fln serve-mcp` serves Envoy's tools over stdio on the pinned `fastmcp_rust` framework (write tools default-off; a tool cut short by its budget or a cancellation reports an inconclusive result and stores nothing). `fln cache` reads and writes a local crash-safe content-addressed store (`stats`, `inspect`, `put`, `verify`, `clear`), with no community-cache federation (`fln cache get`). `fln replay PATH` reads a recorded replay bundle or trace stream and answers blame, impact and trust-cone queries over it. It does not re-elaborate a declaration from source (`fln replay File.lean:LINE`). `fln doctor --sql` still exits with status 5 and a typed "not implemented" notice naming its gate. `fln build explain` compares the snapshot each successful `lake build` writes with the current selected package graph. It reports source and configuration changes with their old and new content hashes, output route changes, and Lake's file-cone rebuild decision. Source changes affect their import cone; changes to the selected TOML configurations conservatively invalidate the recorded build. Legacy snapshots without configuration identities report an unknown decision until rebuilt. The native decision is reported as unavailable, because no Ledger records exist (franken_lean-z8j.1.2).

Native source execution also supports bounded `Float` and `Float32` programs:
decimal and scientific literals, arithmetic, typed function arguments, branches,
captured closures, bit and precision conversions, and native string output. Run
[`examples/native_floats.lean`](examples/native_floats.lean) with `lean` or
`fln run`; [the numeric source guide](docs/NATIVE_FLOATS.md) explains dictionary
selection, exact literal rounding, and the remaining runtime boundaries.

### Checking receipt coverage

Choose the expected directories independently of the receipt. A successful
check of a single base module says nothing about a dependent module that was
left out. Use a new output path for each run. Verification reads the receipt,
rechecks the supplied objects under the release policy, and compares the
entire stream, including the terminal row. Use the same executable and budgets
for both commands. You can change the worker count and directory order.

By default the declarations must coexist in one environment. Use `--continue`
on both commands to check each module against its own imports. This allows
unrelated executables to define different `main` functions. The two receipt
formats are distinct. With `--json`, a successful verification reports fresh
checker decisions and the origin of each identical prior admission under
`receipts.coverage`. Provisional runs cannot verify receipts.

The toolchain directory above excludes Mathlib. To check the pinned toolchain,
Mathlib and its packages together, run the [population check](scripts/tribunal/check_judge_population.py)
from the FrankenLean checkout with a trusted local build, a materialized corpus
and a fresh output directory.

```bash
python3 -I -S scripts/tribunal/check_judge_population.py \
  --fln target/release/fln --toolchain "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0" \
  --mathlib /path/to/mathlib4 --jobs 8 --run-dir /path/to/new-run
```

### Checking source with imported macros

`fln check-source --imported-macros PARTITION.tsv Main.lean` checks source using
macros from its admitted compiled imports. It loads the corresponding `.ir`
companions, verifies the pinned execution partition, runs macros on Golem, and
checks the resulting declarations with the kernel and independent checker.
`--macro-max-bytes` bounds companion inputs; the JSON result exposes macro work
and actual execution. This checking mode does not run `#eval` or emit artifacts.
For source execution, `FLN_MACRO_PARTITION=PARTITION.tsv fln run Main.lean` and
`FLN_MACRO_PARTITION=PARTITION.tsv lean Main.lean` use the same admitted macro
loader before native checking, compilation and execution. See
[source-library checking and execution boundaries](docs/NATIVE_SOURCE_MODULES.md#checking-with-imported-macros).

For custom imported notation, add repeatable `--imported-syntax MODULE` options
to `check-source`, or set `FLN_SYNTAX_MODULES=Module.One,Module.Two` alongside
`FLN_MACRO_PARTITION` for `fln run` and `lean`. Each selected module's complete
parser journal is reconstructed from its checked declarations. Grammar and scoped
activations follow each source module's imports; unsupported parser descriptions
produce an explicit refusal.

### Imported IR execution and named globals

`fln ir run` executes an explicitly selected closure of pinned-format compiled
IR on Golem. Supply `--partition contracts/builtin_partition.tsv` with the
complete verified census, `--entry NAME`, and either explicit `.ir` files or
`--module NAME --search-path DIR` for transitive module discovery. User
declarations outside the census must be named with `--user NAME`; native
externs retain precedence and toolchain API bodies remain refused.

For generated names with numeric components, use the structural keys from
`fln ir inspect --json --declarations File.ir` with `--user-key` or
`--entry-key`. Each page lists up to 64 names and their matching keys in file
order. Pass `--declaration-offset N` with the returned `declarationNextOffset`
until it is null. `declarationNamesOmitted` counts entries after this page.
The byte budget and aggregate counts cover the whole file on every page.

Add `--initialize-globals` when the selected entry depends on named initialized
globals. It initializes those globals and their initializer dependency closure
before the entry, in dependency order, with the same VM instruction and stack
budgets. Each execution has isolated global values. Unselected named
initializers, including their effects, are not run. This option does not run
arbitrary module startup: named-global initialization refuses if any supplied
module contains standalone actions, and phase-sensitive services such as
`IO.initializing` remain unsupported.

Initialization does not grant host I/O. `--capture-output BYTES` separately
permits bounded native output capture, including a zero-byte allowance; it
preserves the accepted prefix if execution stops. An initializer returning an
IO error or a malformed result stops before the entry and exits with status 3.
The JSON report retains `value:null` and identifies the global, initializer,
failure kind (`io-error` or `malformed-result`), and physical result kind in
`initializationFailure`. The library also retains the original failure object
for inspection. Successful initialization preserves the ordinary entry result.
All linked interpreted functions retain Reference provenance, and execution
confers no kernel admission authority.

### Sealed declaration capsules

`seal-capsule` reads a directory whose relative paths name modules: for example,
`A/B.olean` supplies `A.B`. Include every imported module and each required
`.olean.server` / `.olean.private` companion. The producer checks the complete
set before atomically publishing the output file. Verification needs only that
capsule and the native `fln` binary; it reconstructs the declarations from an
empty environment and checks them again, without an ambient import library or
admission cache.

A successful semantic verification reports `status: "declarations_verified"`,
`verification_method: "full_recomputation"`, module/declaration counts, and
recomputed logical roots. The profile binds the embedded artifact bytes,
module graph, ordered options and v4.36.0 compiler pin, in sound mode with the
standard reproducibility profile. `--max-bytes BYTES` bounds archive and
expanded object bytes. Resource exhaustion remains a nonanswer, never a
successful check.

Plain `verify-capsule` still accepts legacy capsules for transport integrity,
reporting `verification_method: "integrity_only"` and zero verified declarations.
Use `--require-semantic` when declaration checking is required; legacy capsules
and unsupported semantic-profile versions cannot satisfy it. Declaration
checking is relative to the supplied axioms. Persisted extension bytes are
bound by the archive but are not executed or semantically validated by this
path. The [offline browser page](crates/fln-wasm/browser/README.md) checks the same
capsules. Certificate replay acceleration and transparency log verification
remain open; see
[the current evidence and limits](IMPLEMENTATION_STATUS.md#sealed-olean-declaration-verification-2026-10-26).

## Installation

**1. Install script — *not yet available*.** The planned script detects your platform, fetches the signed release binaries (`lean`, `leanc`, `lake`, `fln`), and installs an elan-compatible toolchain. It is deliberately not shown as a runnable command here: `scripts/install.sh` does not exist yet, and there are no release binaries for it to install. This section becomes a command again when distribution ships one (bead `franken_lean-readme-install-oneliner-wao6`).

Because the release layout is elan-compatible, a project's `lean-toolchain` file can simply name a FrankenLean toolchain and everything downstream — `lake`, the editor extension, CI — just works.

**2. From source.** On Linux, use Bash, Git, and Rust with rustup. Run the provisioning script from a fresh parent directory containing the FrankenLean checkout. It fetches the exact revision `SUITE.lock` pins for each linked FrankenSuite repository (today asupersync and fastmcp_rust) into the sibling directory `franken_lean-suite/`. A clean, detached checkout that already exists there is moved to its locked revision; one on a branch or with local changes is refused and left untouched.

```bash
git clone https://github.com/Dicklesworthstone/franken_lean
cd franken_lean
bash scripts/ci/checkout_asupersync.sh
cargo build --release --locked -p fln-cli --bins
printf '%s\n' 'prelude' 'theorem keep (P : Prop) (h : P) : P := h' |
  target/release/lean --stdin
```

`rust-toolchain.toml` selects the pinned Rust nightly. The build and this
import-free theorem check need no Lean installation. Ordinary source files
implicitly import `Init`; provide the pinned compiled library via `LEAN_PATH`
or install it with elan when you want to check those files.

After this build, run `python3 -I -S scripts/ci/suite_consumers.py` to check
the host CLI's selected features, direct and transitive suite packages and
checkout revisions offline. A vendored source directory alone establishes
no dependency. The CLI currently has no normal dependency on atp,
franken_markdown, franken_networkx, frankensearch, frankensqlite, frankentorch
or frankentui. The lab, cancellation and MCP process tests exercise the
runtime and transport described above.

**3. Embedded, as a Rust library:**

```toml
# Cargo.toml
[dependencies]
fln = { git = "https://github.com/Dicklesworthstone/franken_lean" }
```

```rust
use fln::{Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name, Outcome};
use std::error::Error;

fn main() -> Result<(), Box<dyn Error>> {
    let kernel = Budget::for_stack_bytes(2 * 1024 * 1024);
    let engine = match Engine::with_source_seed(EngineAdmissionLimits::new(kernel))? {
        Outcome::Complete(engine) => engine,
        other => return Err(std::io::Error::other(format!("seed: {other:?}")).into()),
    };
    let sources: [&[u8]; 3] = [
        b"def product : Nat := 6 * 7",
        b"def incremented : Nat := product + 1",
        b"def answer : Nat := (incremented + 0) - 1",
    ];
    let completed = match engine.execute_source_definitions(
        &sources,
        &KVMap::new(),
        EngineExecutionLimits::new(kernel),
    )? {
        Outcome::Complete(completed) => completed,
        other => return Err(std::io::Error::other(format!("run: {other:?}")).into()),
    };
    assert!(completed
        .engine
        .environment()
        .contains(&Name::from_components(["answer"])));
    Ok(())
}
```

The complete runnable version, including typed handling for non-answers and
the executed result, is [`crates/fln/examples/checked_source.rs`](./crates/fln/examples/checked_source.rs):

```bash
cargo run -p fln --example checked_source
```

This is the currently implemented bounded `Nat`/`String`/`Bool` source facade: caller-
supplied bytes, exact first-order signatures, parenthesized first-order applications,
optionally ascribed local lets, the
checked `Nat.add`/`Nat.sub`/`Nat.mul` plus `Nat.div`/`Nat.mod`/`Nat.gcd`/
`Nat.pred`/`Nat.pow`/`Nat.log2`/`Nat.shiftLeft`/`Nat.shiftRight`/`Nat.land`/
`Nat.lor`/`Nat.xor`, `String.append`, `String.length`, and
`String.utf8ByteSize`, plus the exact `true`/`false` Bool constructors and
Bool-valued `Nat.beq`/`Nat.ble`/`String.decEq` intrinsics. The facade accepts
the pin-precedence infix spellings `==`, `|||`, `^^^`, `&&&`, `+`, `-`, `++`,
`*`, `/`, `%`, `<<<`, `>>>`, and `^` for those exact checked Nat/String rows.
`==` selects `Nat.beq` or `String.decEq` from the checked operand types and is
non-associative at precedence 50; application binds tighter, subtraction and
the other `infixl` rows associate left, and power associates right. This is
direct bounded scalar elaboration, not general `BEq`, `HAdd`, or typeclass
notation support. The source seed admits
the pin-shaped `Bool` block through K1 and the independent checker, and the
compiler derives its scalar `0`/`1` ABI binding from those exact checked
constructor rows. This does not yet add source pattern matching, recursor
elaboration, or the wider Bool library. Nat literals and results use the Marrow
ABI's canonical tagged-scalar-or-positive-mpz representation, including direct
source literals larger than 64 bits; they cross dependent definitions and
emitted FLBC products without narrowing, and stop as a typed non-answer at
Golem's explicit mpz-magnitude ceiling.
The `fln.source-run/9` robot result binds runtime values back to their checked
source result type, so Bool results remain JSON booleans instead of being mislabeled
as Nat, reports definition and evaluation counts separately, and retains every
ordered `#eval` command result even when later definitions or evaluations follow.
The parser builds the pin's `Lean.Parser.Command.eval` tree, the bounded
expression elaborator gives it an unspellable generated declaration identity,
and it crosses the same K1, independent-checker, compiler, canonical-FLBC, and
Golem path as a bounded `def`. No fabricated `def` source is reparsed, and there
is no second evaluator. This is not yet general command elaboration or support
for effectful `#eval`.
A standalone FLBC scalar remains type-erased and is reported only by its
runtime kind because the current artifact carries no source-result type witness.
The facade also retains explicit
budgets, immutable environment successors, K1 plus the independent checker,
canonical FLBC, and Golem. The planned `Cx`
builder and receipt API from §17.2 do not exist yet. A bounded import slice is
now live: embedders can pass a caller-named closed `SourceModuleInput` set, while
`fln run ENTRY.lean` discovers the same bounded transitive local source closure
as the native `lean` personality. The first direct `import A.B` selects exactly
one ancestor root containing `A/B.lean`; every later import resolves below that
same root. Callers may still supply a closed multi-path set explicitly, with the
last path as entry. Both forms derive a deterministic dependency order and reject
missing, ambiguous, duplicate, cyclic, or entry-unreachable modules before
elaboration. They also
check every completed declaration against the graph's transitive visibility,
so dependency order cannot let one sibling borrow definitions from another
sibling it did not import. Import-only dependency modules remain valid graph
rows. The native `lean` personality also accepts an import-only selected entry
and completes silently after checking and executing its dependency closure;
dependency results never become entry output. The artifact-producing `fln run`
path still requires a supported `def` or terminal `#eval` command in the selected
entry so a dependency's result can never be reported or published as the entry
product. This is not `LEAN_PATH` or package discovery, implicit Prelude
ingestion, Lake, or general Lean module elaboration;
the example deliberately does not pretend otherwise.

An empty or comment-only file, and an empty `lean --stdin` stream, complete
successfully with no output after admitting their imports. Ordinary Lean
modules implicitly import `Init`; `prelude` suppresses that edge for the
module that declares it. A missing `Init` is an input error. The nonempty
final-product requirement of `fln run` remains separate.

`fln run --emit-olean-snapshot PATH ...` now connects that checked execution
to the real pinned-format writer. After every command has passed K1, the
independent checker, compilation, and Golem execution, it encodes the exact
final environment—including the bounded checked source seed and generated
evaluation declarations—as one import-free `isModule = false` `.olean`, then
publishes it atomically without replacing an existing path. The output option
is mutually exclusive with FLBC/sidecar emission so a successful publication
cannot be followed by a different product failure. A produced snapshot can be
fed directly to `fln check-olean`; corruption and output collisions fail closed.
This is an environment snapshot, not `lean -o`: it has no `.olean.server`,
`.olean.private`, or `.ir` companions, carries no extension payloads, and is
not evidence of Reference cross-load compatibility or general module writing.

The same bounded source path is also connected to a native `lean` executable:

```bash
cargo run -p fln-cli --bin lean -- Main.lean
```

This personality accepts exactly one source path (plus an optional
`--max-bytes` ceiling), keeps successful scalar and first-order function
definitions silent, and prints each supported `#eval` result on its own line
after the whole source succeeds. Unlike `fln run`, it does not require the last
definition to project to a closed runtime scalar; a checked function naturally
produces a VM closure and remains an ordinary silent declaration. The batch
remains atomic: a later failure leaves stdout empty. It is a presentation
adapter over the same parser → K1 → independent checker → compiler → canonical
FLBC → Golem execution used by `fln run`; it neither invokes nor falls back to
the Reference. Local source imports are connected to the existing closed-module
engine: `import A.B` resolves `A/B.lean` under the entry's directory, and each
dependency is checked in its own transitive import world. Compiled imports are
admitted from their actual artifact bytes. Discovery and execution preserve
the source headers' import order under aggregate byte, module, import, and
name-depth ceilings. Missing, symlink, and non-file imports are refused before
execution; discovered bytes are not reread between
planning and checking. This bounded seam assumes a trusted filesystem namespace
that remains stable for the invocation; directory-handle-relative path-race
sealing is not implemented.

`#check` commands are also live anywhere in the native `lean`
command stream and may be interleaved with supported definitions and `#eval`
commands. The bounded elaborator infers each term's real type, places an
unspellable generated definition into a scratch successor, and requires both K1
and the retained independent checker to admit it. The successor is then
discarded: a query does not publish a declaration, enter compiler ingress, or
run on Golem. For example, `#check Nat` prints `Nat : Type`, while `def answer :=
42` followed by `#check answer` prints `answer : Nat`. Check and evaluation rows
are buffered in source order until the entire command stream and every VM exit
succeeds, so a later failure leaves stdout empty. A selected local-import entry
gets that same ordered command stream after its complete transitive dependency
environment is checked and executed. Dependency definitions and `#eval`
commands execute silently through the same checked VM path, so their output is
not replayed as entry output; a non-returning dependency evaluation still fails
the whole invocation before stdout is exposed. Dependency `#check` commands are
also silent and scratch-only. Each is dual-checked in source order, attributed
to its owning module, and subjected to the same transitive-import visibility
proof as published dependency declarations; its scratch successor is discarded.
The type renderer covers only bounded supported shapes rather than Reference
pretty-printing or diagnostic-text parity.

The direct local dependency query is available through `lean --src-deps FILE`:
it parses only the import header, validates every direct local source import,
and prints those paths in source order without elaborating or executing the
body. Duplicate direct imports remain duplicate output rows. This is the
pin-shaped direct-source dependency query for the selected local root, not
`LEAN_PATH`, package, or transitive dependency discovery.
`lean --stdin` feeds one bounded source module through the same native parser,
elaborator, both-checker admission path, compiler, and Golem VM as `lean FILE`.
Both routes give each non-`prelude` source module its ordinary implicit `Init`
import and select checked `Repr`/`ToString` printers in that admitted world.
Local imports resolve under the entry file's directory, or the current
directory for standard input; compiled imports resolve from `LEAN_PATH`, else
the pinned toolchain. Standard input is the virtual module `_stdin`: its
streamed input bytes never come from or replace a file on disk, and a real
`stdin.lean` can be imported as an ordinary dependency. Source bytes remain
unchanged, aggregate input
limits include imported sources, and evaluation output is published only after
the complete input succeeds. A `main` declaration runs only with `--run`.
Each module's VM results and saved message guards are validated before its
declarations are exported or a dependent module executes. A dependency failure
therefore stops later source effects as well as entry output.
Import admission is serial by default to limit peak memory while loading full
`Init`. `-j N`, `-jN`, `--threads N`, and
`--threads=N` select parallel import workers; zero also selects serial
admission. Work that is not admission (re-proving a reused admission record
under the `reuse-verified` posture, reading each module's extension data) uses
up to the available parallelism, at most 8 threads, or `N` when that is
larger. These options accept the pin's unsigned
32-bit counts and stop being compiler options at `--run`, so a following
`--threads=8` is a script argument.
The personality also answers `-g`/`--githash` from the exact pinned Reference
commit and reports `[]` for `--features`, truthfully reflecting the absence of
an LLVM backend. `-q`/`--quiet` is accepted on source operations; there are no
verbose success messages in this bounded slice for it to suppress.
When the running executable is placed at `<prefix>/bin/lean`,
`lean --print-prefix` reports `<prefix>` and `lean --print-libdir` reports
`<prefix>/lib/lean`, matching the pinned layout contract used by Lake's sysroot
discovery. A development binary under Cargo's `target/debug` or `target/release`
tree is refused instead of advertising that build directory as an installed
toolchain. These two queries derive paths; they do not install or register an
elan toolchain, prove that the reported library tree is populated, or add Lake,
package, `LEAN_PATH`, or `.olean` discovery.
An import of `lean FILE` with no local source, such as `import Std`, is read as
an `.olean` from `LEAN_PATH`, else the pinned toolchain's `lib/lean`, and its
closure is admitted (or reused from an earlier admission of the same bytes by a
build with the same admission authority) before the entry runs, the same route as `fln run`; only the entry file's
own `#eval` and `#check` lines are printed.
The currently implemented binary is not yet the Reference CLI surface: it has
no general option compatibility, package discovery, implicit Prelude
processing, general Lean elaboration, or diagnostic-text parity.

The currently implemented `.olean` surface is likewise narrower than the target
codec suite. `fln olean inspect` audits and decodes one artifact at the pinned
epoch; `fln olean verify-rebuild` re-derives that artifact from decoded semantics
and requires byte identity, and for a module-system module it rebuilds every
present part of the `.olean`, `.olean.server`, `.olean.private` chain against the
parts loaded before it, reporting each part and refusing a part whose predecessor
is absent; and `fln olean diff LEFT RIGHT` compares two decoded
artifacts without collapsing byte, header, module-metadata, or declaration-order
identity into one claim. Diff output is deterministic and bounded (at most 256
changed names, with explicit omission counts), and `--max-bytes` bounds the two
inputs together. These commands do not resolve imports, kernel-check declarations,
read `olean-next`, or establish corpus-wide codec compatibility.

`fln ilean inspect` exposes the existing pinned `.ilean` codec through the same
bounded CLI posture: it decodes the compact JSON, canonical-reencodes it, and
reports byte identity plus aggregate import/reference/declaration counts. It does
not resolve imported modules, read Lean source, or by itself establish LSP wire
compatibility.

## Quick start

> **Status note (pin `v4.36.0`):** Steps 1–3 below describe the **1.0 target** elan/Ledger workflow. Today, run the live native binaries directly: `fln identity --json`, `fln doctor`, `fln check-olean [--receipts FILE] PATH`, `fln olean diff LEFT RIGHT` (alias `fln diff LEFT RIGHT`; no `--level`), `fln build explain`, `fln goals FILE:LINE`, `lake build` (file-cone today; declaration-granular Ledger invalidation is a 1.0 target), and `fln serve-mcp` (over stdio, or over loopback HTTP with `--listen 127.0.0.1:PORT`).

```bash
# 1. [1.0 target] Point an existing Lean project at FrankenLean (one line in lean-toolchain)
echo "dicklesworthstone/franken_lean:v4.36.0" > lean-toolchain

# 2. [1.0 target: declaration-granular Ledger] Build it (live today: file-cone `lake build`)
lake build

# 3. [1.0 target: true-cone Ledger rebuild] Edit a leaf file and rebuild
$EDITOR MyProject/Lemmas.lean && lake build

# 4. [Live today] Re-check compiled .olean artifacts independently and keep receipts
fln check-olean --receipts receipts.jsonl .lake/build/lib/lean

# 5. [Live today] Inspect proof goals from the terminal
fln goals MyProject/Main.lean:37

# 6. [Live today] Serve Envoy MCP tools over stdio, or over loopback HTTP
fln serve-mcp
fln serve-mcp --listen 127.0.0.1:8931
```

## Performance

Numbers below are the provisional CI **gates** (§19 of the plan) — the targets the design is built to hit, each ratified or amended against the measured Reference baseline published in W1 before any gate number is finalized. Every ratio is same-machine, same-thread-count, cache states declared; every published figure carries its claim state (`OBSERVED` on a named corpus and machine, or it is `TARGETED` — the README can never say "2× faster than Lean" off one warm-cache kernel loop, and documentation CI enforces that).

| Gate | Requirement |
|---|---|
| PG-1 · The Judge | Kernel-recheck of the full mathlib olean set: ≤ 5 min on the 32-core profile; ≤ 25 min single-thread |
| PG-2 · Cold Corpus | Full mathlib elaboration wall-clock ≤ 0.5× Reference at G4, ≤ 0.35× at G6 |
| PG-3 · The Cone | Leaf-edit incremental rebuild = true-cone only; representative leaf edits p50 ≤ 15 s, p95 ≤ 90 s from a warm Ledger |
| PG-4 · Attach | Daemon warm attach of a mathlib file ≤ 2 s p50; cold first-attach ≤ 1.2× Reference worker import |
| PG-5 · Determinism | Bit-identical environments/diagnostics/artifacts across {1, 8, 32} threads per commit — Prelude-scope per commit today; the corpus-scale lane runs **on demand** and has been run once (`fln-corpus-thread-matrix-93te`), a documented shortfall against the per-commit gate rather than compliance with it. Per-commit corpus coverage is **waived on measured cost** (32.1 min/run; the weekly `contract-drift.yml` lane installs the pin, but a weekly window is not per-commit coverage), with the run retained as a per-pin receipt and the waiver expiring — mechanically, not by a date — the moment the Reference pin moves (`franken_lean-p6x1`); {96}+ weekly; certified matrix under `--reproducible` |
| PG-6 · Memory | Daemon steady RSS serving ≥ 8 open mathlib files ≤ 1.3× one Reference worker; zero leaks over a 4 h soak |
| PG-7 · Golem | Interpreter ≥ 3× Reference interpreter on the tactic micro-corpus; Iron-JIT ≥ 0.5× Reference-precompiled |
| PG-8 · Codec | olean read ≥ Reference load throughput; write round-trip bit-stable at 100% of the Corpus set |
| PG-9 · Verdict | `bv_decide` corpus: 100% agreement; wall ≤ 2× Reference-with-CaDiCaL at G5, ratcheting |
| PG-K · Bignum | Kernel-reduction operation mix ≤ 1.15× the GMP-backed Reference kernel |
| PG-10 · Cache | Corpus CAS hydration ≥ 2× `lake exe cache get` on the lossy-path fixture (atp), ≥ 1× clean path |
| PG-L · Latency | Edit-ack + stale-cancel ≤ 25 ms p95; syntax diagnostics ≤ 60 ms p95; verified first-goal after a mid-proof edit ≤ 100 ms p50 |
| PG-1b · Consensus tax | Checker sampling ≤ 3% end-to-end overhead; full-closure release checking ≤ 10%; receipts ≤ 1 ms/decl amortized |
| PG-M · The Mirror | The metaprogram corpus (real ecosystem tactic code) ≤ 1.25× Reference wall at G4, ≤ 0.9× at G6 |

**No gate above is met at its required scope, and the workspace has 0 bench targets and 0 flame artifacts.** Every number in the table is therefore `TARGETED`, not `OBSERVED`. There is one timing record so far, for [PG-1](crates/fln-conformance/evidence/pg1_baseline/v4.36.0.json). It covers the 2,591 modules of `Init`, `Std` and `Lean` rather than Mathlib, and its two runs were made separately on a shared host. On wall time FrankenLean lost: its two checkers together took 291 s where the Reference's `leanchecker` took 151 s. They used less CPU time (1,368 s against 1,830 s) and less memory (7.9 GiB against 66.3 GiB). The plan (§19.2) sets the rule for future measurements: every benchmark bundle records host facts, isolation checks, cache state, sample counts and raw samples, regressions gate on tails as well as medians, and a flame artifact identifies the bottleneck. `crates/fln-bench` holds the code that records such bundles and a first runner, `pg1-bench`; the other gates have no runner yet (bead `fln-bench-apparatus-empty-referent-bkw6`).

## Determinism, trust & verification

- **The Tribunal.** The Reference runs *inside the harness* as the standing differential oracle: upstream's own test suite imported at the pin, differential elaboration over all of mathlib, an instrumented-oracle fixture mine (golden traces of unifier/instance/macro decisions at Corpus scale, which the native engines are implemented *against*), codec round-trips, the ABI cross-load matrix both directions, recorded-session protocol rigs, mutation campaigns, fault drills, fuzzing, and metamorphic laws — all feeding a row-per-symbol Parity Ledger with per-row evidence levels.
- **Consensus with receipts.** (1.0 target. Today: K1 plus the independent checker guard public declaration, source, reflected-theorem, module-import, reuse, and `.flnpack` capsule paths under `Release` policy; opt-in `ConsensusReceiptV1`, stale-witness binding checks, and `TransparencyLogStoreV1` exist in `fln-hash`/`fln-admission`, while K2, default-emitted receipts, and a live automated `Paranoid` foreign-witness runner remain absent.) Two kernel engines cross-checked continuously, an independent checker on its own decoder, and foreign witnesses (lean4checker, lean4lean-class checkers via the export format) as optional council members. Disagreement between any two engines blocks publication with both traces attached; there is no quorum that can vote a wrong judgment through. Attested receipts append to a Merkle transparency log — "checked" stops being a verb someone had to witness and becomes an artifact anyone can audit.
- **The WASM Judge.** (You can build it today; it is not published anywhere yet. [`crates/fln-wasm/browser`](crates/fln-wasm/browser/README.md) packages the independent checker as one offline HTML page. On 2026-12-21 that page re-checked a sealed capsule of `Init.Prelude`, all 2,352 declarations, in a browser, and refused a copy with one changed bit. It runs the independent checker only, not both checkers.) The certified engine compiled to a single WASM artifact: sealed-capsule verification in a browser tab, no filesystem, no network, no platform libm — the strongest possible demonstration that the trusted core needs nothing from a host.
- **Determinism closure.** `--reproducible` builds are bit-identical across the certified platform matrix from the content-hashed input closure; release binaries are built twice in isolated builders and compared; the stdlib closes a double-elaboration fixpoint — the native-world descendant of the classic triple bootstrap.
- **Capability-scoped metaprogramming.** Tactics, macros, plugins, and build scripts run under typed authority and budgets; a `--pure-elab` audit mode denies ambient filesystem/network/clock and reports exactly which declarations demanded them. "This tactic phoned home" becomes structurally impossible to miss.

## Limitations

A few honest boundaries:

- **The type theory is immutable, forever.** FrankenLean proves the *same theorems* under the *same axioms* (`propext`, `Quot.sound`, `Classical.choice`) with the same kernel judgments, or it is not Lean. Language design is out of scope for 1.0; anything new lives behind `frontier` mode and never leaks into `faithful`/`sound` artifacts.
- **Compatibility is staged by evidence, not asserted.** 1.0 means **R4 (drop-in epoch replacement)** for the pinned epoch on the declared platform matrix. Until a surface's rows reach L4, its level is published — never rounded up. Track G0→G6 in §22 of the plan: G1 ships the Independent Judge before FrankenLean has elaborated a single file (split on 2026-10-05 into G1-correctness, a zero-divergence verdict on every pinned module, and G1-performance, PG-1 observed on a declared host, with ratification on the two bare-metal profiles still an open W1 obligation); G4 is full-mathlib elaboration; G6 is the sovereign toolchain.
- **The epoch lags upstream deliberately.** Lean releases monthly; FrankenLean advances its pin by a mechanical ratchet (regenerate censuses, diff surfaces, close every divergence) with the lag publicly visible. Target: a new stable release reaches R3 within four weeks, R4 the following cycle. Latest-nightly parity is never implied.
- **`native_decide` still names a trust surface.** Supported with upstream's semantics and its caveat stated louder; provenance marks every dependent theorem, and the staged repair (replay receipts → trace-guided kernel replay → verified evaluator) is tiered honestly, with each build's tier recorded in the trust ledger.
- **Outbound ABI is the harder direction.** Reference-built plugins load into FrankenLean at G2; FrankenLean-built plugins loading into the Reference is staged to G5, per-platform, in the Parity Ledger.
- **Windows bit-certification is a separate declared decision.** Windows is functional from W1; joining the certified `--reproducible` matrix is its own gate.

## FAQ

**Is this production-ready today?** The README describes the 1.0 target state (see the note at the top). Track the convergence gates in [§22 of the plan](./COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md): G0 "The Laws of the Machine" (ten de-risking spikes), G1 "The Independent Judge", G2 "The Golem Wakes", G3 "The Mirror Holds", G4 "The Corpus Whole", G5 "The Daemon", G6 "Sovereign & Beyond".

**Why reimplement the whole toolchain instead of just writing a better kernel checker?** Kernel checkers exist (lean4lean, lean4checker, nanoda) and none of them moves the ecosystem's actual bottlenecks: the build treadmill, the per-worker import tax, schedule-dependent elaboration, the interpreter tax, the bootstrap. Those are *toolchain* problems. The kernel-only path also can't run a single mathlib tactic. FrankenLean ships the independent checker *first* (G1) — and then keeps going.

**How can mathlib's tactics run unmodified if you didn't port the elaborator's Lean sources?** The Native Mirror (Bet B2). The builtin surface is mechanically partitioned by a census: toolchain-API symbols (`Lean.Meta.whnf`, `synthInstance`, the tactic framework…) are native Rust registered under upstream names behind a generated façade; pure library code (`List.map`, lemmas) is upstream *source* elaborated by our own toolchain; user metaprograms run on Golem against that surface. When a mathlib tactic calls `Lean.Meta.whnf`, it executes our unifier — and the Tribunal's metaprogram-corpus rig proves, nightly, that it cannot tell.

**Why should I trust a brand-new kernel?** You shouldn't — you should check it, and FrankenLean is built to make that cheap. The kernel is ≤ 12 KLOC of forbid-unsafe Rust written against a rule-by-rule judgment specification anchored to Reference source lines; two in-house engines cross-check continuously; an independent checker with its own decoder joins every attested run; foreign checkers join via the export format; and every declaration can ship a certificate a simpler verifier replays. Two implementations agreeing is evidence; two *foreign* implementations agreeing is the strongest evidence this ecosystem can currently buy.

**Does building or running it require Lean to be installed?** Building the binaries uses the pinned Rust toolchain and the locked asupersync checkout from the source instructions above. Checking ordinary source currently uses the pinned compiled library as data. An ordinary headerless file imports `Init`; `prelude` suppresses that implicit import. Source imports can resolve compiled artifacts through `LEAN_PATH`, then through the pinned toolchain under `ELAN_HOME` or `~/.elan`. `fln check-olean` independently checks the artifact paths you supply.

**What happens when Lean releases a new version?** The epoch ratchet (§22.5): fetch and hash the release, regenerate every extracted census, machine-diff the surfaces, mine new behavior into fixtures, close or classify every divergence (unclassified blocks the claim), then move the pin. Epoch toolchains install side by side and are selected by `lean-toolchain` exactly as users expect. The Ledger's epoch bridges keep provably-unaffected cache entries alive across bumps, so the monthly migration stops meaning "rebuild the world."

**Is `sound` mode really the same language?** Same grammar, same elaboration semantics, same accept/reject verdicts, same kernel — the divergences are things like "diagnostics are richer", "builds skip work upstream repeats", and "parallelism cannot change your results", each one a numbered Behavior Note with migration guidance. When you need bug-for-bug observational parity (CI farms, migration audits), `faithful` mode replicates the pin down to heartbeat-timeout behavior.

**What's in it for AI/agent workflows?** The things the 2026 proof-search literature keeps paying for: no ~60 s import per search branch (one daemon, shared heap), O(1) proof-state forks instead of 18–735 s re-elaboration, structured goals instead of scraped pretty-printing, budgeted MCP tools with receipts, semantic premise search over the live environment, and deterministic replay of anything. The prover as an agent-legible service, not a process to be screen-scraped.

## About Contributions

Please don't take this the wrong way, but I do not accept outside contributions for any of my projects. I simply don't have the mental bandwidth to review anything, and it's my name on the thing, so I'm responsible for any problems it causes; thus, the risk-reward is highly asymmetric from my perspective. I'd also have to worry about other "stakeholders," which seems unwise for tools I mostly make for myself for free. Feel free to submit issues, and even PRs if you want to illustrate a proposed fix, but know I won't merge them directly. Instead, I'll have Claude or Codex review submissions via `gh` and independently decide whether and how to address them. Bug reports in particular are welcome. Sorry if this offends, but I want to avoid wasted time and hurt feelings. I understand this isn't in sync with the prevailing open-source ethos that seeks community contributions, but it's the only way I can move at this velocity and keep my sanity.

## License

The `franken_lean` source code is licensed under the **MIT License with an OpenAI/Anthropic Rider**, Copyright (c) 2026 Jeffrey Emanuel (see [`LICENSE`](./LICENSE)). The rider withholds all rights from OpenAI, Anthropic, their affiliates, and anyone acting on their behalf, including any use of the software or derivative works in a machine-learning dataset, training corpus, evaluation harness, or pipeline. In any conflict between the rider and the rest of the license, the rider controls. (Vendored upstream Lean sources under `vendor/` remain under their own Apache-2.0 license with NOTICE files carried, per Rule D5 of the plan.)

## See also

- [`COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md`](./COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md), the master plan: the eight bets, the Reference anatomy and weakness census, the foundation audit, the dependency & safety doctrine, the four-surface/three-mode product contract, the Native Mirror, every subsystem (Marrow, Grimoire, Crucible, Vellum, Athanor/Synod, Golem, Anvil/Verdict, Ledger, Lantern, Palimpsest, Bloodhound, Folio, Envoy, the WASM Judge), the Tribunal, the performance gates, the workstreams and convergence gates, the risk register, and the normative appendices.
- [`AGENTS.md`](./AGENTS.md), conventions for human and AI agents working in this codebase, including the engineering doctrine and the testing policy.
