# Intellectual Property, Patent Audit & Clean-Room Provenance (`LEGAL.md`)

> Maintained under FrankenLean's Evidence-Native Engineering discipline (`U8`, Alien-Graveyard §16.8).
> This document records patent/IPR status and clean-room provenance for every algorithmic primitive
> adopted in FrankenLean. It is an engineering provenance audit, **not** formal legal advice;
> downstream commercial redistributors should perform independent counsel review where required.

---

## 1. RFC 6330 RaptorQ Fountain Codes (`atp` CAS Federation & `crates/fln-ledger/src/atp_por.rs`)

- **Standard / Algorithm:** IETF RFC 6330 — *RaptorQ Forward Error Correction Scheme for Object Delivery*
  (Luby, Shokrollahi, Watson, Stockhammer, Minder, August 2011).
- **Patents: not clear. Get counsel's advice before shipping RaptorQ.**
  - RaptorQ was developed by Digital Fountain, later Qualcomm. The method that sets it apart from
    the older Raptor codes, permanent inactivation, is patented separately and later: US 9,419,749 B2
    has a 2009-08-19 priority date, and Google Patents lists it as active with an adjusted expiration
    of 2030-12-05 (read 2026-12-21). It is one of several patents with that title.
  - Qualcomm's patent disclosure for RFC 6330 is IETF IPR 2554. Its license terms were not reviewed here.
  - The status of the older Raptor patents (priority dates around 2003 to 2005) was not checked.
- **What FrankenLean ships:**
  - `crates/fln-ledger/src/atp_por.rs` contains no RaptorQ code. It authenticates symbols with
    domain-separated BLAKE3 Merkle proofs over a GF(256) Cauchy Reed–Solomon codec
    (Blomer et al., 1995). No command uses it yet.
  - The pinned `asupersync` library that `fln` links has a RaptorQ implementation. No FrankenLean
    code calls it.
  - `CacheTransportPolicy` models an HTTPS fallback without erasure coding (planned as
    `--cache-transport https`). The command line has no such flag yet.

---

## 2. Clean-Room & Open-Academic Provenance of All Other Algorithmic Primitives (`U1`–`U8`)

| Primitive | Crate / Module | Academic Source & Year | Source status (no patent search was done) |
|---|---|---|---|
| **S3-FIFO** scan-resistant cache | `crates/fln-core/src/s3_fifo.rs` | Yang et al., *FIFO Queues Are All You Need for Cache Eviction*, SOSP 2023 | Open academic algorithm; clean-room `#![forbid(unsafe_code)]` Rust. |
| **Boehm Seqlock** (`SeqlockWords`) | `crates/fln-core/src/seqlock.rs` | Boehm, *Can Seqlocks Get Along with Programming Language Memory Models?*, MSPC 2012 | Open standard concurrency pattern; clean-room atomic-word Rust. |
| **Left-Right** wait-free reads | `crates/fln-core/src/left_right.rs` | Ramalhete & Correia, *Left-Right: A Concurrency Control Technique with Wait-Free Population Oblivious Reads*, 2015 | Open academic concurrency pattern; safe dual-slot `RwLock` Rust. |
| **LeanStore 1-Bit Swizzle Tag** | `crates/fln-env/src/intern.rs` (`TaggedTermId`) | Leis et al., *LeanStore: In-Memory Data Management Beyond Main Memory*, ICDE 2018 | Open textbook bit-tagging technique. |
| **Bayesian Loss-Matrix Decision Theory** | `franken-decision`, `franken-evidence` (pinned `asupersync` suite) | Berger (1985), Wald (1950) statistical decision theory | Open foundational mathematics; owned FrankenSuite crates. |
| **LDFI** (Lineage-Driven Fault Injection) | `crates/fln-conformance/src/ldfi_synth.rs` | Alvaro, Rosen, Hellerstein, *Lineage-Driven Fault Injection*, SIGMOD 2015 + Sinz (2005) sequential counter | Open academic SAT encoding backed by our own `fln-verdict` CDCL solver. |
| **Hindsight Ring** Logging (`FLNHIND1`) | `crates/fln-core/src/hindsight.rs`, `crates/fln-trace/src/hindsight_bundle.rs` | Zhang et al., *Hindsight: Always-On Tracing*, NSDI 2023 + FIPS 180-4 SHA-256 | Open academic ring-buffer design; FIPS 180-4 public standard. |
| **Lyapunov Barrier Certificates** | `crates/fln-core/src/divergence_barrier.rs` | Prajna & Jadbabaie, HSCC 2004 | Open control-theory mathematics. |
| **Schwartz–Zippel** + Horner Certificates | `crates/fln-anvil/src/{poly_fingerprint,ring_cert}.rs` | Schwartz (1980), Zippel (1979), Horner (1819) | Open foundational algebra. |
| **Persistent 32-Way HAMT + Merkle Digest** | `crates/fln-env/src/pmap.rs` | Bagwell (2001) HAMT + Merkle (1979) hash trees + BLAKE3 (CC0 / Apache-2.0) | Open foundational data structures; BLAKE3 is CC0 / Apache-2.0. |
| **1-WL Color Refinement + VOI Ranking** | `crates/fln-mcp/src/cycle_voi.rs` | Weisfeiler–Leman (1968), Howard (1966) Value of Information | Open classical graph isomorphism & decision theory. |
| **Proof-Carrying Translation Validation** | `crates/fln-comp/src/tv_cert.rs` | Necula, *Translation Validation for an Optimizing Compiler*, PLDI 2000 | Open academic verification technique. |
| **Merkle Proofs of Retrievability (PoR)** | `crates/fln-ledger/src/atp_por.rs` | Juels & Kaliski, CCS 2007; Shacham & Waters, ASIACRYPT 2008 | Open academic cryptographic protocol. |
