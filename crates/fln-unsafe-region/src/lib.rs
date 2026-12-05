//! **fln-unsafe-region** — Marrow's region boundary crate — mmap and arena primitives beyond what asupersync region heaps provide: compacted-region mappings, sealing, page facts (plan §6.4, D3).
//!
//! D3 boundary crate: `unsafe` is permitted here ONLY at narrowly scoped
//! `#[allow(unsafe_code)]` sites, each carrying a `// UNSAFE-LEDGER: FLN-UL-NNNN`
//! marker and a matching row in `ci/UNSAFE_LEDGER.txt`. Every public item
//! carries a reviewed `ci/BOUNDARY_API.txt` row (the no-admission export
//! covenant, FLN-STRUCT-022/025). This crate must never depend on
//! `fln-kernel` or `fln-checker` (D3 law a).
//!
//! Bead fln-wgp (slice 1): [`mapping::RegionMapping`] — private copy-on-write
//! file mappings via raw Linux syscalls, macOS `libSystem` `mmap`, native
//! Windows file views, or a 64 KiB-aligned allocator-backed `wasm32` fallback.
//! Native OS backends preserve the non-replacing at-base fast path and
//! kernel-enforced read-only sealing; `wasm32` preserves layout alignment,
//! relocation fallback, and safe API sealing without `mmap`. Page facts come
//! from the platform. The safe relocation engine that drives these mappings
//! lives in `fln-rt::region`.

#![deny(unsafe_code)]
// D3's SAFETY-note half, enforced here because this crate's library is clean
// (FLN-STRUCT-040). Scope note: a crate-root lint does not reach `examples/`, and
// examples/region_trap_probe.rs still has one undocumented block, tracked on bead
// franken_lean-d3-safety-note-unenforced-cdbg.
#![deny(clippy::undocumented_unsafe_blocks)]

// Region images use the certified little-endian object layout. Linux, macOS,
// and Windows have separate ledgered mapping primitives; wasm32 uses a
// 64 KiB-aligned allocator-backed fallback with no mmap.
#[cfg(not(any(
    all(
        any(target_os = "linux", target_os = "macos", target_os = "windows"),
        target_pointer_width = "64",
        target_endian = "little",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(target_arch = "wasm32", target_endian = "little"),
)))]
compile_error!(
    "fln-unsafe-region requires 64-bit little-endian Linux/macOS/Windows on \
     x86_64/aarch64, or little-endian wasm32; other platforms need their own \
     ledgered mapping primitives"
);

#[cfg(target_os = "macos")]
mod macos;
pub mod mapping;
#[cfg(target_os = "linux")]
mod sys;
#[cfg(target_arch = "wasm32")]
mod wasm;
#[cfg(target_os = "windows")]
mod windows;

#[cfg(test)]
mod tests;
