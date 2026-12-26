//! The admission authority's identity (bead `fln-import-reuse-composes-4ngt`).
//!
//! An import-reuse record says a council admitted a closure once. The identity it is keyed by
//! must change whenever anything that can change an admission verdict changes, and for nothing
//! else. That is this crate plus the dependency closure it compiles against, and the toolchain
//! that compiles them (`code_digest.rs`). `include_*!` sites in the digested code are confined
//! to their crate's own directory, which a test in this crate checks.
#![forbid(unsafe_code)]

#[path = "code_digest.rs"]
mod digest;

fn main() {
    let code = digest::of_this_crate(b"fln.admission-authority/1\0", false);
    println!("cargo:rustc-env=FLN_ADMISSION_AUTHORITY={}", code.digest);
    println!(
        "cargo:rustc-env=FLN_ADMISSION_CLOSURE={}",
        code.closure.join(",")
    );
}
