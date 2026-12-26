//! The identity of the code that makes the import world of a source file (bead `fln-1pbj7`).
//!
//! The admission authority decides what an import may declare. Which part of that a file sees,
//! and which metadata comes with it, is decided by this crate and the crates below it. A sealed
//! world is that decision, kept for the next run, so it is worth nothing to a build of other
//! code: it is stored under this digest.
#![forbid(unsafe_code)]

#[path = "../fln-admission/code_digest.rs"]
mod digest;

fn main() {
    let code = digest::of_this_crate(b"fln.import-host/1\0", true);
    println!("cargo:rustc-env=FLN_IMPORT_HOST={}", code.digest);
    println!(
        "cargo:rustc-env=FLN_IMPORT_HOST_CLOSURE={}",
        code.closure.join(",")
    );
}
