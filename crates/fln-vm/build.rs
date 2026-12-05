#![forbid(unsafe_code)]

fn main() {
    // Export `fln-unsafe-abi`'s `lean_*` symbols in `fln-vm` integration test
    // binaries so Reference-built Lean plugins loaded via `dlopen(..., RTLD_NOW)`
    // bind directly against our in-process ABI exports (bead franken_lean-z8j.1.24).
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux") {
        println!("cargo:rustc-link-arg-tests=-rdynamic");
    }
}
