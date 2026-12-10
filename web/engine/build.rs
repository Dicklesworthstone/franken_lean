//! Links the engine with an 8 MiB stack. Rust's wasm targets default to 1 MiB, but the engine
//! budgets admission for a 2 MiB native stack (`Budget::for_stack_bytes` in main.rs), and the
//! per-depth costs behind that budget are native measurements. Without the headroom a deep term
//! could exhaust the wasm stack and trap before the budget returns a typed inconclusive.

fn main() {
    if std::env::var("CARGO_CFG_TARGET_FAMILY").as_deref() == Ok("wasm") {
        println!("cargo:rustc-link-arg-bins=-zstack-size=8388608");
    }
}
