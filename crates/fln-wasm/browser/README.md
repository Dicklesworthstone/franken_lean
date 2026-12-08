# Offline browser Judge

Build the WASI binary from the repository root, then package it with Python 3. The linker option caps WebAssembly linear memory at 512 MiB.

```sh
rustup target add wasm32-wasip1
CARGO_TARGET_WASM32_WASIP1_RUSTFLAGS="-C link-arg=--max-memory=536870912" \
  cargo build --locked --release --target wasm32-wasip1 -p fln-wasm --bin fln-wasm-judge
python3 crates/fln-wasm/browser/package.py \
  target/wasm32-wasip1/release/fln-wasm-judge.wasm judge.html
```

Open `judge.html` directly from disk. Select or drop a sealed `.flnpack` onto the file input, or choose a standalone public `.olean`, then select **Verify**. The page creates a fresh worker and invokes the same independent-checker CLI as the native build. The downloadable JSON is the verifier's original output, with the four verdict classes and their authority flags. **Cancel**, the two-minute timeout, and worker failures discard the run. Inputs are limited to 64 MiB.

The packager prints the SHA-256 of the entire HTML artifact. Compare that digest with one obtained from a trusted builder before opening a distributed copy. The page checks the embedded worker and WASM bytes before each run. All executable assets are embedded and the content security policy disables network access. This build runs the `fln-checker` seat. Two-seat consensus, transparency-log proofs and graph browsing remain open under `fln-wasm-judge-browser-kvj`.
