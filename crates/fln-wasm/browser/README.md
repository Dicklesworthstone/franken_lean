# Offline browser Judge

Build the WASI binary from the repository root, then package it with Python 3. The linker option caps WebAssembly linear memory at 512 MiB.

```sh
rustup target add wasm32-wasip1
CARGO_TARGET_WASM32_WASIP1_RUSTFLAGS="-C link-arg=--max-memory=536870912" \
  cargo build --locked --release --target wasm32-wasip1 -p fln-wasm --bin fln-wasm-judge
python3 crates/fln-wasm/browser/package.py \
  target/wasm32-wasip1/release/fln-wasm-judge.wasm judge.html
```

Open `judge.html` directly from disk. Select or drop a sealed `.flnpack` onto the file input, choose a standalone `.olean`, or select its public, server and private parts together in any order, then select **Verify**. The page creates a fresh worker and invokes the same independent-checker CLI as the native build. The downloadable JSON is the verifier's original output, with the four verdict classes and their authority flags. **Cancel**, the two-minute timeout, and worker failures discard the run. The 64 MiB limit applies to the combined selection. Modules with imports require a capsule containing their dependency closure.

The packager prints the SHA-256 of the entire HTML artifact. Compare that digest with one obtained from a trusted builder before opening a distributed copy. The page checks the embedded worker and WASM bytes before each run. All executable assets are embedded and the content security policy disables network access. This build runs the `fln-checker` seat. Two-seat consensus, transparency-log proofs and graph browsing remain open under `fln-wasm-judge-browser-kvj`.

To verify the same standalone three-part module with the WASI or native CLI, pass the byte lengths of the first two parts and stream all three in load order.

```sh
public_bytes=$(wc -c < M.olean)
server_bytes=$(wc -c < M.olean.server)
cat M.olean M.olean.server M.olean.private | fln-wasm-judge --olean-parts "$((public_bytes))" "$((server_bytes))"
```

For the formal offline gate mode (`fln.offline-capsule-judgment/1`) with explicit supported versions, permitted axiom allowlists, recomputed logical roots, statement-identity bindings, and time/memory/reduction budgets, pass `--qualify` (see `docs/OFFLINE_CAPSULE_JUDGE.md`):

```sh
fln-wasm-judge --qualify --standard-axioms --max-memory-bytes 67108864 --max-reductions 1000000 --max-time-ms 30000 < capsule.flnpack
```
