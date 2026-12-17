// Run the actual browser host with the native cross-substrate fixtures.
const fs = require("node:fs");
const vm = require("node:vm");
const { webcrypto } = require("node:crypto");
const [wasmPath, ...options] = process.argv.slice(2);
const context = vm.createContext({ self: {}, WebAssembly, Uint8Array, DataView, TextEncoder, Blob, crypto: webcrypto });
vm.runInContext(fs.readFileSync(__dirname + "/worker.js", "utf8"), context);
const input = fs.readFileSync(0);
let file = new Blob([input]);
// Route complete split-module selections through the file picker's ordering
// logic too. A truncated stream exercises the CLI's own framing refusal.
if (options[0] === "--olean-parts" && options.length === 3) {
    const publicEnd = Number(options[1]);
    const serverEnd = publicEnd + Number(options[2]);
    if (input.length > serverEnd) {
        const named = (name, bytes) => Object.assign(new Blob([bytes]), { name });
        const parts = [
            named("M.olean.private", input.subarray(serverEnd)),
            named("M.olean", input.subarray(0, publicEnd)),
            named("M.olean.server", input.subarray(publicEnd, serverEnd)),
        ];
        const selected = context.selectInput(parts);
        file = selected.file;
        require("node:assert/strict").deepEqual(Array.from(selected.options), options);
        require("node:assert/strict").throws(() => context.selectInput(parts.slice(1)));
        require("node:assert/strict").throws(() => context.selectInput([parts[1], parts[2], named("N.olean.private", [])]));
    }
}
context.verify(fs.readFileSync(wasmPath), file, options)
    .then(report => {
        process.stdout.write(report);
        const parsed = JSON.parse(report);
        const statuses = parsed.schema === "fln.offline-capsule-judgment/1"
            ? ["accept", "reject", "unsupported", "inconclusive"]
            : ["accepted", "rejected", "malformed", "inconclusive"];
        process.exitCode = statuses.indexOf(parsed.status);
    })
    .catch(error => { console.error(error); process.exitCode = 99; });
