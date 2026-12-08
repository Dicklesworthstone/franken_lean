// Run the actual browser host with the native cross-substrate fixtures.
const fs = require("node:fs");
const vm = require("node:vm");
const { webcrypto } = require("node:crypto");
const [wasmPath, ...options] = process.argv.slice(2);
const context = vm.createContext({ self: {}, WebAssembly, Uint8Array, DataView, TextEncoder, Blob, crypto: webcrypto });
vm.runInContext(fs.readFileSync(__dirname + "/worker.js", "utf8"), context);
context.verify(fs.readFileSync(wasmPath), new Blob([fs.readFileSync(0)]), options)
    .then(report => {
        process.stdout.write(report);
        process.exitCode = ["accepted", "rejected", "malformed", "inconclusive"].indexOf(JSON.parse(report).status);
    })
    .catch(error => { console.error(error); process.exitCode = 99; });
