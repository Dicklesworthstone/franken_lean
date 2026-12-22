// A fresh worker hosts one run of the independent verifier. Its WASI handles
// are a read-only input buffer and two bounded output streams.
async function verify(moduleBytes, file, options) {
    const maxBytes = 64 * 1024 * 1024;
    if (file.size > maxBytes) throw new Error("Input exceeds the 64 MiB browser budget.");
    const input = new Uint8Array(await file.arrayBuffer());
    const encoder = new TextEncoder();
    const args = ["fln-wasm-judge", ...options]
        .map(s => encoder.encode(s + "\0"));
    const output = [[], []];
    let outputSize = 0;
    let offset = 0;
    let memory;
    const bytes = () => new Uint8Array(memory.buffer);
    const view = () => new DataView(memory.buffer);
    const put = (p, value) => view().setUint32(p, value, true);
    const get = p => view().getUint32(p, true);
    const exited = {};
    let code = 0;
    const wasi = {
        args_sizes_get(count, size) {
            put(count, args.length);
            put(size, args.reduce((n, arg) => n + arg.length, 0));
            return 0;
        },
        args_get(argv, buffer) {
            for (const arg of args) {
                put(argv, buffer);
                bytes().set(arg, buffer);
                argv += 4;
                buffer += arg.length;
            }
            return 0;
        },
        environ_sizes_get(count, size) { put(count, 0); put(size, 0); return 0; },
        environ_get() { return 0; },
        fd_read(fd, iov, count, result) {
            if (fd !== 0) return 8; // BADF
            const start = offset;
            for (let i = 0; i < count && offset < input.length; i++) {
                const p = iov + 8 * i;
                const n = Math.min(get(p + 4), input.length - offset);
                bytes().set(input.subarray(offset, offset + n), get(p));
                offset += n;
            }
            put(result, offset - start);
            return 0;
        },
        fd_write(fd, iov, count, result) {
            if (fd !== 1 && fd !== 2) return 8;
            let written = 0;
            for (let i = 0; i < count; i++) {
                const p = iov + 8 * i, start = get(p), length = get(p + 4);
                outputSize += length;
                if (outputSize > 4 * 1024 * 1024) throw new Error("Verifier output exceeded 4 MiB.");
                output[fd - 1].push(bytes().slice(start, start + length));
                written += length;
            }
            put(result, written);
            return 0;
        },
        // Monotonic/realtime wall clock for explicit --max-time-ms budgets only.
        clock_time_get(clockId, _precision, outPtr) {
            if (clockId !== 0 && clockId !== 1) return 28; // EINVAL
            const nowNs = BigInt(Math.floor(Date.now())) * 1_000_000n;
            view().setBigUint64(outPtr, nowNs, true);
            return 0;
        },
        // The worker runs one guest synchronously and has no peer WASI threads.
        sched_yield() { return 0; },
        random_get(p, n) {
            for (let i = 0; i < n; i += 65536)
                crypto.getRandomValues(bytes().subarray(p + i, p + Math.min(n, i + 65536)));
            return 0;
        },
        proc_exit(status) { code = status; throw exited; },
    };
    // Link unused standard-library services, and stop if the guest requests one.
    const module = await WebAssembly.compile(moduleBytes);
    for (const entry of WebAssembly.Module.imports(module)) {
        if (entry.module !== "wasi_snapshot_preview1" || entry.kind !== "function")
            throw new Error("Unexpected verifier import: " + entry.module + "." + entry.name);
        if (!Object.hasOwn(wasi, entry.name)) {
            wasi[entry.name] = () => { throw new Error("Unsupported WASI service: " + entry.name); };
        }
    }
    const instance = await WebAssembly.instantiate(module, { wasi_snapshot_preview1: wasi });
    memory = instance.exports.memory;
    try { instance.exports._start(); }
    catch (error) { if (error !== exited) throw error; }
    const reportText = await new Blob(output[0]).text();
    const report = JSON.parse(reportText);
    if (!Number.isInteger(code) || code < 0 || code > 3)
        throw new Error("Verifier exited with out-of-range status: " + code);
    if (report.schema === "fln.wasm-judge-verdict/1") {
        const statuses = ["accepted", "rejected", "malformed", "inconclusive"];
        if (report.status !== statuses[code] ||
            report.accepted !== (code === 0) || report.authority !== (code < 2))
            throw new Error("Verifier output disagrees with its exit status or schema.");
    } else if (report.schema === "fln.offline-capsule-judgment/1") {
        const statuses = ["accept", "reject", "unsupported", "inconclusive"];
        if (report.status !== statuses[code] ||
            report.gate_satisfied !== (code === 0) || report.authoritative !== (code < 2))
            throw new Error("Qualified judgment output disagrees with its exit status or schema.");
    } else {
        throw new Error("Unexpected verifier output schema: " + report.schema);
    }
    return reportText;
}

// File selection order is a property of the file picker, not the region chain.
function selectInput(files) {
    if (files.length === 1) {
        const file = files[0];
        const name = file.name.toLowerCase();
        if (!name.endsWith(".olean.server") && !name.endsWith(".olean.private"))
            return { file, options: [name.endsWith(".olean") ? "--olean" : "--flnpack"] };
    }
    if (files.length === 3) {
        const exported = files.find(f => f.name.endsWith(".olean"));
        const server = exported && files.find(f => f.name === exported.name + ".server");
        const privatePart = exported && files.find(f => f.name === exported.name + ".private");
        if (exported && server && privatePart) {
            return {
                file: new Blob([exported, server, privatePart]),
                options: ["--olean-parts", String(exported.size), String(server.size)],
            };
        }
    }
    throw new Error("Select one capsule or module, or the matching .olean, .olean.server and .olean.private files.");
}

self.onmessage = async ({ data }) => {
    try {
        const { file, options } = selectInput(data.files);
        options.push("--max-payload-bytes", String(64 * 1024 * 1024));
        self.postMessage({ report: await verify(data.core, file, options) });
    } catch (error) {
        self.postMessage({ error: String(error.message || error) });
    }
};
