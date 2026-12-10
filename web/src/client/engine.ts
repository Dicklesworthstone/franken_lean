// The page side of the in-browser engine: compile the module once, then run each request as a
// fresh WASI process with its own shared memory and a small pool of thread workers.

export type EngineResult = { code: number; stdout: string; stderr: string; ms: number };

const THREADS = 6;
// The module's shared-memory import: at least 159 pages (its 8 MiB stack and data), at most 16,384
// (1 GiB), as linked. A smaller maximum still links; browsers that cannot reserve 1 GiB of address
// space (some phones) get the next size down.
const INITIAL_PAGES = 256;
const MAXIMUM_PAGES = [16384, 8192, 4096];

const compiled = new Map<string, Promise<WebAssembly.Module>>();
const args0 = (wasm: string) => wasm.split("/").pop()!.replace(/\.wasm.*$/, "");

/** Why the threaded engine cannot run in this page, or "" when it can. */
export function engineUnavailable() {
  if (typeof DecompressionStream !== "function") return "This browser cannot unpack the engine (it lacks DecompressionStream). Recent Chrome, Edge, Firefox and Safari can.";
  if (typeof SharedArrayBuffer === "undefined" || self.crossOriginIsolated !== true)
    return "The engine needs shared memory, which this page was not given here. Recent Chrome, Edge, Firefox and Safari provide it on frankenlean.com.";
  return "";
}

function sharedMemory() {
  for (const maximum of MAXIMUM_PAGES) {
    try {
      return new WebAssembly.Memory({ initial: INITIAL_PAGES, maximum, shared: true });
    } catch (error) {
      // Engines differ in what they throw when the reservation fails (RangeError in Chromium);
      // a TypeError would mean the descriptor itself is wrong, which no smaller size fixes.
      if (error instanceof TypeError || maximum === MAXIMUM_PAGES.at(-1)) throw error;
    }
  }
  throw new Error("unreachable");
}

/** Fetch a gzip-compressed asset and inflate it in the browser, reporting bytes as they arrive. */
export async function fetchGzip(url: string, progress?: (received: number) => void) {
  if (typeof DecompressionStream !== "function") throw new Error("this browser cannot unpack gzip files (it lacks DecompressionStream)");
  const file = url.split("?")[0]!.split("/").pop();
  const response = await fetch(url).catch((error: Error) => {
    throw new Error(`${file} did not download (${error.message})`);
  });
  if (!response.ok || !response.body) throw new Error(`${file} did not load (${response.status})`);
  let received = 0;
  const counted = response.body.pipeThrough(
    new TransformStream<Uint8Array, Uint8Array>({
      transform(chunk, controller) {
        received += chunk.length;
        progress?.(received);
        controller.enqueue(chunk);
      },
    }),
  );
  const bytes = new Uint8Array(await new Response(counted).arrayBuffer());
  // A gzip member starts 1f 8b. Without it, something on the way already decoded the file.
  if (bytes[0] !== 0x1f || bytes[1] !== 0x8b) return bytes;
  return new Uint8Array(await new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream("gzip"))).arrayBuffer());
}

export function loadEngine(wasm: string, progress?: (received: number) => void) {
  if (!compiled.has(wasm)) {
    const loading = fetchGzip(wasm, progress).then((bytes) => WebAssembly.compile(bytes));
    // A failed download is forgotten, so pressing the button again retries it.
    loading.catch(() => compiled.delete(wasm));
    compiled.set(wasm, loading);
  }
  return compiled.get(wasm)!;
}

/** Run one WASI command. `threads` modules get shared memory and a pool of thread workers. */
export async function runEngine(
  wasm: string,
  worker: string,
  args: string[],
  input: Uint8Array,
  { threads = true, timeoutMs = 120_000 } = {},
): Promise<EngineResult> {
  const module = await loadEngine(wasm);
  const pool = threads ? THREADS : 0;
  const memory = threads ? sharedMemory() : undefined;
  const control = threads ? new SharedArrayBuffer(4 * (4 + THREADS * 4)) : new ArrayBuffer(16);
  const workers: Worker[] = [];
  try {
    // One deadline covers the whole request, thread start-up included: a worker that never
    // answers still ends the run.
    return await new Promise<EngineResult>((resolve, reject) => {
      let settled = false;
      const timer = setTimeout(() => fail("the engine ran past its time limit"), timeoutMs);
      function fail(message: string) {
        if (settled) return;
        settled = true;
        clearTimeout(timer);
        reject(new Error(message));
      }
      const faulted = (data: { message?: string; stderr?: string } | undefined, fallback: string) =>
        fail(`${data?.message || fallback}\n${data?.stderr ?? ""}`.trim());
      // A worker script that fails to load fires a plain Event with no message.
      const died = (e: Event, who: string) => fail((e as ErrorEvent).message || `the ${who} worker did not start`);
      function startProcess() {
        if (settled) return; // a late "ready" after a failure starts nothing
        const main = new Worker(worker, { type: "module", name: "fln-process" });
        workers.push(main);
        main.onerror = (e) => died(e, "engine's");
        main.onmessageerror = () => fail("the engine's worker could not read its message");
        main.onmessage = (e) => {
          if (e.data?.type !== "done") return faulted(e.data, "engine fault");
          if (settled) return;
          settled = true;
          clearTimeout(timer);
          resolve(e.data as EngineResult);
        };
        main.postMessage({ type: "init", role: "process", module, memory, control, slot: -1, slots: pool, args: [args0(wasm), ...args], input });
      }
      let ready = 0;
      for (let slot = 0; slot < pool; slot++) {
        const w = new Worker(worker, { type: "module", name: `fln-thread-${slot}` });
        workers.push(w);
        // The process starts once every thread is waiting; a thread that traps cannot be joined,
        // so its fault, before or after that, ends the whole request.
        w.onmessage = (e) => {
          if (e.data?.type !== "ready") return faulted(e.data, "thread fault");
          if (++ready === pool) startProcess();
        };
        w.onerror = (e) => died(e, "thread");
        w.onmessageerror = () => fail("a thread worker could not read its message");
        w.postMessage({ type: "init", role: "thread", module, memory, control, slot, slots: pool, args: [] });
      }
      if (pool === 0) startProcess();
    });
  } finally {
    for (const w of workers) w.terminate();
  }
}
