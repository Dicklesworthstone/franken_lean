// The page side of the in-browser engine: compile the module once, then run each request as a
// fresh WASI process with its own shared memory and a small pool of thread workers.

export type EngineResult = { code: number; stdout: string; stderr: string; ms: number };

const THREADS = 6;
// The module's shared-memory import: at least 48 pages, at most 16,384 (1 GiB), as linked.
const MEMORY = { initial: 256, maximum: 16384, shared: true } as const;

const compiled = new Map<string, Promise<WebAssembly.Module>>();
const args0 = (wasm: string) => wasm.split("/").pop()!.replace(/\.wasm.*$/, "");

export const engineAvailable = () => typeof SharedArrayBuffer !== "undefined" && self.crossOriginIsolated === true;

/** Fetch a gzip-compressed asset and inflate it in the browser, reporting bytes as they arrive. */
export async function fetchGzip(url: string, progress?: (received: number) => void) {
  const response = await fetch(url);
  if (!response.ok || !response.body) throw new Error(`${url.split("?")[0]} did not load (${response.status})`);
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
  const memory = threads ? new WebAssembly.Memory(MEMORY) : undefined;
  const control = threads ? new SharedArrayBuffer(4 * (4 + THREADS * 4)) : new ArrayBuffer(16);
  const workers: Worker[] = [];
  const stop = () => workers.forEach((w) => w.terminate());
  try {
    const ready = Array.from({ length: pool }, (_, slot) => {
      const w = new Worker(worker, { type: "module", name: `fln-thread-${slot}` });
      workers.push(w);
      return new Promise<void>((resolve, reject) => {
        w.onmessage = (e) => (e.data?.type === "ready" ? resolve() : reject(new Error(e.data?.message ?? "thread fault")));
        w.onerror = (e) => reject(new Error(e.message));
        w.postMessage({ type: "init", role: "thread", module, memory, control, slot, slots: pool, args: [] });
      });
    });
    await Promise.all(ready);
    return await new Promise<EngineResult>((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error("the engine ran past its time limit")), timeoutMs);
      const fail = (message: string) => {
        clearTimeout(timer);
        reject(new Error(message));
      };
      // A thread that traps cannot be joined, so its fault ends the whole request.
      for (const w of workers) w.onmessage = (e) => e.data?.type === "fault" && fail(`${e.data.message}\n${e.data.stderr ?? ""}`.trim());
      const main = new Worker(worker, { type: "module", name: "fln-process" });
      workers.push(main);
      main.onerror = (e) => fail(e.message);
      main.onmessage = (e) => {
        clearTimeout(timer);
        if (e.data?.type === "done") resolve(e.data as EngineResult);
        else reject(new Error(`${e.data?.message ?? "engine fault"}\n${e.data?.stderr ?? ""}`.trim()));
      };
      main.postMessage({ type: "init", role: "process", module, memory, control, slot: -1, slots: pool, args: [args0(wasm), ...args], input });
    });
  } finally {
    stop();
  }
}
