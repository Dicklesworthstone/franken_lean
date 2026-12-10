/// <reference lib="webworker" />
// One WASI preview1 process, or one of its threads, for the FrankenLean site engine.
//
// The engine is the real FrankenLean crates compiled to wasm32-wasip1-threads. Its parser and
// elaborator run deep work on helper threads with large stacks, so the page starts one worker
// as the process (it runs `_start`) and a few as threads (they run `wasi_thread_start`). All of
// them share one WebAssembly.Memory. A thread worker waits on its control slot with
// Atomics.waitAsync, so it starts at once while the spawning thread blocks in `join`.

const scope = self as unknown as DedicatedWorkerGlobalScope;

type Init = {
  type: "init";
  role: "process" | "thread";
  module: WebAssembly.Module;
  /** Present for the threaded engine, which imports shared memory; absent for a module that exports its own. */
  memory?: WebAssembly.Memory;
  control: SharedArrayBuffer | ArrayBuffer;
  slot: number;
  slots: number;
  args: string[];
  input?: Uint8Array;
};

// Control layout, Int32 words: [0] next thread id, then per slot [state, tid, arg, unused].
const IDLE = 0;
const ASSIGNED = 1;
const RUNNING = 2;
const slotBase = (slot: number) => 4 + slot * 4;

const ERRNO_SUCCESS = 0;
const ERRNO_BADF = 8;
const ERRNO_NOSYS = 52;
const ERRNO_AGAIN = 6;

class Exit extends Error {
  constructor(readonly code: number) {
    super(`the engine exited with code ${code}`);
  }
}

function host(init: Init, stdout: Uint8Array[], stderr: Uint8Array[]) {
  const ctl = new Int32Array(init.control);
  const state = { memory: init.memory };
  const memory = () => {
    if (!state.memory) throw new Error("the module has no memory yet");
    return state.memory;
  };
  const args = init.args.map((a) => new TextEncoder().encode(`${a}\0`));
  let stdin = init.input ?? new Uint8Array(0);
  const u8 = () => new Uint8Array(memory().buffer);
  const view = () => new DataView(memory().buffer);
  // One monotonic clock for the process and its threads: each worker has its own timeOrigin, but
  // timeOrigin + now() lands on the same timeline in all of them.
  const monotonicMs = () => performance.timeOrigin + performance.now();

  const wasi = {
    args_sizes_get(argc: number, bufSize: number) {
      const v = view();
      v.setUint32(argc, args.length, true);
      v.setUint32(bufSize, args.reduce((s, a) => s + a.length, 0), true);
      return ERRNO_SUCCESS;
    },
    args_get(argv: number, buf: number) {
      const v = view();
      const m = u8();
      let at = buf;
      args.forEach((a, i) => {
        v.setUint32(argv + i * 4, at, true);
        m.set(a, at);
        at += a.length;
      });
      return ERRNO_SUCCESS;
    },
    environ_sizes_get(count: number, size: number) {
      const v = view();
      v.setUint32(count, 0, true);
      v.setUint32(size, 0, true);
      return ERRNO_SUCCESS;
    },
    environ_get() {
      return ERRNO_SUCCESS;
    },
    random_get(buf: number, len: number) {
      // getRandomValues refuses views of shared memory, so fill a private copy.
      const bytes = new Uint8Array(len);
      for (let i = 0; i < len; i += 65536) crypto.getRandomValues(bytes.subarray(i, Math.min(len, i + 65536)));
      u8().set(bytes, buf);
      return ERRNO_SUCCESS;
    },
    clock_time_get(id: number, _precision: bigint, out: number) {
      const ns = id === 0 ? BigInt(Date.now()) * 1_000_000n : BigInt(Math.round(monotonicMs() * 1e6));
      view().setBigUint64(out, ns, true);
      return ERRNO_SUCCESS;
    },
    fd_read(fd: number, iovs: number, count: number, nread: number) {
      if (fd !== 0) return ERRNO_BADF;
      const v = view();
      const m = u8();
      let total = 0;
      for (let i = 0; i < count && stdin.length > 0; i++) {
        const ptr = v.getUint32(iovs + i * 8, true);
        const len = v.getUint32(iovs + i * 8 + 4, true);
        const take = Math.min(len, stdin.length);
        m.set(stdin.subarray(0, take), ptr);
        stdin = stdin.subarray(take);
        total += take;
      }
      v.setUint32(nread, total, true);
      return ERRNO_SUCCESS;
    },
    fd_write(fd: number, iovs: number, count: number, nwritten: number) {
      if (fd !== 1 && fd !== 2) return ERRNO_BADF;
      const v = view();
      const m = u8();
      let total = 0;
      for (let i = 0; i < count; i++) {
        const ptr = v.getUint32(iovs + i * 8, true);
        const len = v.getUint32(iovs + i * 8 + 4, true);
        (fd === 1 ? stdout : stderr).push(m.slice(ptr, ptr + len));
        total += len;
      }
      v.setUint32(nwritten, total, true);
      return ERRNO_SUCCESS;
    },
    proc_exit(code: number): never {
      throw new Exit(code);
    },
    sched_yield() {
      return ERRNO_SUCCESS;
    },
  };

  const spawn = (arg: number) => {
    for (let slot = 0; slot < init.slots; slot++) {
      const base = slotBase(slot);
      if (Atomics.compareExchange(ctl, base, IDLE, ASSIGNED) !== IDLE) continue;
      const tid = Atomics.add(ctl, 0, 1) + 1;
      Atomics.store(ctl, base + 1, tid);
      Atomics.store(ctl, base + 2, arg);
      Atomics.notify(ctl, base);
      return tid;
    }
    return -ERRNO_AGAIN;
  };

  // A call the engine never makes in the browser (files, sockets) answers ENOSYS instead of failing to link.
  const preview1 = new Proxy(wasi as Record<string, unknown>, { get: (t, name: string) => t[name] ?? (() => ERRNO_NOSYS) });
  const imports: WebAssembly.Imports = { wasi_snapshot_preview1: preview1 as WebAssembly.ModuleImports, wasi: { "thread-spawn": spawn } };
  if (init.memory) imports.env = { memory: init.memory };
  return { imports, ctl, adopt: (exported?: WebAssembly.Memory) => (state.memory ??= exported) };
}

function join(chunks: Uint8Array[]) {
  const all = new Uint8Array(chunks.reduce((s, c) => s + c.length, 0));
  let at = 0;
  for (const c of chunks) {
    all.set(c, at);
    at += c.length;
  }
  return new TextDecoder().decode(all);
}

async function waitFor(ctl: Int32Array, index: number, value: number) {
  // Resolve once ctl[index] is no longer `value`.
  while (Atomics.load(ctl, index) === value) {
    const waitAsync = (Atomics as unknown as { waitAsync?: (a: Int32Array, i: number, v: number) => { async: boolean; value: Promise<unknown> | string } }).waitAsync;
    if (waitAsync) {
      const r = waitAsync(ctl, index, value);
      if (r.async) await r.value;
    } else {
      Atomics.wait(ctl, index, value, 4);
      await new Promise((resolve) => setTimeout(resolve, 0));
    }
  }
}

scope.onmessage = async (event: MessageEvent<Init>) => {
  const init = event.data;
  const stdout: Uint8Array[] = [];
  const stderr: Uint8Array[] = [];
  const { imports, ctl, adopt } = host(init, stdout, stderr);
  try {
    const instance = await WebAssembly.instantiate(init.module, imports);
    const exports = instance.exports as {
      _start: () => void;
      wasi_thread_start: (tid: number, arg: number) => void;
      memory?: WebAssembly.Memory;
    };
    adopt(exports.memory);
    if (init.role === "thread") {
      const base = slotBase(init.slot);
      scope.postMessage({ type: "ready" });
      for (;;) {
        await waitFor(ctl, base, IDLE);
        if (Atomics.load(ctl, base) !== ASSIGNED) continue;
        Atomics.store(ctl, base, RUNNING);
        // proc_exit on a helper thread ends the whole process. The process's own output lives in
        // the process worker, out of reach here, so this ends the request as a fault naming the
        // exit code, with only what this thread wrote. The site's engines never exit this way.
        try {
          exports.wasi_thread_start(Atomics.load(ctl, base + 1), Atomics.load(ctl, base + 2));
        } catch (e) {
          if (!(e instanceof Exit)) throw e;
          scope.postMessage({ type: "fault", message: `${e.message} on a helper thread`, stderr: join(stderr) });
          return;
        }
        Atomics.store(ctl, base, IDLE);
        Atomics.notify(ctl, base);
      }
    }
    const started = performance.now();
    let code = 0;
    try {
      exports._start();
    } catch (e) {
      if (!(e instanceof Exit)) throw e;
      code = e.code;
    }
    scope.postMessage({ type: "done", code, stdout: join(stdout), stderr: join(stderr), ms: performance.now() - started });
  } catch (e) {
    scope.postMessage({ type: "fault", message: String(e), stderr: join(stderr) });
  }
};

export {};
