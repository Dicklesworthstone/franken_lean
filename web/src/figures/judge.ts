/**
 * The WebAssembly Judge, run in this tab: `crates/fln-wasm` re-verifies a sealed capsule of Lean's
 * core library, refuses the same capsule with one byte changed, and traces any declaration in it
 * down to the axioms it rests on.
 */
import { fetchGzip, loadEngine, runEngine } from "../client/engine";

interface Verdict {
  status: string;
  accepted: boolean;
  authority?: boolean;
  declarations?: number;
  error_kind?: string;
  detail?: string;
}
interface Slice {
  accepted: boolean;
  root: string;
  max_depth_reached: number;
  node_count: number;
  edge_count: number;
  axioms_in_slice: string[];
  nodes: { name: string; module: string; kind: string; depth: number }[];
}
interface Index {
  modules: string[];
  kinds: string[];
  rows: [name: string, module: number, kind: number, deps: string[]][];
}

const el = <K extends keyof HTMLElementTagNameMap>(tag: K, cls?: string, text?: string) => {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text !== undefined) e.textContent = text;
  return e;
};
const mb = (bytes: number) => `${(bytes / 1048576).toFixed(1)} MB`;
const secs = (ms: number) => (ms >= 1000 ? `${(ms / 1000).toFixed(2)} s` : `${Math.round(ms)} ms`);
const count = (k: number, one: string, many = `${one}s`) => `${k.toLocaleString("en-US")} ${k === 1 ? one : many}`;

export default function judge(root: HTMLElement) {
  const wasm = root.dataset.judge!;
  const worker = root.dataset.worker!;
  const capsuleUrl = root.dataset.capsule!;
  const indexUrl = root.dataset.index!;
  const verify = root.querySelector<HTMLButtonElement>("[data-verify]")!;
  const tamper = root.querySelector<HTMLButtonElement>("[data-tamper]")!;
  const step = (name: string) => root.querySelector<HTMLElement>(`[data-step="${name}"]`)!;
  const value = (name: string) => step(name).querySelector<HTMLElement>("[data-v]")!;
  const form = root.querySelector<HTMLFormElement>("[data-ask]")!;
  const input = form.querySelector<HTMLInputElement>("input")!;
  const list = root.querySelector<HTMLDataListElement>("datalist")!;
  const out = root.querySelector<HTMLElement>("[data-ask-out]")!;

  // The Judge and the capsule download once, together, and every run reuses them.
  let bytes: Promise<Uint8Array> | undefined;
  let gotJudge = 0;
  let gotCapsule = 0;
  const showBytes = () => (value("fetch").textContent = mb(gotJudge + gotCapsule));
  function assets() {
    bytes ??= (async () => {
      step("fetch").dataset.s = "run";
      const [capsule] = await Promise.all([
        fetchGzip(capsuleUrl, (n) => {
          gotCapsule = n;
          showBytes();
        }),
        loadEngine(wasm, (n) => {
          gotJudge = n;
          showBytes();
        }),
      ]);
      step("fetch").dataset.s = "ok";
      return capsule;
    })();
    bytes.catch(() => (bytes = undefined));
    return bytes;
  }
  /** Run the Judge and read its JSON answer; a run that printed none fails with what it said instead. */
  const judgeRun = async <T>(args: string[], capsule: Uint8Array) => {
    const started = performance.now();
    const result = await runEngine(wasm, worker, args, capsule, { threads: false });
    const ms = performance.now() - started;
    if (!result.stdout.trim()) throw new Error(result.stderr.trim() || `the Judge exited ${result.code} without an answer`);
    return { answer: JSON.parse(result.stdout) as T, code: result.code, ms };
  };
  const resetRun = () => {
    for (const s of ["check", "verdict"]) {
      step(s).dataset.s = "";
      value(s).textContent = "";
    }
    root.querySelector<HTMLElement>(".judge-note")?.setAttribute("hidden", "");
  };

  function verdict(v: Verdict, ms: number, note?: string) {
    const box = value("verdict");
    box.replaceChildren();
    step("verdict").dataset.s = v.accepted ? "ok" : "no";
    const b = el("b", undefined, v.accepted ? "Accepted" : "Refused");
    box.append(b);
    if (v.accepted) box.append(` · ${count(v.declarations ?? 0, "declaration")}${v.authority ? ", authoritative" : ""}`);
    else box.append(` · ${v.status}${v.error_kind ? `, ${v.error_kind}` : ""}`);
    value("check").textContent = secs(ms);
    step("check").dataset.s = "ok";
    const why = root.querySelector<HTMLElement>(".judge-note") ?? el("p", "judge-note");
    why.textContent = note ?? "";
    why.hidden = !note;
    step("verdict").after(why);
  }

  let running = false;
  const stopped = (message: string) => {
    step("verdict").dataset.s = "no";
    value("verdict").textContent = `The Judge stopped: ${message}`;
  };
  async function guard(task: () => Promise<void>, fail: (message: string) => void = stopped) {
    if (running) return;
    running = true;
    verify.disabled = true;
    tamper.disabled = true;
    root.classList.add("busy");
    try {
      await task();
    } catch (error) {
      fail((error as Error).message);
    } finally {
      running = false;
      verify.disabled = false;
      tamper.disabled = false;
      root.classList.remove("busy");
    }
  }

  verify.addEventListener("click", () =>
    guard(async () => {
      resetRun();
      const capsule = await assets();
      step("check").dataset.s = "run";
      value("check").textContent = "running";
      const { answer, ms } = await judgeRun<Verdict>(["--flnpack"], capsule);
      verdict(answer, ms, "Every declaration re-checked by the independent checker, in your browser.");
    }),
  );

  tamper.addEventListener("click", () =>
    guard(async () => {
      resetRun();
      const capsule = await assets();
      const copy = capsule.slice();
      // Anywhere past the header, so the change is to the content and not to the file's name tag.
      const at = 64 + Math.floor(Math.random() * (copy.length - 128));
      const before = copy[at]!;
      copy[at] = before ^ (1 << Math.floor(Math.random() * 8));
      step("check").dataset.s = "run";
      value("check").textContent = "running";
      const { answer: v, ms } = await judgeRun<Verdict>(["--flnpack"], copy);
      verdict(
        v,
        ms,
        `Byte ${at.toLocaleString("en-US")} of ${capsule.length.toLocaleString("en-US")} flipped from 0x${before.toString(16).padStart(2, "0")} to 0x${copy[at]!.toString(16).padStart(2, "0")}. ${
          v.accepted ? "This copy still verified." : `The Judge's answer: “${v.detail ?? v.status}”. Press Re-verify to check the original again.`
        }`,
      );
    }),
  );

  /* ---------- What does it trust? ---------- */
  let index: Promise<Index> | undefined;
  const names = () => {
    index ??= fetch(indexUrl).then((r) => {
      if (!r.ok) throw new Error(`the index did not load (${r.status})`);
      return r.json() as Promise<Index>;
    });
    return index;
  };
  input.addEventListener("focus", () => void names().catch(() => (index = undefined)), { once: true });
  input.addEventListener("input", async () => {
    const q = input.value.trim().toLowerCase();
    if (q.length < 2) return list.replaceChildren();
    const ix = await names().catch(() => undefined);
    if (!ix) return;
    const hits = ix.rows.filter((r) => r[0].toLowerCase().includes(q) && !r[0].startsWith("_private")).slice(0, 40);
    list.replaceChildren(...hits.map((r) => Object.assign(document.createElement("option"), { value: r[0] })));
  });

  function slice(s: Slice, ms: number) {
    out.replaceChildren();
    const others = s.node_count - 1;
    const axioms = s.axioms_in_slice;
    const lead = el("p", "slice-sum");
    const name = el("code", undefined, s.root);
    if (others === 0) {
      lead.append(name, axioms.includes(s.root) ? " is one of Lean's axioms: it rests on nothing else." : " rests on no other declaration.");
    } else if (axioms.length === 0) {
      lead.append(name, ` rests on ${count(others, "other declaration")}, at most ${count(s.max_depth_reached, "step")} away, and `, el("b", "g", "no axioms at all"), ".");
    } else {
      lead.append(name, ` rests on ${count(others, "other declaration")}, at most ${count(s.max_depth_reached, "step")} away, and `);
      lead.append(`${axioms.length === 1 ? "one axiom" : `${axioms.length} axioms`}: `);
      axioms.forEach((a, i) => {
        if (i) lead.append(", ");
        lead.append(el("code", "ax", a));
      });
      lead.append(".");
    }
    out.append(lead);
    const cols = el("div", "slice");
    for (let d = 0; d <= s.max_depth_reached; d++) {
      const at = s.nodes.filter((x) => x.depth === d);
      const col = el("div", "slice-col");
      col.append(el("p", "micro", d === 0 ? "The declaration" : `${d} ${d === 1 ? "step" : "steps"} · ${at.length}`));
      const ul = el("ul");
      for (const x of at) {
        const li = el("li", `k-${x.kind}`);
        li.title = `${x.kind} in ${x.module}`;
        li.append(el("code", undefined, x.name));
        ul.append(li);
      }
      col.append(ul);
      cols.append(col);
    }
    out.append(cols);
    out.append(el("p", "slice-meta", `Capsule re-verified and the slice traced in ${secs(ms)}, in your browser.`));
  }

  async function ask(name: string) {
    const target = name.trim();
    if (!target) return;
    input.value = target;
    const told = (message: string) => out.replaceChildren(el("p", "ask-hint", `The trace stopped: ${message}`));
    await guard(async () => {
      const ix = await names().catch((e: Error) => {
        index = undefined;
        throw e;
      });
      if (!ix.rows.some((r) => r[0] === target)) {
        out.replaceChildren(el("p", "ask-hint", `There is no declaration named ${target} in the capsule. Names are case-sensitive; the suggestions list the ones that exist.`));
        return;
      }
      out.replaceChildren(el("p", "ask-hint", `Tracing ${target}…`));
      const capsule = await assets();
      const { answer, code, ms } = await judgeRun<Slice>(["--flnpack", "--deps", target], capsule);
      if (code !== 0) throw new Error(`the Judge exited ${code}`);
      slice(answer, ms);
    }, told);
  }
  form.addEventListener("submit", (e) => {
    e.preventDefault();
    void ask(input.value);
  });
  for (const b of root.querySelectorAll<HTMLButtonElement>("[data-name]")) b.addEventListener("click", () => void ask(b.dataset.name!));
}
