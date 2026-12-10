/**
 * The playground: Lean source in, one verdict per command out, computed by FrankenLean's own
 * parser, elaborator and kernel compiled to WebAssembly and running in this tab.
 */
import { engineUnavailable, loadEngine, runEngine } from "../client/engine";
import { wireSeg } from "./seg";

interface Tree {
  k?: string;
  c?: Tree[];
  a?: string;
  i?: string;
}
interface Command {
  offset: number;
  length: number;
  text: string;
  status: "accepted" | "refused";
  name?: string;
  kind?: string;
  type?: string;
  value?: string;
  uses?: string[];
  steps?: number;
  depth?: number;
  parseMicros?: number;
  checkMicros?: number;
  tree?: Tree;
  error?: string;
}
interface Output {
  ok: boolean;
  seedDeclarations: number;
  seedMicros: number;
  totalMicros: number;
  commands: Command[];
  error?: string;
}

const el = <K extends keyof HTMLElementTagNameMap>(tag: K, cls?: string, text?: string) => {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text !== undefined) e.textContent = text;
  return e;
};
const ms = (us: number) => (us >= 1e5 ? `${(us / 1e6).toFixed(2)} s` : us >= 1000 ? `${(us / 1000).toFixed(1)} ms` : `${us} µs`);
const mb = (bytes: number) => `${(bytes / 1048576).toFixed(1)} MB`;

/** Commands that set up a file rather than declare anything; the playground reads declarations only. */
const SETUP = /^\s*(universe|variable|open|namespace|section|end|set_option|import)\b/;

/** Words for the refusal variants the examples can reach; anything else is named by its innermost variant. */
function explain(error: string, text: string): string {
  if (SETUP.test(text))
    return "Refused. The playground checks declarations one at a time, so file-level commands like this one are outside it. Universe parameters can go on the declaration itself, as in def f.{u}.";
  const parse = error.match(/^Parse\(.*?BytePos\((\d+)\).*?unexpected: "([^"]*)"(?:, expected: \[([^\]]*)\])?/s);
  if (parse) {
    const want = (parse[3] ?? "")
      .split(",")
      .map((w) => w.trim().replace(/^"|"$/g, ""))
      .filter(Boolean);
    return `Refused. Vellum stopped at byte ${parse[1]} of this command: ${parse[2]}${want.length ? `, where it expected ${want.slice(0, 4).join(" or ")}` : ""}.`;
  }
  const steps = error.match(/steps_used: (\d+)/)?.[1];
  if (error.includes("NotDefEq"))
    return `Rejected. The proof term does not have the stated type: the conversion check found the two sides not definitionally equal${steps ? ` after ${steps} steps` : ""}.`;
  if (error.includes("NotDecreasing")) return "Refused. The elaborator could not show that this recursion terminates.";
  if (error.includes("UnknownMemberConstant") || error.includes("UnknownConstant")) {
    const parts = [...error.matchAll(/component: "([^"]+)"/g)].map((m) => m[1]);
    return `Refused. ${parts.length ? `\`${parts.join(".")}\`` : "A name"} is not in the environment.`;
  }
  if (error.includes("UnsupportedEquation")) return "Refused. The elaborator could not solve an equation this proof needs.";
  if (error.includes("UnexpectedSyntax")) return "Refused. This kind of command is outside what the playground elaborates.";
  if (error.includes("ExpectedFunction")) return "Refused. A term is applied to arguments, but its type is not a function type.";
  const variants = [...error.matchAll(/([A-Z][A-Za-z]+)\(/g)].map((m) => m[1]!);
  const inner = variants.at(-1) ?? error.split(/[({ ]/)[0]!;
  return `Refused: ${inner.replace(/([a-z])([A-Z])/g, "$1 $2").toLowerCase()}.`;
}

/** The syntax tree, folded: empty `null` nodes vanish and single-child chains read as one line. */
function tree(node: Tree, depth = 0): HTMLElement | null {
  if (node.i !== undefined) return el("span", "t-id", node.i);
  if (node.a !== undefined) return el("span", "t-atom", node.a);
  const kids = (node.c ?? []).map((c) => tree(c, depth + 1)).filter((x): x is HTMLElement => !!x);
  if (node.k === "null") {
    if (kids.length === 0) return null;
    if (kids.length === 1) return kids[0]!;
  }
  const li = el("details", "t-node");
  if (depth < 3) li.open = true;
  const head = el("summary");
  head.append(el("span", "t-kind", node.k === "null" ? "·" : (node.k ?? "")));
  // Leaves sit on the summary line, so a node like `term_+_ n + n` reads in one row.
  const leaves = kids.every((k) => !k.classList.contains("t-node"));
  if (leaves) {
    for (const k of kids) head.append(" ", k);
    li.append(head);
    li.classList.add("t-leafy");
    return li;
  }
  li.append(head);
  const body = el("div", "t-kids");
  for (const k of kids) {
    if (k.classList.contains("t-node")) body.append(k);
    else {
      const row = el("div", "t-row");
      row.append(k);
      body.append(row);
    }
  }
  li.append(body);
  return li;
}

/** A refused command has no name in the output, so read it from the source, past any comments. */
function declared(text: string) {
  const line = text.split("\n").find((l) => l.trim() && !l.trim().startsWith("--")) ?? text;
  const name = line.match(/^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|instance|example|structure|inductive|class)\s+([^\s:(\[{]+)/)?.[1];
  return name ?? line.trim().slice(0, 60);
}

function card(c: Command, index: number) {
  const ok = c.status === "accepted";
  const box = el("article", `pc ${ok ? "ok" : "no"}`);
  box.style.setProperty("--i", String(index));
  const top = el("header", "pc-top");
  const badge = el("span", "pc-badge", ok ? "Accepted" : "Refused");
  top.append(badge);
  if (c.kind) top.append(el("span", "pc-kind", c.kind));
  top.append(el("code", "pc-name", c.name ?? declared(c.text)));
  if (c.checkMicros !== undefined) top.append(el("span", "pc-time num", ms((c.parseMicros ?? 0) + c.checkMicros)));
  box.append(top);

  if (ok) {
    const facts = el("dl", "pc-facts");
    const row = (k: string, v: string | Node) => {
      const d = el("div");
      d.append(el("dt", undefined, k));
      const dd = el("dd");
      dd.append(v);
      d.append(dd);
      facts.append(d);
    };
    if (c.type) row("Type", el("code", undefined, c.type));
    if (c.value) row("Kernel term", el("code", "pc-term", c.value));
    if (c.uses?.length) {
      const u = el("span", "pc-uses");
      for (const name of c.uses) u.append(el("code", undefined, name));
      row("Rests on", u);
    }
    box.append(facts);
    const meta = el("p", "pc-meta");
    meta.textContent = `Parse ${ms(c.parseMicros ?? 0)} · elaborate and check ${ms(c.checkMicros ?? 0)}${c.steps !== undefined ? ` · ${c.steps.toLocaleString("en-US")} kernel steps` : ""}`;
    box.append(meta);
  } else {
    box.append(el("p", "pc-why", explain(c.error ?? "", c.text)));
  }
  const more = el("details", "pc-more");
  more.append(el("summary", undefined, ok && c.tree ? "Syntax tree" : "Details"));
  if (c.tree) {
    const t = tree(c.tree);
    if (t) more.append(t);
  }
  if (c.error) more.append(el("pre", "pc-raw", c.error));
  box.append(more);
  return box;
}

export default function playground(root: HTMLElement) {
  const engine = root.dataset.engine!;
  const worker = root.dataset.worker!;
  const source = root.querySelector<HTMLTextAreaElement>("textarea")!;
  const run = root.querySelector<HTMLButtonElement>("[data-run]")!;
  const state = root.querySelector<HTMLElement>("[data-state]")!;
  const results = root.querySelector<HTMLElement>("[data-results]")!;
  const examples = new Map(
    [...root.querySelector<HTMLTemplateElement>("template#examples")!.content.querySelectorAll<HTMLElement>("[data-example]")].map((p) => [
      p.dataset.example!,
      p.textContent ?? "",
    ]),
  );

  const unavailable = engineUnavailable();
  if (unavailable) {
    run.disabled = true;
    state.textContent = unavailable;
    return;
  }

  wireSeg(root, "example", (v) => {
    source.value = examples.get(v) ?? "";
    void check();
  });

  let busy = false;
  let again = false; // the source changed while a check ran, so check again when it ends
  let loaded = false;
  async function check() {
    if (busy) {
      again = true;
      return;
    }
    if (!source.value.trim()) {
      state.textContent = "Write a command first, or pick an example.";
      return;
    }
    busy = true;
    // aria-disabled, not disabled: the button keeps keyboard focus while the check runs.
    run.setAttribute("aria-disabled", "true");
    root.classList.add("busy");
    try {
      if (!loaded) {
        state.textContent = "Downloading the engine…";
        // The byte count climbs on screen; a screen reader hears the line once, not per chunk.
        state.setAttribute("aria-busy", "true");
        try {
          await loadEngine(engine, (n) => (state.textContent = `Downloading the engine: ${mb(n)}`));
        } finally {
          state.removeAttribute("aria-busy");
        }
        loaded = true;
      }
      state.textContent = "Checking…";
      const started = performance.now();
      const result = await runEngine(engine, worker, ["lean"], new TextEncoder().encode(source.value));
      if (!result.stdout.trim()) throw new Error(result.stderr.trim() || `the engine exited ${result.code} without an answer`);
      const out = JSON.parse(result.stdout) as Output;
      if (!out.ok) throw new Error(out.error ?? (result.stderr.trim() || "the engine did not answer"));
      const accepted = out.commands.filter((c) => c.status === "accepted").length;
      results.replaceChildren();
      const sum = el("p", "res-sum");
      sum.append(
        el("b", accepted === out.commands.length ? "g" : "", `${accepted} of ${out.commands.length}`),
        ` ${out.commands.length === 1 ? "command" : "commands"} accepted, in ${ms(out.totalMicros)}, starting from ${out.seedDeclarations} seed declarations.`,
      );
      results.append(sum);
      out.commands.forEach((c, i) => results.append(card(c, i)));
      // The results panel is not a live region (it holds whole term trees); this line carries the verdict.
      state.replaceChildren(el("span", "sr", `${accepted} of ${out.commands.length} accepted. `), `Checked in your browser in ${Math.round(performance.now() - started)} ms.`);
    } catch (error) {
      const stopped = `The engine stopped: ${(error as Error).message}`;
      results.replaceChildren(el("p", "res-error", stopped));
      // The status line is the live one, so it carries the reason too.
      state.replaceChildren(el("span", "sr", `${stopped} `), "Press Check to try again.");
    } finally {
      busy = false;
      run.removeAttribute("aria-disabled");
      root.classList.remove("busy");
    }
    if (again) {
      again = false;
      void check();
    }
  }

  run.addEventListener("click", () => {
    if (!busy) void check();
  });
  source.addEventListener("keydown", (e) => {
    if ((e.ctrlKey || e.metaKey) && e.key === "Enter") {
      e.preventDefault();
      void check();
    }
  });
}
