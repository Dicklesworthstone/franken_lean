import {
  atPin,
  capital,
  checkers,
  cli,
  code,
  epochs,
  hms,
  kernel,
  landmarks,
  matrix,
  n,
  parallelStockPeakGiB,
  paths,
  pin,
  reality,
  scorecard,
  stdlib,
  subsystems,
  t2,
} from "./data";
import { chip, copy, cornerFirst, cornerLast, escape, icon, repoUrl, seg, source, terminal, title } from "./parts";

/* ---------- Navigation ---------- */
const NAV: [id: string, label: string, colour: string][] = [
  ["scorecard", "Scorecard", "#4ade80"],
  ["try", "Try it", "#a78bfa"],
  ["toolchain", "Toolchain", "#60a5fa"],
  ["trust", "Trust", "#f472b6"],
  ["scale", "Scale", "#22d3ee"],
  ["agents", "Agents", "#fbbf24"],
];
export const homeNav = NAV.map(
  ([id, label, colour]) =>
    `<a href="#${id}" data-spy="${id}" style="--chapter:${colour}"><span class="joint" aria-hidden="true"></span>${escape(label)}</a>`,
).join("");

/** The in-browser demos' assets and the capsule's own facts, from the build. */
export interface Live {
  engine: string;
  worker: string;
  judge: string;
  capsule: string;
  index: string;
  engineBytes: number;
  capsuleBytes: number;
  /** The Judge and the compressed capsule together, as the page downloads them. */
  downloadBytes: number;
  declarations: number;
  modules: number;
  /** The Lean release the capsule's modules came from, as the engine build recorded it. */
  capsuleRelease: string;
  kinds: [kind: string, count: number][];
}

const x = (v: number) => `${v.toFixed(2)}×`;
const mb = (bytes: number) => `${(bytes / 1048576).toFixed(1)} MB`;
const gb = (bytes: number) => `${(bytes / 1e9).toFixed(1)} GB`;
const million = (v: number) => `${(v / 1e6).toFixed(1)}M`;
/** The kernel's measured size: structure-guard at this commit when the build could run it, else the status check's. */
const kernelLines = kernel.loc ?? reality.kernel.used;
const parserShare = (100 * reality.parser.exact) / reality.parser.total;

/** A section opener in the model of the sibling sites: eyebrow, a heading with one picked-out phrase, a short lede. */
function opener(o: { id: string; eyebrow: string; heading: string; lede: string }) {
  return `<header class="open reveal"><div><p class="eyebrow"><span class="joint" aria-hidden="true"></span>${escape(o.eyebrow)}</p>
<h2 class="d2" id="${o.id}-title">${title(o.heading)}</h2></div><p class="lede">${copy(o.lede)}</p></header>`;
}
const band = (id: string, colour: string, body: string) =>
  `<section class="band" id="${id}" data-chapter="${id}" aria-labelledby="${id}-title" style="--chapter:${colour}"><div class="wrap">${body}</div></section>`;

/* ---------- Hero ---------- */
const longest = Math.max(...landmarks.map((l) => l.stock));
const LABEL: Record<string, string> = {
  euler: "Euler blowup",
  "exotic-sphere": "Exotic four-sphere",
  "navier-stokes-openai": "Navier–Stokes · OpenAI",
  "navier-stokes-alpoge-buckmaster": "Navier–Stokes · Alpöge–Buckmaster",
  "smooth-poincare": "Smooth 4D Poincaré",
  grh: "Generalized Riemann Hypothesis",
};
/** The short name the race and the share card give a landmark. */
export const label = (l: (typeof landmarks)[number]) => LABEL[l.id] ?? l.title;
/** Every axiom any landmark rests on, in Lean's own order; the strip counts them. */
const AXIOM_ORDER = ["propext", "Quot.sound", "Classical.choice"];
const axiomsUsed = [...new Set(landmarks.flatMap((l) => l.axioms))].sort((a, b) => AXIOM_ORDER.indexOf(a) - AXIOM_ORDER.indexOf(b));
if (axiomsUsed.some((a) => !AXIOM_ORDER.includes(a))) throw new Error(`A landmark now rests on another axiom: ${axiomsUsed.join(", ")}`);

const race = () => `
<figure class="race reveal" data-fig="race" aria-labelledby="race-title">
<header class="race-head"><div><p class="micro" id="race-title">Same machine · same .olean files · wall clock</p>
<p class="race-clock"><span class="micro">Elapsed</span> <b class="num" data-clock>${hms(longest)}</b></p></div>
<button type="button" class="btn sm ghost" data-replay>${icon("redo")}<span>Race again</span></button></header>
<ol class="race-rows">${landmarks
  .map(
    (l) => `<li data-stock="${l.stock}" data-fln="${l.fln}"><p class="race-name">${escape(label(l))}</p>
<div class="lane stock"><i style="--w:${((100 * l.stock) / longest).toFixed(2)}%"></i><span class="num">${hms(l.stock)}</span></div>
<div class="lane fln"><i style="--w:${((100 * l.fln) / longest).toFixed(2)}%"></i><span class="num">${hms(l.fln)}</span><b class="gain num">${x(l.speedup)}</b></div></li>`,
  )
  .join("")}</ol>
<footer class="race-foot"><span class="key stock"><i aria-hidden="true"></i>Lean's <code>leanchecker --fresh</code></span><span class="key fln"><i aria-hidden="true"></i>FrankenLean, two kernels, ${scorecard.jobs} jobs</span>
<span class="race-total"><span class="num">${hms(scorecard.stock)}</span>${icon("right")}<b class="num">${hms(scorecard.fln)}</b></span></footer></figure>`;

const hero = () => `
<section class="hero" aria-labelledby="hero-title"><div class="lattice" aria-hidden="true"></div><div class="glow" aria-hidden="true"></div>
<div class="wrap hero-grid"><div class="hero-copy reveal">
<p class="pill"><span class="pill-dot" aria-hidden="true"></span>Lean 4 toolchain<span aria-hidden="true">·</span>memory-safe Rust<span aria-hidden="true">·</span>open source</p>
<h1 class="d1" id="hero-title">${title(`Lean's landmark proofs, *verified ${scorecard.speedup.toFixed(1)}× faster*.`)}</h1>
<p class="lede">${copy(
  `FrankenLean is the Lean 4 toolchain rebuilt from scratch in Rust, reading and writing Lean's own files. Its two independent kernels re-verified ${scorecard.targetsWord} landmark formalizations, from Navier–Stokes blowup to the Generalized Riemann Hypothesis, and reached the same verdict as Lean's own checker on every one.`,
)}</p>
<div class="cta"><a class="btn go" href="#scorecard">See the scorecard${icon("down")}</a><a class="btn" href="#try">Run it in your browser${icon("right")}</a><a class="btn ghost" href="${repoUrl}" rel="noopener">${icon("star")}Star on GitHub</a></div></div>
${race()}</div>
<div class="wrap"><div class="strip reveal">
<div class="strip-cell"><p class="micro">Re-verified</p><p class="strip-v num">${million(scorecard.declarations)}</p><p class="strip-l">declaration checks across the ${scorecard.targets} runs</p></div>
<div class="strip-cell"><p class="micro">Checked by</p><p class="strip-v num">2 kernels</p><p class="strip-l">written independently, on every declaration</p></div>
<div class="strip-cell"><p class="micro">Axioms used</p><p class="strip-v num">${axiomsUsed.length}</p><p class="strip-l">${axiomsUsed.map((a) => `<code>${escape(a)}</code>`).join(" ")}</p></div>
<div class="strip-cell"><p class="micro">Faster than leanchecker</p><p class="strip-v num g">${scorecard.min.toFixed(1)}–${scorecard.max.toFixed(1)}×</p><p class="strip-l">on every target, ${x(scorecard.speedup)} in total</p></div>
</div></div></section>`;

/* ---------- Scorecard ---------- */
const card = (l: (typeof landmarks)[number]) => `<article class="lm reveal">
<header class="lm-top"><p class="lm-gain num">${x(l.speedup)}<span>faster</span></p><span class="tag">Lean ${escape(l.epoch)}</span></header>
<h3 class="lm-title"><a href="${l.repo}" rel="noopener">${escape(l.title)}${icon("out")}</a></h3>
<p class="lm-by">${escape(l.authors)}</p>
<p class="lm-claim">${escape(l.claim)}</p>
<div class="lm-bars"><div class="lm-bar stock"><span>leanchecker</span><i style="--w:100%"></i><b class="num">${hms(l.stock)}</b></div>
<div class="lm-bar fln"><span>FrankenLean</span><i style="--w:${((100 * l.fln) / l.stock).toFixed(1)}%"></i><b class="num">${hms(l.fln)}</b></div></div>
<dl class="lm-facts"><div><dt>Modules</dt><dd class="num">${n(l.modules)}</dd></div><div><dt>Declarations</dt><dd class="num">${n(l.declarations)}</dd></div><div><dt>.olean</dt><dd class="num">${gb(l.bytes)}</dd></div></dl>
<details class="lm-more"><summary>${l.theorems.length === 1 ? "The theorem and its axioms" : `The ${l.theorems.length} theorems and their axioms`}</summary>
<ul class="lm-thms">${l.theorems.map((t) => `<li><code>${escape(t)}</code></li>`).join("")}</ul>
<p class="lm-ax">${l.axioms.map((a) => `<code>${escape(a)}</code>`).join(" ")}</p><p class="lm-root"><span class="micro">Logical root</span><code>${l.root.slice(0, 16)}…</code></p></details>
</article>`;

const scoreTable = () => `<details class="full reveal"><summary>${icon("terminal")}Every number, as recorded</summary>
<div class="full-scroll" tabindex="0"><table><thead><tr><th scope="col">Target</th><th scope="col">Lean</th><th scope="col">leanchecker</th><th scope="col">FrankenLean</th><th scope="col">Speedup</th><th scope="col">Modules</th><th scope="col">Declarations</th></tr></thead><tbody>${landmarks
  .map(
    (l) =>
      `<tr><th scope="row">${escape(label(l))}</th><td>${escape(l.epoch)}</td><td class="num">${hms(l.stock)}</td><td class="num">${hms(l.fln)}</td><td class="num g">${x(l.speedup)}</td><td class="num">${n(l.modules)}</td><td class="num">${n(l.declarations)}</td></tr>`,
  )
  .join("")}<tr class="sum"><th scope="row">All ${scorecard.targetsWord}</th><td></td><td class="num">${hms(scorecard.stock)}</td><td class="num">${hms(scorecard.fln)}</td><td class="num g">${x(scorecard.speedup)}</td><td></td><td class="num">${n(scorecard.declarations)}</td></tr></tbody></table></div>
<p class="full-note">${copy(
  `${scorecard.method} Times are wall clock. Lean's parallel checker starts every module at once and peaked at ${parallelStockPeakGiB.toFixed(1)} GiB on the standard library alone, so it was not run over these Mathlib-scale closures; the stock runs use its sequential \`--fresh\` mode. FrankenLean ran ${scorecard.jobs} jobs, peaked at ${scorecard.flnPeakGiB.toFixed(0)} GiB of the host's ${scorecard.ramGiB} GiB, and used ${scorecard.cpuRatio.toFixed(1)}× the stock runs' CPU time to finish ${scorecard.speedup.toFixed(1)}× sooner. Recorded ${scorecard.recorded} on one host (${scorecard.host}); the evidence file has each run's CPU share and peak memory next to its time. Source: `,
)}${source(paths.landmarks, "web/evidence/landmarks.json")}</p></details>`;

const scoreSection = () =>
  band(
    "scorecard",
    "#4ade80",
    `${opener({
      id: "scorecard",
      eyebrow: "The landmark scorecard",
      heading: `${capital(scorecard.targetsWord)} landmark formalizations. *All ${scorecard.targetsWord} verified.*`,
      lede: `Each proof is checked end to end: every declaration by both of FrankenLean's kernels, ${scorecard.matched} of the ${scorecard.theorems} theorems matched against the statement file their authors published, and the axioms limited to Lean's standard three. Lean's own \`leanchecker\` accepted the same files. FrankenLean took ${hms(scorecard.fln)} for all ${scorecard.targetsWord}, against ${hms(scorecard.stock)} for \`leanchecker --fresh\`.`,
    })}
<div class="lm-grid">${landmarks.map(card).join("")}</div>${scoreTable()}`,
  );

/* ---------- Try it ---------- */
const EXAMPLES: [id: string, label: string, source: string][] = [
  [
    "numbers",
    "Arithmetic",
    `def square (n : Nat) : Nat := n * n

theorem square_five : square 5 = 25 := rfl

theorem two_pow : 2 ^ 64 = 18446744073709551616 := rfl

theorem gcd_ex : Nat.gcd 84 36 = 12 := rfl
`,
  ],
  [
    "recursion",
    "Recursion",
    `def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem sumTo_ten : sumTo 10 = 55 := rfl

theorem sumTo_hundred : sumTo 100 = 5050 := rfl
`,
  ],
  [
    "logic",
    "Logic",
    `theorem modus_ponens (p q : Prop) (hp : p) (hpq : p → q) : q := hpq hp

theorem and_swap (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩

theorem or_swap (p q : Prop) (h : p ∨ q) : q ∨ p :=
  Or.elim h (fun hp => Or.inr hp) (fun hq => Or.inl hq)
`,
  ],
  [
    "wrong",
    "A wrong proof",
    `-- ⟨h.1, h.2⟩ proves p ∧ q, not q ∧ p.
theorem and_swap (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.1, h.2⟩
`,
  ],
];

const playground = (live: Live) => `
<figure class="fig play reveal" id="fig-play" data-fig="playground" data-engine="${live.engine}" data-worker="${live.worker}">${cornerFirst}
<header class="fig-head"><div><p class="micro">Playground</p><p class="todo">Write Lean and check it. Vellum parses it, the elaborator turns it into a kernel term, and the kernel decides.</p></div>${chip("live", "Real crates, in WebAssembly")}</header>
<div class="play-grid"><div class="editor"><div class="editor-bar">${seg("example", "Example", EXAMPLES.map(([id, l]) => [id, l]), "numbers")}</div>
<label class="sr" for="play-src">Lean source</label><textarea id="play-src" spellcheck="false" autocapitalize="off" autocomplete="off" wrap="off">${escape(EXAMPLES[0]![2])}</textarea>
<div class="editor-foot"><button type="button" class="btn go sm" data-run>${icon("play")}<span>Check</span></button><span class="kbd" aria-hidden="true">Ctrl ↵</span><p class="engine-state" data-state role="status">The engine (${mb(live.engineBytes)}) loads on the first check.</p></div></div>
<div class="results" data-results><div class="results-empty"><p class="micro">Output</p><p>Press <b>Check</b>. Each command gets its own verdict, the kernel term it became, the syntax tree Vellum built, and the time each stage took.</p></div></div></div>
<template id="examples">${EXAMPLES.map(([id, , s]) => `<pre data-example="${id}">${escape(s)}</pre>`).join("")}</template>
<figcaption class="fig-foot">${copy(
  "The playground starts from the elaborator's seed environment: natural numbers, strings, booleans, equality, `And`, `Or` and their operations. Each declaration it accepts joins the environment for the next one.",
)}</figcaption>${cornerLast}</figure>`;

const KIND_COLOUR: Record<string, string> = {
  theorem: "#4ade80",
  definition: "#a78bfa",
  inductive: "#60a5fa",
  constructor: "#22d3ee",
  recursor: "#f472b6",
  axiom: "#fb7185",
  opaque: "#fbbf24",
  quotient: "#fdba74",
};
const kinds = (live: Live) => {
  return `<div class="kind-bar" role="img" aria-label="Declarations in the capsule by kind">${live.kinds
    .map(([k, c]) => `<i style="flex:${c};--c:${KIND_COLOUR[k] ?? "#888"}" title="${k}: ${n(c)}"></i>`)
    .join("")}</div><ul class="kind-key">${live.kinds
    .map(([k, c]) => `<li style="--c:${KIND_COLOUR[k] ?? "#888"}"><i aria-hidden="true"></i>${escape(k)} <span class="num">${n(c)}</span></li>`)
    .join("")}</ul>`;
};

const judgeFig = (live: Live) => `
<figure class="fig judge reveal" id="fig-judge" data-fig="judge" data-judge="${live.judge}" data-worker="${live.worker}" data-capsule="${live.capsule}" data-index="${live.index}">${cornerFirst}
<header class="fig-head"><div><p class="micro">The WebAssembly Judge</p><p class="todo">Re-verify the core of Lean's standard library here, then ask any of its declarations what it rests on.</p></div>${chip("live", "fln-wasm, as shipped")}</header>
<div class="judge-grid"><div class="judge-run"><p class="judge-what"><b class="num">${n(live.declarations)}</b> declarations from <b class="num">${live.modules}</b> modules of Lean ${escape(live.capsuleRelease)}: <code>Init.Core</code> and everything it imports, sealed into one ${mb(live.capsuleBytes)} capsule.</p>
<div class="judge-actions"><button type="button" class="btn go" data-verify>${icon("shield")}<span>Re-verify all ${n(live.declarations)}</span></button><button type="button" class="btn ghost" data-tamper disabled>${icon("alert")}<span>Flip one byte</span></button></div>
<ol class="judge-steps" data-steps><li data-step="fetch"><span>Download the Judge and the capsule</span><span class="num" data-v>${mb(live.downloadBytes)}</span></li><li data-step="check"><span>Check every declaration</span><span class="num" data-v></span></li><li data-step="verdict"><span>Verdict</span><span data-v role="status"></span></li></ol>
<div class="kinds">${kinds(live)}</div></div>
<div class="trust-q"><p class="micro">What does it trust?</p><form class="ask" data-ask><label class="sr" for="ask-name">Declaration name</label><input id="ask-name" list="ask-list" placeholder="funext" autocomplete="off" spellcheck="false" autocapitalize="off"><datalist id="ask-list"></datalist><button type="submit" class="btn sm">${icon("search")}<span>Trace</span></button></form>
<p class="ask-try"><span>Try</span>${["and_comm", "iff_iff_eq", "funext", "Pi.instNonempty"].map((name) => `<button type="button" class="tok" data-name="${name}">${name}</button>`).join("")}</p>
<p class="sr" role="status" data-ask-status></p><div class="ask-out" data-ask-out><p class="ask-hint">The Judge re-checks the whole capsule, then follows the name's dependencies all the way down to the axioms.</p></div></div></div>
<figcaption class="fig-foot">${copy(
  "The Judge is `crates/fln-wasm` built for the browser, running the independent checker. The capsule was sealed by `fln seal-capsule` from the pinned toolchain's own `.olean` files. Nothing leaves your browser.",
)}</figcaption>${cornerLast}</figure>`;

const trySection = (live: Live) =>
  band(
    "try",
    "#a78bfa",
    `${opener({
      id: "try",
      eyebrow: "Live in your browser",
      heading: "Run FrankenLean *right here*.",
      lede: "These panels run FrankenLean's own Rust crates compiled to WebAssembly: the parser, the elaborator, the kernel and the independent checker. No server takes part.",
    })}${playground(live)}${judgeFig(live)}`,
  );

/* ---------- Toolchain ---------- */
interface Tile {
  crate: string;
  lines: number;
  group: string;
}
const GROUPS: [key: string, label: string, colour: string][] = [
  ["front", "Parser, elaborator, tactics", "#a78bfa"],
  ["trusted", "Kernel and independent checker", "#4ade80"],
  ["back", "Compiler, VM, runtime", "#60a5fa"],
  ["formats", "Environment, .olean, builds", "#22d3ee"],
  ["surfaces", "CLI, editor, MCP, browser", "#fbbf24"],
  ["tribunal", "Conformance and guards", "#f472b6"],
];
const GROUP_OF: Record<string, string> = {
  "fln-parse": "front",
  "fln-syntax": "front",
  "fln-elab": "front",
  "fln-anvil": "front",
  "fln-verdict": "front",
  "fln-kernel": "trusted",
  "fln-checker": "trusted",
  "fln-bignum": "trusted",
  "fln-admission": "trusted",
  "fln-comp": "back",
  "fln-vm": "back",
  "fln-rt": "back",
  "fln-libm": "back",
  "fln-unsafe-abi": "back",
  "fln-unsafe-region": "back",
  "fln-unsafe-jit": "back",
  "fln-env": "formats",
  "fln-olean": "formats",
  "fln-core": "formats",
  "fln-hash": "formats",
  "fln-lake": "formats",
  "fln-ledger": "formats",
  fln: "surfaces",
  "fln-cli": "surfaces",
  "fln-server": "surfaces",
  "fln-mcp": "surfaces",
  "fln-hound": "surfaces",
  "fln-doc": "surfaces",
  "fln-tui": "surfaces",
  "fln-trace": "surfaces",
  "fln-wasm": "surfaces",
  "fln-conformance": "tribunal",
  "structure-guard": "tribunal",
  "fln-bench": "tribunal",
  "epoch-lab": "tribunal",
};
const codename = (crate: string) => subsystems.find((s) => s.crates.includes(crate))?.name;

/** Squarified treemap (Bruls, Huizing and van Wijk) over a w×h box. */
function squarify(items: Tile[], w: number, h: number) {
  const total = items.reduce((s, t) => s + t.lines, 0);
  const scale = (w * h) / total;
  const out: (Tile & { x: number; y: number; w: number; h: number })[] = [];
  let rest = [...items].sort((a, b) => b.lines - a.lines);
  let box = { x: 0, y: 0, w, h };
  const worst = (row: Tile[], side: number) => {
    const areas = row.map((t) => t.lines * scale);
    const sum = areas.reduce((a, b) => a + b, 0);
    return Math.max(...areas.map((a) => Math.max((side * side * a) / (sum * sum), (sum * sum) / (side * side * a))));
  };
  while (rest.length) {
    const side = Math.min(box.w, box.h);
    const row = [rest[0]!];
    let i = 1;
    while (i < rest.length && worst([...row, rest[i]!], side) <= worst(row, side)) row.push(rest[i++]!);
    rest = rest.slice(i);
    const sum = row.reduce((s, t) => s + t.lines * scale, 0);
    if (box.w >= box.h) {
      const cw = sum / box.h;
      let y = box.y;
      for (const t of row) {
        const th = (t.lines * scale) / cw;
        out.push({ ...t, x: box.x, y, w: cw, h: th });
        y += th;
      }
      box = { x: box.x + cw, y: box.y, w: box.w - cw, h: box.h };
    } else {
      const rh = sum / box.w;
      let left = box.x;
      for (const t of row) {
        const tw = (t.lines * scale) / rh;
        out.push({ ...t, x: left, y: box.y, w: tw, h: rh });
        left += tw;
      }
      box = { x: box.x, y: box.y + rh, w: box.w, h: box.h - rh };
    }
  }
  return out;
}
const treemap = () => {
  const unknown = Object.keys(code.crateLines).filter((c) => !GROUP_OF[c]);
  if (unknown.length) throw new Error(`The toolchain map has no group for ${unknown.join(", ")}`);
  const tiles: Tile[] = Object.entries(code.crateLines)
    .filter(([, lines]) => lines > 1000)
    .map(([crate, lines]) => ({ crate, lines, group: GROUP_OF[crate]! }));
  const shown = tiles.reduce((s, t) => s + t.lines, 0);
  const colour = (g: string) => GROUPS.find(([k]) => k === g)![2];
  // The rem a line of monospace text needs (0.6em a character), rounded up, for home.css's n<k>/l<k> rules.
  const fit = (text: string, size: number, most: number) => {
    const k = Math.ceil(text.length * 0.6 * size);
    if (k > most) throw new Error(`"${text}" needs ${k}rem; home.css has tile rules up to ${most}rem.`);
    return k;
  };
  // One layout per aspect ratio, so tiles keep their proportions on a wide screen and on a phone.
  const box = (kind: "wide" | "tall", w: number, h: number) =>
    `<div class="tree-box ${kind}" role="img" aria-label="Treemap of FrankenLean's crates by lines of Rust">${squarify(tiles, w, h)
      .map((b) => {
        const name = codename(b.crate);
        const big = (b.w * b.h) / (w * h) > 0.06;
        const label = `${n(b.lines)}${name ? ` · ${name}` : ""}`;
        // A line count never shows without the name above it.
        const nk = fit(b.crate, big ? 1 : 0.7, 10);
        const needs = ` n${nk} l${Math.max(nk, fit(label, big ? 0.68 : 0.6, 12))}`;
        const at = (v: number, of: number) => ((100 * v) / of).toFixed(3);
        return `<div class="tile${big ? " big" : ""}${needs}" style="left:${at(b.x, w)}%;top:${at(b.y, h)}%;width:${at(b.w, w)}%;height:${at(b.h, h)}%;--c:${colour(b.group)}" title="${b.crate}: ${n(b.lines)} lines${name ? ` (${name})` : ""}"><span class="tile-n">${escape(b.crate)}</span><span class="tile-l num">${escape(label)}</span></div>`;
      })
      .join("")}</div>`;
  return `<figure class="fig tree reveal">${cornerFirst}<header class="fig-head"><div><p class="micro">The codebase, crate by crate</p><p class="todo">${copy(
    `${n(code.rustLines)} lines of Rust in ${n(code.files)} files, with ${n(code.tests)} tests. Each tile is one crate, sized by its lines.`,
  )}</p></div></header>
${box("wide", 160, 90)}${box("tall", 80, 100)}
<ul class="legend">${GROUPS.map(([k, l, c]) => {
    const lines = tiles.filter((t) => t.group === k).reduce((s, t) => s + t.lines, 0);
    return `<li style="--c:${c}"><i aria-hidden="true"></i>${escape(l)} <span class="num">${((100 * lines) / shown).toFixed(0)}%</span></li>`;
  }).join("")}</ul>${cornerLast}</figure>`;
};

const STAGES: [name: string, crates: string, fact: string][] = [
  ["Parse", "Vellum", `${parserShare.toFixed(2)}% of ${n(reality.parser.total)} commands in ${n(reality.parser.files)} files parse to Lean's exact tree${atPin(reality.parser.pin, "short")}`],
  ["Elaborate", "Athanor", `${t2.verdictsAgree} of ${t2.files} differential files reach Lean's verdict; in ${t2.primaryIdentical}, every declaration matches Lean's by name and type${atPin(t2.pin, "short")}`],
  ["Kernel check", "Crucible", `${scorecard.targets} landmarks, ${million(scorecard.declarations)} declaration checks, two kernels, one verdict`],
  ["Write .olean", "Grimoire", `Lean's Prelude decoded and re-encoded byte for byte: all ${n(reality.rebuild.bytes)} bytes${atPin(reality.rebuild.pin, "short")}`],
  ["Build", "Ledger", "`lake build +My.Module:olean` writes .olean files that Lean itself imports"],
  ["Serve", "Lantern · Envoy", `A language server, and ${cli.mcpTools.length} MCP tools for agents`],
];
const pipeline = () => `<div class="pipe reveal">${STAGES.map(
  ([stage, crates, fact], i) => `<div class="stage${i === 2 ? " core" : ""}"><p class="micro">${String(i + 1).padStart(2, "0")} · ${escape(crates)}</p><p class="stage-n">${escape(stage)}</p><p class="stage-f">${copy(fact)}</p></div>`,
).join("")}</div>
<div class="scope reveal" aria-label="What each project covers"><div class="scope-row fln"><span class="scope-who">FrankenLean</span><span class="scope-track"><span class="scope-bar" style="--from:0;--to:6">every stage, one Rust codebase</span></span></div>
<div class="scope-row other"><span class="scope-who">lean4checker · nanoda · lean4lean</span><span class="scope-track"><span class="scope-bar" style="--from:2;--to:3">kernel</span></span></div></div>`;

const toolchainSection = () =>
  band(
    "toolchain",
    "#60a5fa",
    `${opener({
      id: "toolchain",
      eyebrow: "The whole toolchain",
      heading: "Not just a kernel. *All of Lean, rebuilt.*",
      lede: "Kernel-only checkers such as lean4checker, nanoda and lean4lean answer one question: does this compiled proof type-check? FrankenLean also replaces the toolchain that produces those proofs, from parsing source to building packages and serving editors and agents, in one memory-safe Rust codebase that reads and writes Lean's own files.",
    })}${pipeline()}${treemap()}
<p class="epochs reveal"><span class="micro">Reads .olean files from</span>${epochs.map((e) => `<span class="tag">Lean ${escape(e)}</span>`).join("")}</p>`,
  );

/* ---------- Trust ---------- */
const COUNCIL_CASES: [value: string, text: string][] = [
  ["sound", "A sound proof"],
  ["bad", "An ill-typed proof"],
  ["bug", "A bug in one checker"],
  ["budget", "Too little budget"],
];
const council = () => `<figure class="fig reveal" id="fig-council" data-fig="council">${cornerFirst}
<header class="fig-head"><div><p class="micro">Two kernels, one verdict</p><p class="todo">Pick a case to see how the two verdicts combine.</p></div>${chip("illustration", "The real decision rule")}</header>
<div class="fig-body">${seg("council", "Case", COUNCIL_CASES, "sound")}
<div class="council" data-case="sound"><div class="decl"><span class="micro">Declaration</span><code data-decl>theorem add_comm …</code></div>
<div class="seats"><div class="seat" data-seat="k1"><span class="micro">fln-kernel</span><strong>Kernel</strong><span class="seat-v" data-v>Accepts</span></div>
<div class="seat" data-seat="ck"><span class="micro">fln-checker</span><strong>Independent checker</strong><span class="seat-v" data-v>Accepts</span></div></div>
<div class="outcome" data-outcome><span class="micro">Outcome</span><strong data-o-title>Accepted</strong><span data-o-exit class="num">exit 0</span><p data-o-text>Both checkers accept, so the declaration is admitted and counted as checked.</p></div></div></div>
<figcaption class="fig-foot">${copy("The rule in `crates/fln-admission`. The outcome names and exit codes are the command line's own.")}</figcaption>${cornerLast}</figure>`;

const lcf = () => `<figure class="lcf reveal" aria-labelledby="lcf-cap">
<div class="ring outer"><p class="ring-l"><span class="micro">Untrusted · ${million(code.rustLines - kernelLines)} lines</span><span>Parser · elaborator · tactics · simp · compiler · VM · build · language server</span></p>
<div class="core-pair"><div class="ring inner"><p class="ring-l"><span class="micro">Trusted kernel</span><b class="num">${n(kernelLines)}</b><span>of ${n(kernel.budget)} lines allowed</span></p></div>
<div class="ring twin"><p class="ring-l"><span class="micro">Independent checker</span><b class="num">${checkers.checkerDeps.length}</b><span>dependency (${checkers.checkerDeps.join(", ")}); its own .olean reader and terms</span></p></div></div></div>
<figcaption class="lcf-cap" id="lcf-cap">Everything outside the core can be as clever as it likes. Its output counts only when the kernel accepts it, and in Release mode the independent checker too.</figcaption></figure>`;

const trustFacts: [value: string, text: string][] = [
  [
    `≤${n(kernel.budget)}`,
    `lines in the trusted kernel, counted on every change. ${n(kernelLines)} in use${kernel.loc === undefined ? ` at the status check of ${reality.kernel.date}` : ""}.`,
  ],
  ["0", "lines of `unsafe` in either checker: both crates `forbid(unsafe_code)`."],
  ["0", `third-party crates anywhere beneath either checker. The kernel builds on ${checkers.kernelClosure.length} of the project's own: ${checkers.kernelClosure.join(", ")}.`],
  [matrix.widths.join(" · "), `threads, one answer: ${n(matrix.units)} verdicts over Lean's standard library hashed to the same digest at every width, in each of ${matrix.runs} recorded runs.`],
];
const trustSection = () =>
  band(
    "trust",
    "#f472b6",
    `${opener({
      id: "trust",
      eyebrow: "Fast and sound",
      heading: "Speed outside the kernel. *A hard limit inside it.*",
      lede: "FrankenLean keeps the LCF design Lean itself uses: speed and features live in untrusted code, and a small kernel has the final word. That kernel has a line budget enforced in CI and no unsafe code. In Release mode a second checker, written separately with its own `.olean` decoder and term representation, must agree; if the two ever disagree, the run halts and names both readings. Accepting anything Lean rejects blocks a release.",
    })}<div class="trust-grid">${lcf()}<div class="facts">${trustFacts
      .map(([v, t]) => `<div class="fact reveal"><p class="fact-v num">${escape(v)}</p><p class="fact-t">${copy(t)}</p></div>`)
      .join("")}</div></div>${council()}
<p class="verify-note reveal">${copy(
  "A kernel this small is also a realistic target for formal verification: it can be refined, one typing judgment at a time, against a formal model of Lean's type theory such as lean4lean's.",
)}</p>`,
  );

/* ---------- Scale ---------- */
function tally(o: { id: string; modules: number; rows: [label: string, value: number, cls: string][]; decls: number; hidden?: boolean }) {
  return `<dl class="tally" data-tally="${o.id}"${o.hidden ? " hidden" : ""}><div><dt>Modules</dt><dd class="num">${n(o.modules)}</dd></div><div><dt>Declarations accepted</dt><dd class="num">${n(o.decls)}</dd></div>${o.rows
    .map(([l, v, cls]) => `<div class="${cls}"><dt><i aria-hidden="true"></i>${l}</dt><dd class="num">${n(v)}</dd></div>`)
    .join("")}</dl>`;
}
const field = (data: { stdlib: string }) => `
<figure class="fig field-fig reveal" id="fig-field" data-fig="field" data-stdlib="${data.stdlib}">${cornerFirst}
<header class="fig-head"><div><p class="micro">One square per module</p><p class="todo">Hover or tap a square to see the module and its verdict.</p></div><span data-chip="stdlib">${chip("measured", "Authoritative run")}</span></header>
<div class="fig-tools"><p class="fig-run">Lean ${escape(pin.reference)}: <code>Init</code>, <code>Std</code>, <code>Lean</code> and <code>Lake</code></p><button type="button" class="btn sm ghost replay" data-replay>${icon("redo")}<span>Replay</span></button></div>
<div class="field-stage"><canvas aria-hidden="true"></canvas><div class="field-tip"></div><p class="sr" role="status" data-field-status></p>
<noscript><p class="noscript">The module map needs JavaScript. The counts below are the same either way.</p></noscript></div>
${tally({ id: "stdlib", modules: stdlib.modules, decls: stdlib.declarations, rows: [["Accepted", stdlib.accepted, "v-accepted"], ["Failed", stdlib.failed, "v-failed"]] })}
<figcaption class="fig-foot" data-foot="stdlib">${copy(
  `Every module of Lean ${pin.reference}'s compiled library, both checkers on every declaration, with a receipt row per module. Source: `,
)}${source(paths.stdlibReceipt, `${pin.reference}.receipt.json`)}</figcaption>${cornerLast}</figure>`;

const biggest = landmarks.reduce((a, b) => (b.modules > a.modules ? b : a));
const scaleSection = (data: { stdlib: string }) =>
  band(
    "scale",
    "#22d3ee",
    `${opener({
      id: "scale",
      eyebrow: "Library scale",
      heading: `From Lean's own library *to ${n(biggest.modules)}-module proofs.*`,
      lede: `FrankenLean re-checks compiled libraries module by module, in parallel, and keeps a receipt for every run. Lean's standard library: ${n(stdlib.modules)} modules and ${n(stdlib.declarations)} declarations, every one accepted by both checkers. At Mathlib scale, each landmark above is one run over its whole import closure, Mathlib included. The largest, ${biggest.title.replace(/^An? /, "the ")}, spans ${n(biggest.modules)} modules and ${n(biggest.declarations)} declarations.`,
    })}${field(data)}
<div class="threads reveal"><div><p class="micro">Same answer at every width tested</p><p class="threads-t">${copy(
      `Re-checking is parallel, and the thread count did not change the answer: the run over Lean's standard library produced the same digest at ${matrix.widths.slice(0, -1).join(", ")} and ${matrix.widths.at(-1)} threads, in each of ${matrix.runs} recorded runs.`,
    )}</p></div><ol>${matrix.widths
      .map(
        (w, i) =>
          `<li><span class="num w">${w}</span><span class="micro">${w === 1 ? "thread" : "threads"} · ${matrix.perWidthMinutes[i]!.toFixed(1)} min</span><code>${matrix.digests[i]!.slice(0, 24)}…</code></li>`,
      )
      .join("")}</ol></div>`,
  );

/* ---------- Agents ---------- */
/** The run the agents section quotes and labels as the GRH run. */
const grh = landmarks.find((l) => l.id === "grh");
if (!grh) throw new Error("The landmark evidence no longer has the GRH run the agents section quotes.");
const excerpt = () => {
  const g = grh;
  const lines = [
    `{`,
    `  "outcome": "verified",`,
    `  "authority": true,`,
    `  "checkers": ["k1", "independent"],`,
    `  "solutionDeclarations": ${g.declarations},`,
    `  "usedAxioms": [${g.axioms.map((a) => JSON.stringify(a)).join(", ")}],`,
    `  "forbiddenAxiomsFound": [],`,
    `  "verifiedTargets": [${g.theorems.slice(0, 2).map((t) => `{"name": ${JSON.stringify(t)}}`).join(", ")}, …]`,
    `}`,
  ];
  return `<pre class="json" tabindex="0"><code>${lines
    .map((l) => escape(l).replace(/(&quot;[A-Za-z]+&quot;)(:)/g, '<span class="k">$1</span>$2'))
    .join("\n")}</code></pre>`;
};
const agentsSection = () =>
  band(
    "agents",
    "#fbbf24",
    `${opener({
      id: "agents",
      eyebrow: "Built for AI agents",
      heading: "AI writes the proofs. *FrankenLean checks them.*",
      lede: "Formal proofs at this scale are increasingly written with AI models, and `fln compare-challenge` runs the check such a proof needs: does it prove the statement that was asked, using only the allowed axioms, with both kernels agreeing? Every answer is JSON with a typed outcome, and agents can drive the toolchain over MCP.",
    })}<div class="agent-grid"><div class="term-wrap reveal">${terminal("Judge an AI-written proof", [
      `$ LIB=~/.elan/toolchains/leanprover--lean4---${grh.epoch}/lib/lean`,
      `$ fln compare-challenge --config comparator.json --olean-epoch ${grh.epoch} --jobs ${scorecard.jobs} --json \\`,
      "    $LIB .lake/build/lib/lean .lake/packages/*/.lake/build/lib/lean",
    ])}<div class="json-wrap"><p class="micro">The GRH run's output, abridged</p>${excerpt()}</div></div>
<div class="agent-side"><div class="mcp reveal"><p class="micro">MCP tools, tested end to end over stdio</p><ul>${cli.mcpTools.map((t) => `<li><code>${escape(t)}</code></li>`).join("")}</ul></div>
<div class="capsule reveal"><p class="micro">Proof capsules</p><p>${copy(
      "`fln seal-capsule` packs a closed set of compiled modules into one file once they check. `fln verify-capsule` re-checks it anywhere, with no Lean installation and no network. The Judge above did exactly that with Lean's own core library.",
    )}</p></div></div></div>`,
  );

/* ---------- Close ---------- */
const closing = () => `
<section class="close" aria-labelledby="close-title"><div class="wrap close-grid"><div class="reveal"><p class="eyebrow"><span class="joint" aria-hidden="true"></span>Get started</p>
<h2 class="d2" id="close-title">${title("Check a proof *on your own machine*.")}</h2>
<p class="lede">${copy("Build `fln` from source, point it at any compiled Lean library and read the receipt. The guide covers checking a theorem with no Lean installed, re-checking a library, judging a proof and sealing a capsule.")}</p>
<div class="cta"><a class="btn go" href="/start/">Read the guide${icon("right")}</a><a class="btn" href="${repoUrl}" rel="noopener">${icon("github")}Source on GitHub</a><a class="btn ghost" href="/status/">Roadmap</a></div></div>
${terminal("Re-check Lean's Prelude", [
  `$ git clone ${repoUrl} && cd franken_lean`,
  "$ bash scripts/ci/checkout_asupersync.sh",
  "$ cargo build --release --locked -p fln-cli --bins",
  `$ elan toolchain install leanprover/lean4:${pin.reference}`,
  `$ target/release/fln check-module --json Init.Prelude ~/.elan/toolchains/leanprover--lean4---${pin.reference}/lib/lean`,
])}</div></section>`;

export function home(data: { stdlib: string }, live: Live) {
  if (live.kinds.reduce((s, [, c]) => s + c, 0) !== live.declarations)
    throw new Error("The capsule's index and its seal disagree on the declaration count.");
  return `${hero()}${scoreSection()}${trySection(live)}${toolchainSection()}${trustSection()}${scaleSection(data)}${agentsSection()}${closing()}`;
}
