import { cli, code, corpus, epochs, history, kernel, matrix, n, parity, paths, pin, pinLib, reality, speed, stdlib, stdlibReceiptRaw, t2, unsafeSites } from "./data";
import {
  chapterClose,
  chapterOpen,
  chip,
  copy,
  escape,
  figure,
  icon,
  paras,
  repoUrl,
  section,
  seg,
  source,
  terminal,
  title,
  type Chapter,
  type State,
} from "./parts";

const CHAPTERS: Chapter[] = [
  {
    id: "judge",
    number: "01",
    label: "The Independent Judge",
    short: "Judge",
    colour: "#a78bfa",
    title: "A second opinion on the *proofs you import*.",
    thesis:
      "When Lean accepts a proof, that verdict and the verdict of Lean's own replay checker both come from one C++ kernel. FrankenLean re-checks the compiled `.olean` files from their bytes, using two checkers written in Rust, and keeps a receipt for every run. This is the part of the project you can use today.",
    sections: [
      ["council", "Two checkers"],
      ["receipt", "Receipts"],
      ["challenge", "Judging AI proofs"],
      ["capsule", "Capsules"],
    ],
  },
  {
    id: "formats",
    number: "02",
    label: "Drop-in formats",
    short: "Formats",
    colour: "#60a5fa",
    title: "Built around the files Lean *already uses*.",
    thesis:
      "The goal is a toolchain you switch to by changing one line in `lean-toolchain`: the same source language, the same `.olean` files read and written, the same Lake commands, editor protocol and C interface. Each of those surfaces is tracked on its own, and none is finished.",
    sections: [
      ["surfaces", "Surface by surface"],
      ["differential", "Compared with Lean"],
    ],
  },
  {
    id: "scale",
    number: "03",
    label: "Built for Mathlib",
    short: "Scale",
    colour: "#22d3ee",
    title: "Designed for libraries the size of *Mathlib*.",
    thesis:
      "Mathlib has more than 1.5 million lines, 115,000 definitions and 232,000 theorems. At that size Lean's costs are well documented: a one-line edit can rebuild hours of downstream files, and each editor worker spends about a minute and several gigabytes importing it. FrankenLean's design targets those costs directly. Most of this chapter is design, and is labelled as such.",
    sections: [
      ["cone", "Smaller rebuilds"],
      ["threads", "Same answer at any width"],
      ["agents", "For agents"],
    ],
  },
  {
    id: "trust",
    number: "04",
    label: "What you trust",
    short: "Trust",
    colour: "#f472b6",
    title: "A trusted core with a *hard size limit*.",
    thesis:
      "Only one crate can make a declaration count as checked, and CI counts its lines on every change. Everything outside it, from the parser to the build system, is untrusted by construction: its output reaches your environment only after the kernel checks it.",
    sections: [
      ["kernel", "The line budget"],
      ["closed", "No borrowed solvers"],
      ["why", "Ask what a theorem trusts"],
    ],
  },
  {
    id: "evidence",
    number: "05",
    label: "Evidence",
    short: "Evidence",
    colour: "#fbbf24",
    title: "Numbers that name *their source*.",
    thesis:
      "The project's rule is that a claim names the artifact that produced it, and says what it does not establish. This site follows the same rule: every figure on it is read from the repository when the site is built, and the build fails if a source goes missing or stops saying what the page says.",
    sections: [
      ["speed", "Speed today"],
      ["parity", "Parity, row by row"],
      ["status", "Where it stands"],
    ],
  },
];

export const homeNav = CHAPTERS.map(
  (c) =>
    `<a href="#${c.id}" data-spy="${c.id}" style="--chapter:${c.colour}"><span class="joint" aria-hidden="true"></span><span class="num">${c.number}</span>${escape(c.short)}</a>`,
).join("");

const chapter = (id: string) => CHAPTERS.find((c) => c.id === id)!;
const pct = (a: number, b: number) => `${((100 * a) / b).toFixed(1)}%`;
const minutes = (s: number) => `${Math.round(s / 60)} min`;


/**
 * The kernel's line count: measured by structure-guard at this site's commit when the build could,
 * otherwise the status check's dated figure. The page says which.
 */
const kernelUse =
  kernel.loc !== undefined
    ? { lines: kernel.loc, when: `at commit ${history.head}`, counted: `Counted by \`tools/structure-guard\` at commit ${history.head}, when this site was built.` }
    : { lines: reality.kernelUsed, when: `on ${reality.date}`, counted: `Counted by \`tools/structure-guard\` in the status check of ${reality.date}.` };
/* ---------- Hero ---------- */
function tally(o: { id: string; modules: number; rows: [label: string, value: number, cls: string][]; decls: number }) {
  return `<dl class="tally" data-tally="${o.id}"${o.id === "stdlib" ? " hidden" : ""}><div><dt>Modules</dt><dd class="num">${n(o.modules)}</dd></div><div><dt>Declarations accepted</dt><dd class="num">${n(o.decls)}</dd></div>${o.rows
    .map(([label, value, cls]) => `<div class="${cls}"><dt><i aria-hidden="true"></i>${label}</dt><dd class="num">${n(value)}</dd></div>`)
    .join("")}</dl>`;
}
const hero = (data: { stdlib: string; corpus: string }) => `
<section class="hero" aria-labelledby="hero-title"><div class="lattice" aria-hidden="true"></div><div class="glow" aria-hidden="true"></div>
<div class="wrap hero-grid"><div class="hero-copy reveal">
<p class="kick hero-kick"><span class="pre-dot" aria-hidden="true"></span><span>Pre-release · working toward the Independent Judge</span></p>
<h1 class="d1" id="hero-title">${title("Lean 4, rebuilt from *the kernel up*.")}</h1>
<p class="lede">${copy(
  "FrankenLean is a new implementation of the Lean 4 toolchain, written from scratch in Rust, that reads and writes Lean's own file formats. The first part already works: it re-checks compiled Lean libraries with two independently written checkers, neither of which shares code with Lean, and records what each run did and did not establish.",
)}</p>
<div class="cta"><a class="btn go" href="#judge">See what runs today${icon("down")}</a><a class="btn" href="/start/">Get started${icon("right")}</a><a class="btn ghost" href="/status/">Read the status</a></div>
<p class="hero-note">Pinned to Lean ${escape(pin.reference)} and the matching Mathlib. No release yet; MIT licensed.</p></div>
<figure class="fig hero-fig reveal" id="fig-field" data-fig="field" data-stdlib="${data.stdlib}" data-corpus="${data.corpus}">
<header class="fig-head"><p class="todo">Each square is one module from a real run. Hover or tap one to see its verdict.</p><span data-chip="corpus">${chip("provisional", "Provisional run")}</span><span data-chip="stdlib" hidden>${chip("measured", "Authoritative run")}</span></header>
<div class="fig-tools">${seg("field", "Which run", [["corpus", "With Mathlib"], ["stdlib", "Standard library"]], "corpus")}<button type="button" class="btn sm ghost replay" data-replay>${icon("redo")}<span>Replay</span></button></div>
<div class="field-stage"><canvas aria-hidden="true"></canvas><div class="field-tip" role="status" aria-live="polite"></div>
<noscript><p class="noscript">The module map needs JavaScript. The counts below are the same either way.</p></noscript></div>
${tally({
  id: "corpus",
  modules: corpus.modules,
  decls: corpus.declarations,
  rows: [
    ["Accepted", corpus.accepted, "v-accepted"],
    ["Accepted under assumptions", corpus.assumed, "v-assumed"],
    ["Inconclusive", corpus.inconclusive, "v-inconclusive"],
    ["Blocked", corpus.blocked, "v-blocked"],
    ["Failed", corpus.failed, "v-failed"],
  ],
})}${tally({
  id: "stdlib",
  modules: stdlib.modules,
  decls: stdlib.declarations,
  rows: [
    ["Accepted", stdlib.accepted, "v-accepted"],
    ["Inconclusive", stdlib.inconclusive, "v-inconclusive"],
    ["Failed", stdlib.failed, "v-failed"],
  ],
})}
<figcaption class="fig-foot" data-foot="corpus">${copy(
  `Run of ${corpus.date}, ${corpus.hours.toFixed(1)} hours on a shared host. Authority is withheld: a newer binary has not re-run the ${n(corpus.blocked + corpus.inconclusive)} unresolved modules. Source: `,
)}${source(paths.corpusReceipt, "S27.receipt.json")}</figcaption>
<figcaption class="fig-foot" data-foot="stdlib" hidden>${copy(
  `Run of ${stdlib.date}: every module of Lean ${pin.reference}'s compiled library, ${minutes(stdlib.seconds)} with ${stdlib.jobs} jobs, receipt marked authoritative. Source: `,
)}${source(paths.stdlibReceipt, "v4.32.0.receipt.json")}</figcaption></figure></div></section>`;

/* ---------- Stats ---------- */
const stats = () => {
  const items: [value: string, label: string][] = [
    [n(stdlib.declarations), `declarations in Lean's standard library re-checked by both checkers, ${stdlib.failed} failed`],
    [n(corpus.declarations), "declarations accepted across the standard library and Mathlib in the latest, provisional run"],
    [String(epochs.length), `Lean releases whose \`.olean\` files it reads, ${epochs[0]} to ${epochs.at(-1)}`],
    [n(kernel.budget), `line limit on the trusted kernel, enforced in CI (${n(kernelUse.lines)} in use ${kernelUse.when})`],
    [n(code.tests), `test functions across ${n(code.files)} Rust source files`],
  ];
  return `<section class="stats" aria-label="In numbers"><div class="wrap"><dl class="stats-grid">${items
    .map(([v, l]) => `<div class="stat reveal"><dt>${copy(l)}</dt><dd class="num">${v}</dd></div>`)
    .join("")}</dl></div></section>`;
};

/* ---------- 01 · The Independent Judge ---------- */
const COUNCIL_CASES: [value: string, text: string][] = [
  ["sound", "A sound proof"],
  ["bad", "An ill-typed proof"],
  ["bug", "A bug in one checker"],
  ["budget", "Too little budget"],
];
const councilFigure = figure({
  name: "council",
  todo: "Pick a case and see how the two verdicts combine.",
  state: "illustration",
  note: "Illustrates the decision rule in `crates/fln-admission`. The outcome names and exit codes are the command line's own.",
  body: `${seg("council", "Case", COUNCIL_CASES, "sound")}
<div class="council" data-case="sound"><div class="decl"><span class="micro">Declaration</span><code data-decl>theorem add_comm …</code></div>
<div class="seats"><div class="seat" data-seat="k1"><span class="micro">fln-kernel</span><strong>Kernel</strong><span class="seat-v" data-v>Accepts</span></div>
<div class="seat" data-seat="ck"><span class="micro">fln-checker</span><strong>Independent checker</strong><span class="seat-v" data-v>Accepts</span></div></div>
<div class="outcome" data-outcome><span class="micro">Outcome</span><strong data-o-title>Accepted</strong><span data-o-exit class="num">exit 0</span><p data-o-text>Both checkers accept, so the declaration is admitted and counted as checked.</p></div></div>`,
});

const receiptFigure = () => {
  const r = stdlibReceiptRaw;
  const host = r.host as Record<string, unknown>;
  const binary = r.binary as Record<string, unknown>;
  const excerpt: [string, unknown][] = [
    ["command", r.command],
    ["binary", { sha256: binary.sha256, profile: binary.profile }],
    ["host", { cpus: host.cpus, captured_utc: host.captured_utc }],
    ["exit", r.exit],
    ["result", r.result],
    ["not_established", r.not_established],
  ];
  const value = (v: unknown, depth: number): string => {
    if (v && typeof v === "object" && !Array.isArray(v)) {
      const pad = "  ".repeat(depth + 1);
      const inner = Object.entries(v)
        .map(([key, x]) => `${pad}<span class="k">${escape(JSON.stringify(key))}</span>: ${value(x, depth + 1)}`)
        .join(",\n");
      return `{\n${inner}\n${"  ".repeat(depth)}}`;
    }
    const text = escape(JSON.stringify(v));
    return typeof v === "string" ? `<span class="s">${text}</span>` : `<span class="v">${text}</span>`;
  };
  const body = excerpt
    .map(([key, v]) => `  <span class="k${key === "not_established" ? " hot" : ""}">${escape(JSON.stringify(key))}</span>: ${value(v, 1)}`)
    .join(",\n");
  return figure({
    name: "receipt",
    todo: "An excerpt of the receipt for the full standard-library run. The last field is the one to read.",
    state: "measured",
    note: "Six of its keys, unedited. The full receipt also names the source commit, the pins, the memory limit and the result file. Source: ",
    body: `<pre class="json" tabindex="0"><code>{\n${body}\n}</code></pre>`,
  }).replace("Source: </figcaption>", `Source: ${source(paths.stdlibReceipt)}</figcaption>`);
};

const capsuleFigure = figure({
  name: "capsule",
  todo: "Choose what arrives, and see what verification reports.",
  state: "illustration",
  note: "Each outcome is asserted by a test in `crates/fln-cli/tests/semantic_capsules.rs`, including the forged capsule resealed by an attacker who controls the container.",
  body: `${seg(
    "capsule",
    "What arrives",
    [
      ["sealed", "The capsule as sealed"],
      ["forged", "A forged proof, resealed"],
      ["budget", "A budget too small to read it"],
    ],
    "sealed",
  )}<div class="capsule" data-case="sealed"><div class="pack" aria-hidden="true">${Array.from({ length: 48 }, (_, i) => `<i style="--i:${i}"></i>`).join("")}</div>
<div class="checks"><div class="check" data-step="hash"><span class="micro">Checksums</span><strong data-hash>Match</strong></div><div class="check" data-step="decl"><span class="micro">Declarations re-checked from empty</span><strong data-decl>${reality.capsuleDeclarations} of ${reality.capsuleDeclarations} accepted</strong></div>
<div class="check verdict" data-step="verdict"><span class="micro">verify-capsule --require-semantic</span><strong data-verdict>declarations_verified</strong><span class="num" data-exit>exit 0</span></div></div>
<p class="capsule-note" data-note>Every declaration is rebuilt from an empty environment and checked again. No Lean installation, import path or cache is consulted.</p></div>`,
});

const judge = () =>
  chapterOpen(chapter("judge")) +
  section({
    id: "council",
    eyebrow: "Two checkers, one verdict",
    title: "Both must accept, and *a disagreement fails the module*.",
    state: "live",
    layout: "split",
    body:
      paras(
        "The first checker is the kernel, `fln-kernel`. The second, `fln-checker`, was written separately and shares only reviewed data definitions with it. Lean itself never runs inside FrankenLean. It appears only in the test harness, as the reference the results are compared against.",
        "A declaration counts as checked only when both accept it. If one rejects what the other accepts, the module fails and the report names both readings; there is no tie-break and no vote. A check that runs out of time or memory is **inconclusive**: a third outcome that is never cached, and never reported as acceptance or as rejection.",
      ) + councilFigure,
  }) +
  section({
    id: "receipt",
    eyebrow: "Receipts",
    title: "Every run states what it *did not establish*.",
    state: "measured",
    layout: "split",
    body:
      paras(
        "A run's receipt records the exact command, the host, every count, and a `not_established` field written for the reader most likely to over-read the result. Below is the receipt for the full re-check of Lean's standard library.",
        `${n(stdlib.modules)} modules and ${n(stdlib.declarations)} declarations, all accepted by both checkers, none failed, none inconclusive. The receipt also says what that run does not show: it ran once, at one thread count, on a busy host.`,
      ) + receiptFigure(),
  }) +
  section({
    id: "challenge",
    eyebrow: "Judging generated proofs",
    title: "Check a machine-written proof *before you trust it*.",
    state: "live",
    layout: "split",
    body:
      paras(
        "A submitted solution has to pass three tests: it checks, it proves the problem as stated rather than an easier one, and it does not rest on `sorry` or on code the kernel never sees. `fln compare-challenge` runs all three, and accepts `comparator.json` manifests.",
      ) +
      `<ul class="ticks"><li>${copy("Checks the solution's entire import closure through both checkers, with no declaration skipped.")}</li><li>${copy(
        "Requires each target to be a checked theorem, never an axiom, whose statement, universe parameters and full definition cone match the challenge module.",
      )}</li><li>${copy(
        "Walks each target's axiom closure and fails on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, any unsafe dependency, or any axiom outside `propext`, `Quot.sound` and `Classical.choice`.",
      )}</li></ul>` +
      terminal("compare-challenge", [
        "$ fln compare-challenge --challenge-module Challenge --solution-module Solution --theorem main --json build/lib/lean",
        "# exit 0 verified · 1 mismatch or forbidden axiom · 3 inconclusive · 4 internal fault",
      ]),
  }) +
  section({
    id: "capsule",
    eyebrow: "Capsules",
    title: "Send a proof that *anyone can re-check offline*.",
    state: "live",
    layout: "split",
    body:
      paras(
        "`fln seal-capsule` checks a closed set of compiled modules and packs them into one file. `fln verify-capsule --require-semantic` rebuilds every declaration in it from an empty environment and checks them again, with nothing but the capsule and the `fln` binary.",
        `Checksums show that a file arrived intact. They do not show that the proof inside is correct, because whoever forged the proof can recompute them. Verification therefore re-checks the declarations themselves. In the latest status check, a ${n(reality.capsuleBytes)}-byte capsule of ${reality.capsuleModules} modules and ${reality.capsuleDeclarations} declarations verified this way with no Lean library on the machine.`,
      ) + capsuleFigure,
  }) +
  chapterClose;

/* ---------- 02 · Formats ---------- */
const SURFACES: [name: string, state: State, text: string][] = [
  [
    "Reading `.olean` files",
    "live",
    `Decodes the compiled modules of ${epochs.length} Lean releases: ${epochs.map((e) => `\`${e}\``).join(", ")}. Corpus-scale checking runs against ${pin.reference}.`,
  ],
  [
    "Writing `.olean` files",
    "live",
    `Rebuilds Lean's own \`Init.Prelude\` byte for byte (${n(reality.rebuildBytes)} bytes, \`fln olean verify-rebuild\`). In a two-module test, modules built with \`lake build +Module:olean\` are imported by Lean itself.`,
  ],
  [
    "Parsing source",
    "partial",
    `${n(reality.parserExact)} of ${n(reality.parserTotal)} commands across ${n(reality.parserFiles)} files of \`Init\` and \`Std\` parse to the same trees and positions as Lean's parser.`,
  ],
  [
    "Elaborating source",
    "partial",
    `Checks bounded programs and theorems from source. The full path still stops on \`Init/Prelude.lean\` at command ${reality.preludeCommand}, so Lean's own library cannot yet be built from source.`,
  ],
  [
    "Lake",
    "partial",
    "`init`, `new`, `clean`, explicit module targets, local and git dependencies, `query`, `test` and `lint`. A bare `lake build` refuses with a typed error.",
  ],
  ["Editor protocol", "partial", "`lean --server` answers bounded LSP requests and honors cancellation. The full InfoView is still open."],
  [
    "C runtime interface",
    "partial",
    "The `lean.h` layout is extracted mechanically from the pinned release, never copied by hand. Loading native plugins in both directions is not yet qualified.",
  ],
  [
    "Native code",
    "partial",
    "`fln run` executes bounded compiled programs on FrankenLean's own VM. `leanc` still hands off to the system C compiler; the native JIT is designed, not built.",
  ],
  [
    "Agent server",
    "partial",
    `\`fln serve-mcp\` is an MCP server over stdio. Its end-to-end test calls ${cli.mcpTools.length} tools, among them source checking, goal states, snapshot forks and lemma search. It landed on ${cli.mcpSince}, after the latest status check.`,
  ],
];
const surfacesFigure = figure({
  name: "surfaces",
  todo: "Each surface Lean users depend on, with how far it goes today.",
  state: "partial",
  note: `Compiled from the status check of ${reality.date}, the decoder's list of recognized releases and, for the agent server, its end-to-end test. Source: `,
  body: `<ul class="surfaces">${SURFACES.map(
    ([name, state, text]) => `<li class="surface s-${state}"><div class="surface-head"><h4>${copy(name)}</h4>${chip(state)}</div><p>${copy(text)}</p></li>`,
  ).join("")}</ul>`,
}).replace("Source: </figcaption>", `Source: ${source(paths.status)}</figcaption>`);

const differentialFigure = () => {
  const accepted = t2.bothAccept;
  // Widths come from flex-grow, so the gaps between segments never push the bar past its track.
  // A segment too narrow for its label keeps the label for screen readers only; the key names it.
  const seg = (count: number, cls: string, label: string) =>
    count === 0
      ? ""
      : `<div class="bar-seg ${cls}" style="flex-grow:${count}" title="${count} ${label}"><span class="num">${count}</span><span class="bar-label${count / t2.files < 0.14 ? " sr" : count / t2.files < 0.35 ? " lean" : ""}">${label}</span></div>`;
  return figure({
    name: "differential",
    todo: `${t2.files} Lean files, each checked by Lean and by FrankenLean, then compared declaration by declaration.`,
    state: "measured",
    note: `"Written" means the declarations in the file; "every declaration" adds the equations, matchers and other auxiliaries Lean generates. Source: `,
    body: `<div class="diff-rows">
<div class="diff-row"><p class="diff-q">Same accept or reject verdict</p><div class="dbar">${seg(t2.verdictsAgree, "b-good", "agree")}${seg(t2.files - t2.verdictsAgree, "b-bad", "differ")}</div></div>
<div class="diff-row"><p class="diff-q">Written declarations identical <span class="micro asis">(${accepted} files both accept)</span></p><div class="dbar">${seg(t2.primaryIdentical, "b-good", "identical")}${seg(accepted - t2.primaryIdentical, "b-mid", "differ")}${seg(t2.bothReject, "b-none", "both reject")}</div></div>
<div class="diff-row"><p class="diff-q">Every declaration identical</p><div class="dbar">${seg(t2.fullIdentical, "b-good", "identical")}${seg(accepted - t2.fullIdentical, "b-mid", "differ")}${seg(t2.bothReject, "b-none", "both reject")}</div></div>
<ul class="diff-key" aria-hidden="true"><li><i class="b-good"></i>Identical or agreeing</li><li><i class="b-mid"></i>Some declaration differs</li><li><i class="b-none"></i>Both reject the file</li></ul></div>`,
  }).replace("Source: </figcaption>", `Source: ${source(paths.t2)}</figcaption>`);
};

const formats = () =>
  chapterOpen(chapter("formats")) +
  section({
    id: "surfaces",
    eyebrow: "Compatibility, surface by surface",
    title: "What works now, and *what does not yet*.",
    kicker:
      "Compatibility here is never one percentage. Each surface carries its own level and its own evidence, and a surface that is missing says so with a typed error instead of a guess.",
    body: surfacesFigure,
  }) +
  section({
    id: "differential",
    eyebrow: "Compared with Lean",
    title: t2.verdictsAgree === t2.files ? "The same verdict on *every file compared*." : "Mostly the same verdict, *file by file*.",
    state: "measured",
    layout: "split",
    body:
      paras(
        `The test harness checks a set of Lean files with both Lean ${pin.reference} and FrankenLean, then compares the resulting declarations after a fixed normalization. Agreeing on accept or reject is the first bar. Producing the same declarations, down to the terms Lean generates behind the scenes, is the harder one.`,
        `Today the two agree on the verdict for all ${t2.files} files. Of the ${t2.bothAccept} that both accept, the declarations written in the file come out identical in ${t2.primaryIdentical}, and every declaration is identical in ${t2.fullIdentical}.`,
      ) + differentialFigure(),
  }) +
  chapterClose;

/* ---------- 03 · Scale ---------- */
const coneFigure = figure({
  name: "cone",
  todo: "Pick an edit, then compare how much gets rebuilt.",
  state: "illustration",
  note: "A small example graph. Lake today reuses unchanged modules; rebuilding by declaration is the Ledger design (plan §13) and is not built yet.",
  body: `<div class="fig-tools">${seg(
    "edit",
    "The edit",
    [
      ["proof", "Change a proof"],
      ["statement", "Change a statement"],
      ["comment", "Change a comment"],
    ],
    "proof",
  )}${seg(
    "policy",
    "Rebuild policy",
    [
      ["file", "By file (Lean today)"],
      ["decl", "By declaration (design)"],
    ],
    "file",
  )}</div><div class="cone-stage"><svg class="cone" viewBox="0 0 720 296" role="img" aria-label="Twenty declarations in four files. The edited theorem is double_add in Basic.lean; the ones the chosen policy rebuilds are highlighted."></svg><noscript><p class="noscript">This graph needs JavaScript. Without it: editing one proof in Basic.lean makes Lake rebuild 15 of these 20 declarations; the declaration-level design rebuilds 1.</p></noscript></div>
<div class="cone-read"><p class="cone-count" aria-live="polite"><span class="num" data-rebuilt>15</span> of <span class="num" data-total>20</span> declarations elaborated again</p><ul class="cone-key" aria-label="Key"><li><i class="k-edit"></i>Edited</li><li><i class="k-re"></i>Elaborated again</li><li><i class="k-same"></i>Reused</li></ul></div>
<p class="cone-why" data-why></p>`,
});

const threadsFigure = () => {
  const longest = Math.max(...matrix.perWidthMinutes);
  return figure({
    name: "threads",
    todo: `The kernel re-check of all ${n(matrix.modules)} standard-library modules, run at three thread counts and compared.`,
    state: "measured",
    note: `Run of ${matrix.date}, the latest of ${matrix.runs} recorded; every run produced one digest at all widths. Class: one observation per run, not yet a per-commit guarantee. Source: `,
    body: `<div class="threads">${matrix.widths
      .map(
        (w, i) =>
          `<div class="thread-row"><span class="thread-w num">${w}<small>${w === 1 ? " thread" : " threads"}</small></span><div class="thread-bar" style="--w:${(100 * matrix.perWidthMinutes[i]!) / longest}%"><span class="num">${matrix.perWidthMinutes[i]!.toFixed(1)} min</span></div><code class="digest" title="${matrix.digests[i]}">${matrix.digests[i]!.slice(0, 16)}…</code></div>`,
      )
      .join("")}<p class="threads-sum">${icon("check")}<span>${copy(
      `${n(matrix.units)} checked declarations compared, ${matrix.diverging} differences, one SHA-256 digest at every width.`,
    )}</span></p></div>`,
  }).replace("Source: </figcaption>", `Source: ${source(paths.matrix, "corpus_thread_matrix")}</figcaption>`);
};

const AGENT_ITEMS: [state: State, text: string][] = [
  ["live", "`fln compare-challenge` judges generated proofs end to end, with JSON output and typed exit codes."],
  ["live", "`fln check-module --json` reports, under a versioned schema, every module it checked and the content hash of each file it read."],
  ["partial", "`fln goals --line N FILE` prints the goal state at a position as text or JSON, or draws it in the terminal with `--tui`. The full InfoView an editor shows is still open."],
  ["partial", `\`fln serve-mcp\` gives an agent source checking, goal states, snapshot forks and lemma search over MCP. It landed on ${cli.mcpSince}, after the latest status check.`],
  ["partial", "`fln replay` verifies a recorded trace and answers blame, impact and trust-cone queries over its proof graph. The elaborator does not record traces yet, so reproducible replay of a real build is still to come."],
  ["designed", "Tactics applied to a forked proof state under a budget, returning structured goals."],
  ["designed", "One shared import heap per toolchain, so a thousand search branches pay Mathlib's import cost once."],
];

const scale = () =>
  chapterOpen(chapter("scale")) +
  section({
    id: "cone",
    eyebrow: "Smaller rebuilds",
    title: "Edit one proof, rebuild only *what depends on it*.",
    state: "designed",
    layout: "split",
    body:
      paras(
        "Lake decides what to rebuild by file: when a file changes, every file that imports it is elaborated again, even if the change was inside a proof nobody else can see. On Mathlib that turns a one-line edit near the bottom of the graph into hours of work.",
        "FrankenLean's Ledger keys every declaration by the content of what it actually uses. A proof-only change stops at that declaration, a statement change rebuilds only declarations that mention it, and a comment rebuilds nothing. Module-level reuse works today; declaration-level invalidation is designed and not yet built.",
      ) + coneFigure,
  }) +
  section({
    id: "threads",
    eyebrow: "Determinism",
    title: "The same answer at *every thread count*.",
    state: "measured",
    layout: "split",
    body:
      paras(
        "Lean's community has filed bug reports where its asynchronous elaboration mode gave different results depending on how work was scheduled. FrankenLean treats determinism as a contract: the same inputs give the same environment, diagnostics and artifacts whatever the thread count, with a registered rule wherever an order would otherwise be free.",
        `The test suite checks that contract at 1, 8 and 32 threads for kernel-authored declarations and for the Prelude. At library scale it has been observed rather than guaranteed: the kernel re-check of the whole standard library, compared at 1, 8 and 32 threads, produced identical digests in all ${matrix.runs} recorded runs.`,
      ) + threadsFigure(),
  }) +
  section({
    id: "agents",
    eyebrow: "For agents",
    title: "A prover that agents *can drive*.",
    state: "partial",
    layout: "split",
    body:
      paras(
        "Automated proving pays costs that are not search: importing Mathlib for every worker, rebuilding a proof state for every branch, and parsing text written for people. FrankenLean is built to be driven by programs from the start.",
      ) +
      `<ul class="plan-list">${AGENT_ITEMS.map(([s, t]) => `<li>${chip(s)}<span>${copy(t)}</span></li>`).join("")}</ul>`,
  }) +
  chapterClose;

/* ---------- 04 · Trust ---------- */
const budgetFigure = figure({
  name: "budget",
  todo: "The trusted kernel against its line limit.",
  state: "measured",
  note: `${kernelUse.counted} Growing past the limit requires amending the plan first. Source: `,
  body: `<div class="budget"><div class="budget-bar"><div class="budget-fill" style="--w:${(100 * kernelUse.lines) / kernel.budget}%"><span class="num">${n(kernelUse.lines)} lines</span></div></div><div class="budget-scale"><span class="num">0</span><span class="num">${n(kernel.budget)} line limit</span></div>
<ul class="budget-facts"><li><span class="num">${n(kernel.budget - kernelUse.lines)}</span>${copy(`lines of headroom ${kernelUse.when}`)}</li><li><span class="num">0</span>lines of unsafe code in the kernel</li><li><span class="num">3</span>crates allowed unsafe code, ${n(unsafeSites)} sites, each in a ledger</li></ul></div>`,
}).replace("Source: </figcaption>", `Source: ${source("ci/WORKSPACE_GRAPH.txt", "ci/WORKSPACE_GRAPH.txt")}</figcaption>`);

const trust = () =>
  chapterOpen(chapter("trust")) +
  section({
    id: "kernel",
    eyebrow: "The line budget",
    title: `${n(kernel.budget)} lines, *counted on every change*.`,
    state: "live",
    layout: "split",
    body:
      paras(
        "The kernel exports exactly one authority: check a declaration against an environment and return a verdict. Nothing else in the codebase can admit a constant. The elaborator, tactics, rewriting engines and SAT solver are all untrusted; whatever they produce reaches your environment only after the kernel checks it.",
        "The kernel forbids unsafe Rust outright. Unsafe code exists in exactly three boundary crates, which may not depend on the kernel, and every site carries a ledger entry with its invariant and a safe fallback. The structure guard rejects any site without one.",
      ) + budgetFigure,
  }) +
  section({
    id: "closed",
    eyebrow: "No borrowed solvers",
    title: "Nothing in the trusted path *comes from elsewhere*.",
    state: "partial",
    layout: "split",
    body:
      paras(
        "Lean's trusted base includes its C++ kernel and the GMP library, and `bv_decide` proofs also depend on the external CaDiCaL solver and on compiled code that the kernel does not check. FrankenLean has its own bignums and its own SAT solver, Verdict, with its own proof checker, and accepts nothing from a solver without a checked certificate.",
        "Its dependencies are Rust's standard library, pinned FrankenSuite libraries, and the third-party crates those libraries pull in, each pinned by checksum in an allowlist that CI checks on every run. Lean's own sources run in exactly one place: the test harness, as the reference to compare against. There is no option to fall back to running Lean.",
      ),
  }) +
  section({
    id: "why",
    eyebrow: "Ask what a theorem trusts",
    title: "Every axiom a theorem rests on, *listed*.",
    state: "live",
    layout: "split",
    body:
      paras(
        "`fln why-trusts` follows one theorem's references through every type and proof body it reaches and lists the axioms at the end of them. A proof that used `native_decide` shows up there as the axiom `Lean.ofReduceBool`. `fln audit --tcb` takes a whole set of compiled modules and lists every axiom, unsafe definition and partial definition, module by module.",
        "Both read the files without re-checking them; that is what `check-olean` is for. Neither tracks native plugins yet.",
      ) +
      terminal("trust queries", [
        "# What does one theorem rest on?",
        `$ fln why-trusts --json Classical.em ${pinLib}`,
        '# "axioms": ["Classical.choice", "Quot.sound", "propext"]',
        "# Every axiom, unsafe and partial definition in a library",
        `$ fln audit --tcb --json --max-bytes 4294967296 ${pinLib}`,
      ]),
  }) +
  chapterClose;

/* ---------- 05 · Evidence ---------- */
const speedFigure = () => {
  const max = speed.councilSeconds;
  return figure({
    name: "speed",
    todo: "Re-checking Lean's whole standard library on the same 64-thread host.",
    state: "measured",
    note: `${speed.host}, shared with other work. FrankenLean ran with ${speed.jobs} jobs and both checkers; Lean's \`leanchecker\` uses one kernel. Source: `,
    body: `<div class="speed"><div class="speed-row"><span class="speed-name">Lean's <code>leanchecker</code></span><div class="speed-bar ref" style="--w:${Math.max(1.2, (100 * speed.leancheckerSeconds) / max)}%"></div><span class="num">${Math.round(speed.leancheckerSeconds)} s</span></div>
<div class="speed-row"><span class="speed-name">FrankenLean, two checkers</span><div class="speed-bar fln" style="--w:100%"></div><span class="num">${n(speed.councilSeconds)} s</span></div>
<p class="speed-sum"><span class="num big">${speed.ratio.toFixed(1)}×</span><span>${copy(
      `slower in wall time. On one thread, FrankenLean's kernel alone uses ${speed.k1CpuRatio}× the CPU time of Lean's replay. The full run also puts every declaration through the second checker, and in the kernel-only runs the barrier at each module boundary limits the speedup from 1 to 32 threads to ${speed.k1Scaling32}×.`,
    )}</span></p></div>`,
  }).replace("Source: </figcaption>", `Source: ${source(paths.pg1, "pg1_baseline/v4.32.0.json")}</figcaption>`);
};

const LEVELS: [level: string, text: string][] = [
  ["L0", "Recognized: inventoried, answers with a precise refusal"],
  ["L1", "Shape-compatible: names and shapes exist"],
  ["L2", "Behavioral: a gated corpus passes"],
  ["L3", "Differentially closed: no unclassified divergence"],
  ["L4", "Drop-in attested: unchanged projects and editors pass"],
];
const parityFigure = () =>
  figure({
    name: "parity",
    todo: "Every row of the Parity Ledger, by evidence level. A 1.0 release needs every required row at L4.",
    state: "measured",
    note: `${parity.rows} rows, one per symbol or rule. Source: `,
    body: `<ol class="levels">${LEVELS.map(([l, text]) => {
      const count = parity.levels[l] ?? 0;
      return `<li class="level${count ? "" : " empty"}"><span class="lv num">${l}</span><div class="lv-bar"><i style="--w:${(100 * count) / parity.rows}%"></i></div><span class="lv-n num">${count}</span><p>${escape(text)}</p></li>`;
    }).join("")}</ol>`,
  }).replace("Source: </figcaption>", `Source: ${source(paths.parity)}</figcaption>`);

const evidence = () =>
  chapterOpen(chapter("evidence")) +
  section({
    id: "speed",
    eyebrow: "Speed today",
    title: `About ${Math.round(speed.ratio)}× slower than Lean, *for now*.`,
    state: "measured",
    layout: "split",
    body:
      paras(
        `Re-checking the whole standard library took FrankenLean ${minutes(speed.councilSeconds)}. Lean's own replay checker does it in about ${Math.round(speed.leancheckerSeconds)} seconds on the same host, with one kernel instead of two; the two runs were measured on different days.`,
        "The design target is a check that keeps pace with Lean while doing more, and the performance gate for it is still open. The number is here because a page about evidence should show the measurement that flatters the project least.",
      ) + speedFigure(),
  }) +
  section({
    id: "parity",
    eyebrow: "Parity, row by row",
    title: "Compatibility is a *ledger*, never a percentage.",
    state: "measured",
    layout: "split",
    body:
      paras(
        "Every symbol and kernel rule that FrankenLean promises to match gets a row: its level, the oracle it was compared against, the fixtures that prove it, and how fresh the evidence is. A level moves only when evidence moves it.",
        `Today ${parity.levels.L2 ?? 0} of the ${parity.rows} rows are at L2, behaviorally matched against the pinned Lean binary. No row has reached L3 or L4.`,
      ) + parityFigure(),
  }) +
  section({
    id: "status",
    eyebrow: "Where it stands",
    title: "Usable as a judge, *not yet as a toolchain*.",
    state: "partial",
    layout: "split",
    body:
      paras(
        `From the status check of ${reality.date}: “${reality.headline}”`,
        `The project is ${n(history.commits)} commits old, started on ${history.first}, with ${n(history.closed)} of ${n(history.beads)} tracked work items closed. There is no release yet, and as of that check CI had not passed its full product gate since September 25.`,
      ) +
      `<div class="cta"><a class="btn" href="/status/">Full status, item by item${icon("right")}</a><a class="btn ghost" href="${repoUrl}/blob/main/IMPLEMENTATION_STATUS.md" rel="noopener">The status file on GitHub${icon("out")}</a></div>`,
  }) +
  chapterClose;

/* ---------- Close ---------- */
const ROLES: [icon: Parameters<typeof icon>[0], who: string, text: string, href: string, cta: string][] = [
  [
    "layers",
    "Library maintainers",
    "Re-check your built library on an independent kernel today, and follow the declaration-level build work that targets Mathlib's rebuild times.",
    "/start/#recheck",
    "Re-check a library",
  ],
  [
    "bot",
    "AI-for-math teams",
    "Judge generated proofs with `compare-challenge`, and connect an agent to `fln serve-mcp` for source checks, goal states and lemma search. Tactics on forked proof states and a shared Mathlib import heap are still design.",
    "/start/#judge",
    "Judge a proof",
  ],
  [
    "shield",
    "Verification and audit",
    "A budgeted kernel, a second checker, receipts that state their limits, sealed capsules and `why-trusts` for every theorem.",
    "#trust",
    "What you trust",
  ],
  [
    "engine",
    "Rust developers",
    "The same engine is a Rust library, `fln`, that takes its capabilities from the caller. Its API is usable and its capability contract is still partial.",
    `${repoUrl}/tree/main/crates/fln`,
    "The fln crate",
  ],
];
const close = () => `
<section class="close" aria-labelledby="close-title"><div class="lattice" aria-hidden="true"></div><div class="wrap">
<div class="close-head reveal"><p class="kick">Who it is for</p><h2 class="d2" id="close-title">${title("Start with *the part that works*.")}</h2><p class="lede">${copy(
  "Building from source takes one script and one `cargo build`. Checking an import-free theorem needs no Lean installation at all.",
)}</p><div class="cta"><a class="btn go" href="/start/">Get started${icon("right")}</a><a class="btn" href="${repoUrl}" rel="noopener">${icon("github")}<span>Source on GitHub</span></a></div></div>
<ul class="roles">${ROLES.map(
  ([ic, who, text, href, cta]) =>
    `<li class="role reveal"><span class="role-ic">${icon(ic)}</span><h3>${escape(who)}</h3><p>${copy(text)}</p><a class="role-go" href="${href}"${href.startsWith("http") ? ' rel="noopener"' : ""}>${escape(cta)}${icon(href.startsWith("http") ? "out" : "right")}</a></li>`,
).join("")}</ul></div></section>`;

export const home = (data: { stdlib: string; corpus: string }) =>
  hero(data) + stats() + judge() + formats() + scale() + trust() + evidence() + close();

