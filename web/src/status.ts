import { atPin, cli, history, hms, kernel, matrix, n, paths, pin, reality, scorecard, stdlib, t2, unpublished } from "./data";
import { chip, copy, escape, icon, repoUrl, source, title } from "./parts";

/** The completion condition, without the leading list of tracker ids. */
const doneWhen = (s: string) => s.replace(/^(`[^`]+`(?:,\s*)?)+\.\s*/, "");
/** A plan commitment's name, without its section and gate references: "Certificates and transparency (B3, §8.6)". */
const named = (s: string) => s.replace(/\s*\([^)]*(?:§|\b[BGSKW]\d)[^)]*\)\s*$/, "");

const IMPLEMENTATION_STATUS = "IMPLEMENTATION_STATUS.md";
const MILESTONES: [value: string, what: string, detail: string, date: string, path: string][] = [
  [
    `${scorecard.speedup.toFixed(2)}×`,
    `faster than Lean's checker on ${scorecard.targetsWord} landmark proofs`,
    `${hms(scorecard.stock)} of \`leanchecker --fresh\` in ${hms(scorecard.fln)} of wall clock with ${scorecard.jobs} jobs, ${n(scorecard.declarations)} declaration checks through both kernels.`,
    scorecard.recorded,
    paths.landmarks,
  ],
  [
    String(scorecard.matched),
    "landmark theorems matched to their published statements",
    `\`fln compare-challenge\` checked each one against the challenge file its authors released. All ${scorecard.theorems} landmark theorems were verified with only \`propext\`, \`Quot.sound\` and \`Classical.choice\` allowed.`,
    scorecard.recorded,
    paths.landmarks,
  ],
  [
    n(stdlib.declarations),
    "declarations of Lean's standard library re-checked",
    `All ${n(stdlib.modules)} modules of Lean ${pin.reference}, both checkers on every declaration, ${stdlib.failed} failures.`,
    stdlib.date,
    paths.stdlibReceipt,
  ],
  [
    `${matrix.widths.join(" · ")}`,
    "threads, one answer",
    `${n(matrix.units)} kernel verdicts hash to the same digest at every width: ${matrix.diverging} differences.`,
    matrix.date,
    paths.matrix,
  ],
  [
    n(reality.rebuild.bytes),
    "bytes of Lean's Prelude rebuilt identically",
    `\`fln olean verify-rebuild\` decodes Lean's own \`Init.Prelude\` files and re-encodes all three \`.olean\` parts byte for byte.${atPin(reality.rebuild.pin, "sentence")}`,
    reality.rebuild.date,
    IMPLEMENTATION_STATUS,
  ],
  [
    `${t2.verdictsAgree} / ${t2.files}`,
    "source files reach Lean's verdict",
    `Elaborated from source by both toolchains and compared declaration by declaration; in ${t2.primaryIdentical}, every declaration matches Lean's by name and type.${atPin(t2.pin, "sentence")}`,
    t2.date,
    paths.t2,
  ],
  [
    `${((100 * reality.parser.exact) / reality.parser.total).toFixed(2)}%`,
    "of commands parse to Lean's exact syntax tree",
    `${n(reality.parser.exact)} of ${n(reality.parser.total)} commands across ${n(reality.parser.files)} files.${atPin(reality.parser.pin, "sentence")}`,
    reality.parser.date,
    IMPLEMENTATION_STATUS,
  ],
  [
    String(cli.mcpTools.length),
    "MCP tools for AI agents, tested end to end",
    `${cli.mcpTools.map((t) => `\`${t}\``).join(", ")}, each driven over stdio by the CLI's own tests.`,
    "this commit",
    paths.mcpTest,
  ],
  ...(kernel.loc === undefined
    ? []
    : ([
        [
          n(kernel.loc),
          `lines in the trusted kernel, of ${n(kernel.budget)} allowed`,
          "Counted on every change by the repository's structure guard. No unsafe code, no third-party crates.",
          "this commit",
          "crates/fln-kernel",
        ],
      ] as [string, string, string, string, string][])),
];

export const status = () => `
<section class="page-head"><div class="wrap"><p class="kick">Roadmap</p><h1 class="d2">${title("From landmark proofs *to all of Lean*.")}</h1>
<p class="lede">${copy(
  `FrankenLean already re-verifies ${scorecard.targetsWord} landmark Lean formalizations ${scorecard.speedup.toFixed(1)}× faster than Lean's own checker, re-encodes Lean's Prelude byte for byte, and builds modules that Lean itself imports. ${
    reality.road.kind === "promises"
      ? `The design plan makes ${reality.road.items.length} product promises. Here is what has landed, with the file behind each number, and the test that would settle each promise.`
      : `The design plan makes ${reality.road.items.length} commitments in all. Here is what has landed, with the file behind each number, and the next milestone for every part of the plan.`
  }`,
)}</p>
<p class="page-note">${copy(
  `Generated from [${IMPLEMENTATION_STATUS}](${repoUrl}/blob/main/${IMPLEMENTATION_STATUS}) and the evidence files it cites, at commit \`${history.head}\`.${unpublished ? ` ${unpublished}` : ""}`,
)}</p></div></section>
<div class="wrap status">
<section class="block" id="landed" aria-labelledby="landed-title"><h2 class="d3" id="landed-title">${title("Landed, *with receipts*")}</h2><p class="block-lede">${copy(
  "Each number is read from the file linked under it when this site is built.",
)}</p>
<ul class="receipts">${MILESTONES.map(
  ([value, what, detail, date, path]) =>
    `<li><div class="r-head"><p class="r-big num">${escape(value)}</p>${chip("measured", "Measured")}</div><h3>${escape(what)}</h3><p class="r-value">${copy(detail)}</p><p class="r-meta"><span class="num">${escape(date)}</span>${source(path)}</p></li>`,
).join("")}</ul></section>
<section class="block" id="plan" aria-labelledby="plan-title"><h2 class="d3" id="plan-title">${title("The road *ahead*")}</h2><p class="block-lede">${copy(
  reality.road.kind === "promises"
    ? `The ${reality.road.items.length} product promises of the [design plan](${repoUrl}/blob/main/COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md), each with the test that would settle it, quoted from the status check of ${reality.road.date}.`
    : `The ${reality.road.items.length} commitments of the [design plan](${repoUrl}/blob/main/COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md), each with the milestone that completes it, quoted from the status check of ${reality.road.date}.`,
)}</p>
<ol class="vision">${reality.road.items
  .map((item) =>
    reality.road.kind === "promises"
      ? `<li><span class="v-n num">${String(item.n).padStart(2, "0")}</span><div class="v-body"><h3>${copy(item.name)}</h3><p class="v-done"><span class="micro">What would settle it</span>${copy(item.next)}</p></div></li>`
      : `<li><span class="v-n num">${String(item.n).padStart(2, "0")}</span><div class="v-body"><h3>${copy(named(item.name))}</h3><p class="v-done"><span class="micro">Next milestone</span>${copy(doneWhen(item.next))}</p></div></li>`,
  )
  .join("")}</ol></section>
<section class="block" id="read" aria-labelledby="read-title"><h2 class="d3" id="read-title">${title("Read *further*")}</h2>
<div class="cta"><a class="btn" href="${repoUrl}/blob/main/${IMPLEMENTATION_STATUS}" rel="noopener">Implementation status${icon("out")}</a><a class="btn" href="${repoUrl}/blob/main/COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md" rel="noopener">The design plan${icon("out")}</a><a class="btn ghost" href="/start/">Get started${icon("right")}</a></div></section></div>`;
