import { cli, corpus, history, unpublished, matrix, n, parity, paths, reality, speed, stdlib, t2 } from "./data";
import { and, chip, copy, escape, icon, repoUrl, source, title } from "./parts";

/**
 * A row of the dated check that says commands exit 5, when the CLI's tests at this commit no longer
 * expect some of them to: the row is quoted as written, and this note says what changed since.
 */
function since(entry: string, result: string) {
  if (!/exits? 5/.test(result)) return "";
  const verbs = [...entry.matchAll(/`([^`]+)`/g)].map((m) => m[1]!.replace(/^fln /, ""));
  if (verbs.every((v) => cli.exit5.includes(v))) return "";
  return `<span class="since">${copy(
    `Since this check, the CLI's [tests](${repoUrl}/blob/main/${paths.verbsTest}) expect only ${and(cli.exit5.map((v) => `\`fln ${v}\``))} to exit 5.`,
  )}</span>`;
}

/** The completion condition, without the leading list of tracker ids. */
const doneWhen = (s: string) => s.replace(/^(`[^`]+`(?:,\s*)?)+\.\s*/, "");

const RECEIPTS: [what: string, value: string, date: string, path: string, state: "measured" | "provisional"][] = [
  ["Standard library re-check, both checkers", `${n(stdlib.declarations)} declarations, ${stdlib.failed} failed`, stdlib.date, paths.stdlibReceipt, "measured"],
  [
    "Standard library + Mathlib",
    `${n(corpus.declarations)} declarations accepted, ${corpus.failed} failed, ${corpus.inconclusive} inconclusive, ${corpus.blocked} blocked`,
    corpus.date,
    paths.corpusReceipt,
    "provisional",
  ],
  [
    "Thread-count comparison of the kernel re-check",
    `${n(matrix.units)} declarations at ${matrix.widths.join(", ")} threads, ${matrix.diverging} differences`,
    matrix.date,
    paths.matrix,
    "measured",
  ],
  ["Speed against Lean's leanchecker", `${speed.ratio.toFixed(1)}× slower in wall time`, speed.date, paths.pg1, "measured"],
  ["Source files compared with Lean", `${t2.verdictsAgree} of ${t2.files} verdicts agree, ${t2.fullIdentical} fully identical`, "rolling", paths.t2, "measured"],
  ["Parity Ledger", `${parity.rows} rows: ${["L0", "L1", "L2", "L3", "L4"].map((l) => `${parity.levels[l]} ${l}`).join(", ")}`, "rolling", paths.parity, "measured"],
];

export const status = () => `
<section class="page-head"><div class="wrap"><p class="kick">Status · checked ${escape(reality.date)}</p><h1 class="d2">${title("Where FrankenLean *stands*.")}</h1>
<p class="lede">${copy(reality.headline)}</p>
<p class="page-note">${copy(
  `This page is generated from [IMPLEMENTATION_STATUS.md](${repoUrl}/blob/main/IMPLEMENTATION_STATUS.md) and the evidence files it cites, at commit \`${history.head}\`. It quotes the latest reality check instead of paraphrasing it.${unpublished ? ` ${unpublished}` : ""}`,
)}</p></div></section>
<div class="wrap status">
<section class="block" id="runs" aria-labelledby="runs-title"><h2 class="d3" id="runs-title">${title("What you can *run*")}</h2><p class="block-lede">${copy(
  `Entry points exercised with fresh binaries in the ${reality.date} check, and what each returned.`,
)}</p>
<div class="table-scroll" tabindex="0" role="region" aria-label="Entry points and results"><table class="ledger"><thead><tr><th scope="col">Entry point</th><th scope="col">Result</th></tr></thead><tbody>${reality.live
  .map((r) => `<tr><th scope="row">${copy(r.entry)}</th><td>${copy(r.result)}${since(r.entry, r.result)}</td></tr>`)
  .join("")}</tbody></table></div></section>
<section class="block" id="evidence" aria-labelledby="evidence-title"><h2 class="d3" id="evidence-title">${title("Measured *results*")}</h2><p class="block-lede">${copy(
  "Each figure on the home page, with the file it comes from. A provisional run has its authority withheld until a newer binary re-runs the modules it left unresolved.",
)}</p>
<ul class="receipts">${RECEIPTS.map(
  ([what, value, date, path, state]) =>
    `<li><div class="r-head"><h3>${escape(what)}</h3>${chip(state, state === "provisional" ? "Provisional" : "Measured")}</div><p class="r-value">${copy(value)}</p><p class="r-meta"><span class="num">${escape(date)}</span>${source(path)}</p></li>`,
).join("")}</ul></section>
<section class="block" id="plan" aria-labelledby="plan-title"><h2 class="d3" id="plan-title">${title("The plan, *item by item*")}</h2><p class="block-lede">${copy(
  `The ${reality.vision.length} commitments of the design plan, where each stands, and what would finish it. Quoted from the ${reality.date} check.`,
)}</p>
<ol class="vision">${reality.vision
  .map(
    (v) =>
      `<li><span class="v-n num">${String(v.n).padStart(2, "0")}</span><div class="v-body"><h3>${copy(v.vision)}</h3><p class="v-state">${copy(v.state)}</p><p class="v-done"><span class="micro">Done when</span>${copy(doneWhen(v.done))}</p></div></li>`,
  )
  .join("")}</ol></section>
<section class="block" id="read" aria-labelledby="read-title"><h2 class="d3" id="read-title">${title("Read *further*")}</h2>
<div class="cta"><a class="btn" href="${repoUrl}/blob/main/IMPLEMENTATION_STATUS.md" rel="noopener">Implementation status${icon("out")}</a><a class="btn" href="${repoUrl}/blob/main/COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md" rel="noopener">The design plan${icon("out")}</a><a class="btn ghost" href="/start/">Get started${icon("right")}</a></div></section></div>`;
