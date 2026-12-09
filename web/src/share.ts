/**
 * Renders the link-preview cards (1200×630 JPEG) in media/share/ from the same data as the site:
 * home.jpg races the six landmark runs, start.jpg shows a proof being judged, roadmap.jpg lays out
 * the measured milestones. Run with `bun run share` after the numbers change.
 */
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { homedir } from "node:os";
import { join, resolve } from "node:path";
import { chromium } from "playwright-core";
import { hms, landmarks, matrix, n, reality, scorecard, stdlib, t2 } from "./data";
import { label } from "./home";

const root = resolve(import.meta.dir, "..");
const font = (pkg: string, file: string) =>
  `data:font/woff2;base64,${readFileSync(join(root, "node_modules/@fontsource-variable", pkg, "files", `${file}.woff2`)).toString("base64")}`;
const esc = (s: string) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

const MARK = `<svg viewBox="0 0 40 40"><path d="M13 2.5v5M20 2.5v5M27 2.5v5M10 5h20" fill="none" stroke="#c4b5fd" stroke-width="1.6" stroke-linecap="round" opacity=".7"/><rect x="5" y="5" width="30" height="30" rx="8" fill="rgb(167 139 250/.12)" stroke="#a78bfa" stroke-width="2"/><rect x="1" y="16.5" width="4" height="7" rx="1.5" fill="#a78bfa"/><rect x="35" y="16.5" width="4" height="7" rx="1.5" fill="#a78bfa"/><path d="M15 12.5v15" stroke="#fff" stroke-width="3" stroke-linecap="round"/><path d="M15 20h12" stroke="#4ade80" stroke-width="3" stroke-linecap="round"/></svg>`;

const BASE = `
@font-face{font-family:Inter;src:url(${font("inter", "inter-latin-opsz-normal")}) format("woff2");font-weight:100 900}
@font-face{font-family:Mono;src:url(${font("jetbrains-mono", "jetbrains-mono-latin-wght-normal")}) format("woff2");font-weight:100 800}
*{box-sizing:border-box;margin:0;padding:0}
body{width:1200px;height:630px;overflow:hidden;background:#06060d;color:#ecebf6;font-family:Inter;position:relative}
.lat{position:absolute;inset:0;background-image:linear-gradient(rgb(200 190 255/.055) 1px,transparent 1px),linear-gradient(90deg,rgb(200 190 255/.055) 1px,transparent 1px);background-size:56px 56px;mask-image:radial-gradient(ellipse 80% 85% at 25% 25%,#000 15%,transparent 80%)}
.glow{position:absolute;inset:0;background:radial-gradient(42% 58% at 82% 52%,rgb(74 222 128/.13),transparent 70%),radial-gradient(40% 55% at 6% 4%,rgb(167 139 250/.24),transparent 70%)}
.brand{position:absolute;left:64px;top:52px;display:flex;align-items:center;gap:14px;font-weight:800;font-size:28px;letter-spacing:-.03em;color:#fff}
.brand svg{width:46px;height:46px}
.tagline{position:absolute;right:64px;top:62px;font:600 15px Mono;letter-spacing:.14em;text-transform:uppercase;color:#a09eba}
h1{font-weight:800;color:#fff;letter-spacing:-.048em;line-height:.98}
h1 em{font-style:normal;background:linear-gradient(96deg,#bbf7d0,#4ade80 45%,#22d3ee);-webkit-background-clip:text;color:transparent}
h1 .v{background:linear-gradient(96deg,#e9d5ff,#c4b5fd 35%,#a78bfa 65%,#818cf8);-webkit-background-clip:text;color:transparent}
.sub{color:#c9c7de;font-size:23px;line-height:1.42}
.sub b{color:#fff;font-weight:700}
.foot{position:absolute;left:64px;right:64px;bottom:44px;display:flex;justify-content:space-between;font:500 16px Mono;letter-spacing:.1em;text-transform:uppercase;color:#85839f}
.foot span:first-child{color:#c4b5fd}
.num{font-family:Mono;font-variant-numeric:tabular-nums}
`;
const page = (css: string, body: string) =>
  `<!doctype html><html><head><meta charset="utf-8"><style>${BASE}${css}</style></head><body><div class="lat"></div><div class="glow"></div>
<div class="brand">${MARK}FrankenLean</div><p class="tagline">The Lean 4 toolchain · in Rust</p>${body}</body></html>`;

/* ---------- Home: the race ---------- */
const longest = Math.max(...landmarks.map((l) => l.stock));
const home = page(
  `
.copy{position:absolute;left:64px;top:146px;width:520px}
h1{font-size:68px}
.sub{margin-top:26px}
.race{position:absolute;right:56px;top:120px;width:540px;padding:20px 24px 18px;border:1.5px solid rgb(200 190 255/.16);border-radius:22px;background:rgb(13 12 26/.88)}
.rhead{display:flex;justify-content:space-between;align-items:baseline;font:600 13px Mono;letter-spacing:.12em;text-transform:uppercase;color:#85839f}
.rhead b{font-size:15px;color:#ecebf6;letter-spacing:.02em}
.row{margin-top:11px}
.name{display:flex;justify-content:space-between;font-size:15px;font-weight:600;color:#dcdaf0}
.name .x{font:700 15px Mono;color:#4ade80}
.bar{height:8px;border-radius:4px;margin-top:4px}
.stock{background:linear-gradient(90deg,#6b6888,#8e8bab)}
.fln{background:linear-gradient(90deg,#16a34a,#4ade80);box-shadow:0 0 14px rgb(74 222 128/.45)}
.key{display:flex;gap:22px;margin-top:14px;font:500 13px Mono;color:#a09eba}
.key i{display:inline-block;width:14px;height:8px;border-radius:4px;margin-right:8px;vertical-align:1px}
`,
  `<div class="copy" data-block><h1>Lean's landmark proofs, verified <em>${scorecard.speedup.toFixed(1)}× faster.</em></h1>
<p class="sub">Six landmark formalizations, <b>${(scorecard.declarations / 1e6).toFixed(1)} million</b> declarations, re-verified by <b>two independent kernels</b> written in memory-safe Rust.</p></div>
<div class="race" data-block><div class="rhead"><span>Wall clock, same machine</span><b class="num">${hms(scorecard.stock)} → ${hms(scorecard.fln)}</b></div>
${landmarks
  .map(
    (l) => `<div class="row"><p class="name"><span>${esc(label(l))}</span><span class="x">${l.speedup.toFixed(1)}×</span></p>
<div class="bar stock" style="width:${((100 * l.stock) / longest).toFixed(1)}%"></div><div class="bar fln" style="width:${((100 * l.fln) / longest).toFixed(1)}%"></div></div>`,
  )
  .join("")}
<p class="key"><span><i class="stock"></i>Lean's leanchecker</span><span><i class="fln"></i>FrankenLean</span></p></div>
<div class="foot"><span>frankenlean.com</span><span>Open source · two kernels · one verdict</span></div>`,
);

/* ---------- Get started: a proof being judged ---------- */
// The terminal prints the recorded GRH run: its real command (paths shortened) and real result fields.
type Run = { id: string; frankenlean: { result: Record<string, unknown>; time: Record<string, string> } };
const runs = (JSON.parse(readFileSync(join(root, "evidence/landmarks.json"), "utf8")) as { targets: Run[] }).targets;
const grh = runs.find((t) => t.id === "grh");
if (!grh) throw new Error("evidence/landmarks.json no longer records the GRH run the start card prints");
const argv = grh.frankenlean.time["Command being timed"] ?? "";
const config = argv.match(/ --config (\S+)/)?.[1]?.split("/").pop();
const jobs = argv.match(/ --jobs (\d+)/)?.[1];
if (!config || !jobs || !/ --json /.test(argv)) throw new Error("the GRH run's recorded command is not the compare-challenge --config … --jobs N --json form");
const FIELDS = ["outcome", "authority", "checkers", "solutionDeclarations", "usedAxioms", "forbiddenAxiomsFound"];
const json = (v: unknown): string =>
  Array.isArray(v) ? `[${v.map(json).join(", ")}]` : `<span class="s">${esc(JSON.stringify(v))}</span>`;
const fields = FIELDS.map((k) => {
  if (!(k in grh.frankenlean.result)) throw new Error(`the GRH result has no ${k} field`);
  return `  <span class="k">"${k}"</span>: ${json(grh.frankenlean.result[k])}`;
});
const start = page(
  `
.copy{position:absolute;left:64px;top:150px;width:468px}
h1{font-size:72px}
.sub{margin-top:28px;font-size:22px}
.term{position:absolute;right:56px;top:128px;width:594px;border:1.5px solid rgb(200 190 255/.16);border-radius:20px;background:rgb(11 10 22/.94);overflow:hidden}
.tbar{display:flex;gap:8px;align-items:center;padding:14px 18px;border-bottom:1px solid rgb(200 190 255/.1);font:600 12px Mono;letter-spacing:.12em;text-transform:uppercase;color:#85839f}
.tbar i{width:11px;height:11px;border-radius:50%;background:#2c2a44}
.tbar span{margin-left:10px}
pre{padding:18px 20px 22px;font:500 15px/1.62 Mono;color:#c9c7de;white-space:pre}
.p{color:#a78bfa}.k{color:#93c5fd}.s{color:#4ade80}.c{color:#85839f}
`,
  `<div class="copy" data-block><h1>Run it on <span class="v">your own proofs.</span></h1>
<p class="sub">Check a theorem with <b>no Lean installed</b>, re-check a compiled library, judge a proof against its published statement, or seal it into one file anyone can verify.</p></div>
<div class="term" data-block><p class="tbar"><i></i><i></i><i></i><span>Judging the GRH formalization</span></p>
<pre><span class="p">$</span> fln compare-challenge --config ${esc(config)} \\
    --jobs ${jobs} --json lib/lean …
<span class="c">{</span>
${fields.join(",\n")},
  <span class="c">…</span>
<span class="c">}</span></pre></div>
<div class="foot"><span>frankenlean.com/start</span><span>Build · check · judge · seal</span></div>`,
);

/* ---------- Roadmap: the measured milestones ---------- */
const TILES: [value: string, text: string][] = [
  [`${scorecard.speedup.toFixed(2)}×`, "faster than leanchecker on six landmark proofs"],
  [n(stdlib.declarations), "standard-library declarations, both checkers, 0 failures"],
  [matrix.widths.join(" · "), "threads, one answer: the same digest at every width"],
  [n(reality.rebuildBytes), "bytes of Lean's Prelude, rebuilt identically"],
  [`${t2.verdictsAgree} / ${t2.files}`, "source files reach Lean's own verdict"],
  [`${((100 * reality.parserExact) / reality.parserTotal).toFixed(2)}%`, "of commands parse to Lean's exact syntax tree"],
];
if (stdlib.failed !== 0) throw new Error("The roadmap card says 0 failures; the stdlib receipt no longer does.");
const roadmap = page(
  `
h1{position:absolute;left:64px;top:124px;font-size:62px}
.grid{position:absolute;left:64px;right:64px;top:232px;display:grid;grid-template-columns:repeat(3,1fr);gap:16px}
.tile{padding:18px 22px 16px;border:1.5px solid rgb(200 190 255/.14);border-radius:18px;background:rgb(13 12 26/.86)}
.tile .num{font-size:36px;font-weight:700;letter-spacing:-.03em;color:#4ade80;line-height:1}
.tile p{margin-top:10px;font-size:16.5px;line-height:1.35;color:#c9c7de}
`,
  `<h1 data-block>From landmark proofs <span class="v">to all of Lean.</span></h1>
<div class="grid" data-block>${TILES.map(([v, t]) => `<div class="tile"><p class="num">${esc(v)}</p><p>${esc(t)}</p></div>`).join("")}</div>
<div class="foot"><span>frankenlean.com/status</span><span>Every number read from the repository</span></div>`,
);

const browser = await chromium.launch({
  executablePath: process.env.CHROME ?? join(homedir(), ".cache/ms-playwright/chromium-1255/chrome-linux64/chrome"),
});
try {
  const tab = await browser.newPage({ viewport: { width: 1200, height: 630 }, deviceScaleFactor: 1 });
  mkdirSync(join(root, "media/share"), { recursive: true });
  for (const [name, html] of [
    ["home", home],
    ["start", start],
    ["roadmap", roadmap],
  ] as const) {
    await tab.setContent(html, { waitUntil: "load" });
    await tab.evaluate(() => document.fonts.ready);
    // Content that spills past 1200×630 is cropped in every preview; blocks that touch each other
    // or the brand row and footer read as a layout bug.
    const fault = await tab.evaluate(() => {
      const boxes = (sel: string) => [...document.querySelectorAll(sel)].map((e) => e.getBoundingClientRect());
      if (boxes("body *").some((r) => r.width > 0 && (r.right > 1200.5 || r.bottom > 630.5))) return "content runs past the card";
      const blocks = boxes("[data-block]");
      const chrome = [...boxes(".brand"), ...boxes(".tagline"), ...boxes(".foot span")];
      const meet = (a: DOMRect, b: DOMRect) => a.left < b.right + 12 && b.left < a.right + 12 && a.top < b.bottom + 12 && b.top < a.bottom + 12;
      for (const [i, a] of blocks.entries()) {
        if (blocks.slice(i + 1).some((b) => meet(a, b))) return "two content blocks touch";
        if (chrome.some((c) => meet(a, c))) return "a content block touches the brand row or footer";
      }
      return "";
    });
    if (fault) throw new Error(`media/share/${name}.jpg: ${fault}`);
    const jpeg = await tab.screenshot({ type: "jpeg", quality: 90 });
    writeFileSync(join(root, `media/share/${name}.jpg`), jpeg);
    console.log(`Wrote media/share/${name}.jpg (${(jpeg.length / 1024).toFixed(0)} KB)`);
  }
} finally {
  await browser.close();
}
