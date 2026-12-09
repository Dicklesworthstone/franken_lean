import { cpSync, existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { history, kernel, mapData, matrix, n, scorecard, stdlib } from "./data";
import { home, homeNav, type Live } from "./home";
import { origin, shell, type Shell } from "./layout";
import { missing } from "./missing";
import { start } from "./start";
import { status } from "./status";

const root = resolve(import.meta.dir, "..");
// Every output file keeps a stable name and is overwritten in place, so a rebuild never deletes
// anything and leaves nothing stale behind. Content hashes travel in ?v= query strings instead.
const out = join(root, "dist");
mkdirSync(out, { recursive: true });

function emit(path: string, data: string | Uint8Array) {
  const dest = join(out, path);
  mkdirSync(dirname(dest), { recursive: true });
  writeFileSync(dest, data);
}
const hash = (data: string | Uint8Array) => Bun.hash(data).toString(16).padStart(16, "0").slice(0, 10);
const versions = new Map<string, string>();
/** A static file's address, with its content hash, so a deploy never mixes two versions. */
function asset(file: string) {
  if (!versions.has(file)) versions.set(file, `${file}?v=${hash(readFileSync(join(root, "static", file)))}`);
  return versions.get(file)!;
}

/* ---------- Scripts ---------- */
const bundle = await Bun.build({
  entrypoints: [join(root, "src/client/home.ts")],
  target: "browser",
  format: "esm",
  minify: true,
  naming: "[name].[ext]",
});
if (!bundle.success) throw new AggregateError(bundle.logs, "The figures did not bundle");
if (bundle.outputs.length !== 1) throw new Error(`Expected one client bundle, got ${bundle.outputs.length}`);
const clientBytes = new Uint8Array(await bundle.outputs[0]!.arrayBuffer());
emit("/assets/home.js", clientBytes);
const client = `/assets/home.js?v=${hash(clientBytes)}`;

// The engine's workers load as their own module, so they get their own file.
const workerBundle = await Bun.build({
  entrypoints: [join(root, "src/client/engine-worker.ts")],
  target: "browser",
  format: "esm",
  minify: true,
  naming: "[name].[ext]",
});
if (!workerBundle.success) throw new AggregateError(workerBundle.logs, "The engine worker did not bundle");
const workerBytes = new Uint8Array(await workerBundle.outputs[0]!.arrayBuffer());
emit("/assets/engine-worker.js", workerBytes);

/* ---------- The in-browser engines, built by engine/build.sh ---------- */
const engineDir = join(root, "engine/dist");
function engineFile(name: string) {
  const path = join(engineDir, name);
  if (!existsSync(path)) throw new Error(`${path} is missing. Run \`bun run wasm\` (engine/build.sh) first.`);
  const bytes = readFileSync(path);
  emit(`/engine/${name}`, bytes);
  return { url: `/engine/${name}?v=${hash(bytes)}`, bytes };
}
const seal = JSON.parse(readFileSync(join(engineDir, "init-core.seal.json"), "utf8")) as {
  outcome: string;
  status: string;
  modules_verified: number;
  declarations_verified: number;
  bytes: number;
};
if (seal.outcome !== "complete" || seal.status !== "sealed") throw new Error("The site's capsule was not sealed cleanly.");
const engineAsset = engineFile("fln-engine.wasm.gz");
const judgeAsset = engineFile("fln-wasm-judge.wasm.gz");
const capsuleAsset = engineFile("init-core.flnpack.gz");
const indexAsset = engineFile("init-core.index.json");
const index = JSON.parse(indexAsset.bytes.toString("utf8")) as { kinds: string[]; rows: [string, number, number, string[]][] };
const kindCounts = index.kinds
  .map((k, i) => [k, index.rows.filter((r) => r[2] === i).length] as [string, number])
  .sort((a, b) => b[1] - a[1]);
const live: Live = {
  engine: engineAsset.url,
  worker: `/assets/engine-worker.js?v=${hash(workerBytes)}`,
  judge: judgeAsset.url,
  capsule: capsuleAsset.url,
  index: indexAsset.url,
  engineBytes: engineAsset.bytes.length,
  capsuleBytes: seal.bytes,
  downloadBytes: judgeAsset.bytes.length + capsuleAsset.bytes.length,
  declarations: seal.declarations_verified,
  modules: seal.modules_verified,
  kinds: kindCounts,
};

/* ---------- The module map's data, fetched by the hero figure ---------- */
function data(name: string, rows: unknown) {
  const body = JSON.stringify({ verdicts: mapData.verdicts, rows });
  emit(`/data/${name}.json`, body);
  return `/data/${name}.json?v=${hash(body)}`;
}
const mapFiles = { stdlib: data("stdlib", mapData.stdlib) };

/* ---------- Pages ---------- */
// Each page previews with its own card from `bun run share`; the alt text says what that card shows.
const SHARE = {
  home: `FrankenLean: Lean's landmark proofs verified ${scorecard.speedup.toFixed(1)}× faster. Six formalizations, ${n(scorecard.declarations)} declarations, two independent kernels.`,
  start: "FrankenLean: run it on your own proofs. A terminal shows fln compare-challenge verifying the Generalized Riemann Hypothesis formalization with both kernels.",
  roadmap: `FrankenLean roadmap: ${scorecard.speedup.toFixed(2)}× faster than leanchecker, ${n(stdlib.declarations)} standard-library declarations re-checked, the same answer at ${matrix.widths.join(", ")} threads.`,
};
function share(card: keyof typeof SHARE): Shell["share"] {
  const path = `/media/share/${card}.jpg`;
  return { src: `${path}?v=${hash(readFileSync(join(root, path)))}`, alt: SHARE[card] };
}
const js = `<script>document.documentElement.classList.add("js")</script>`;
const page = (o: Omit<Shell, "version" | "share">, card: keyof typeof SHARE) =>
  emit(`${o.path}index.html`, shell({ ...o, share: share(card), version: asset }));

page({
  path: "/",
  title: `FrankenLean · Lean's landmark proofs, verified ${scorecard.speedup.toFixed(1)}× faster`,
  description: `The Lean 4 toolchain rebuilt in memory-safe Rust. Its two independent kernels re-verified six landmark formalizations, ${n(scorecard.declarations)} declarations, ${scorecard.speedup.toFixed(2)}× faster than Lean's own checker.`,
  body: home(mapFiles, live),
  nav: homeNav,
  head: `${js}<link rel="stylesheet" href="${asset("/home.css")}"><link rel="modulepreload" href="${client}"><script type="module" src="${client}" onerror="document.documentElement.classList.remove('js')"></script>`,
}, "home");
page({
  path: "/start/",
  title: "Get started",
  description: "Build FrankenLean from source, check a theorem with no Lean installed, re-check a compiled library, judge a proof and seal a capsule.",
  body: start(),
  head: `${js}<link rel="stylesheet" href="${asset("/page.css")}">`,
  solid: true,
}, "start");
page({
  path: "/status/",
  title: "Roadmap",
  description: "What FrankenLean has landed, with the evidence file behind each number, and the next milestone for every part of the design plan.",
  body: status(),
  head: `${js}<link rel="stylesheet" href="${asset("/page.css")}">`,
  solid: true,
}, "roadmap");
emit(
  "404.html",
  shell({
    path: "/404/",
    title: "Page not found",
    description: "This page does not exist.",
    body: missing(),
    head: `${js}<link rel="stylesheet" href="${asset("/page.css")}">`,
    solid: true,
    share: share("home"),
    version: asset,
  }),
);

/* ---------- Files ---------- */
cpSync(join(root, "static"), out, { recursive: true });
cpSync(join(root, "media"), join(out, "media"), { recursive: true });
for (const [font, pkg, file] of [
  ["inter-latin", "inter", "inter-latin-opsz-normal"],
  ["mono-latin", "jetbrains-mono", "jetbrains-mono-latin-wght-normal"],
] as const) {
  const dir = join(root, "node_modules/@fontsource-variable", pkg);
  emit(`fonts/${font}.woff2`, readFileSync(join(dir, "files", `${file}.woff2`)));
  if (!existsSync(join(out, `fonts/${pkg}-license.txt`))) emit(`fonts/${pkg}-license.txt`, readFileSync(join(dir, "LICENSE")));
}
emit(
  "sitemap.xml",
  `<?xml version="1.0" encoding="UTF-8"?><urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">${["/", "/start/", "/status/"]
    .map((p) => `<url><loc>${origin}${p}</loc></url>`)
    .join("")}</urlset>`,
);
emit("robots.txt", `User-agent: *\nAllow: /\nSitemap: ${origin}/sitemap.xml\n`);
emit(
  "_headers",
  "/assets/*\n  Cache-Control: public, max-age=31536000, immutable\n/engine/*\n  Cache-Control: public, max-age=31536000, immutable, no-transform\n/data/*\n  Cache-Control: public, max-age=31536000, immutable\n/fonts/*\n  Cache-Control: public, max-age=31536000, immutable\n",
);
console.log(
  `Built 3 pages and a 404 from commit ${history.head}: ${n(stdlib.modules)} mapped modules, client ${client}, engine ${live.engine}.`,
);
console.log(
  kernel.loc !== undefined
    ? `Kernel: ${n(kernel.loc)} of ${n(kernel.budget)} lines, measured by structure-guard at this commit.`
    : `Kernel: no current count (${kernel.unmeasured}); the page shows the status check's dated figure.`,
);
