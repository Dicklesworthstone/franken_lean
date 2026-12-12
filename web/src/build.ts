import { cpSync, existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { dirname, join, resolve } from "node:path";
import { blobsAt, capital, history, kernel, mapData, matrix, n, pin, rev, scorecard, stdlib } from "./data";
import { home, homeNav, type Live } from "./home";
import { origin, shell, type Shell } from "./layout";
import { missing } from "./missing";
import { start } from "./start";
import { CARDS, STAMPS, cardDigest, type Stamp } from "./share";
import { status } from "./status";

const root = resolve(import.meta.dir, "..");
// Every output file keeps a stable name and is overwritten in place, and a rebuild never deletes
// anything. Content hashes travel in ?v= query strings instead. A file an earlier build left in
// dist/ that this one did not produce is listed in dist/.assetsignore, so it is never deployed.
const out = join(root, "dist");
mkdirSync(out, { recursive: true });
const produced = new Set<string>();

function emit(path: string, data: string | Uint8Array) {
  const dest = join(out, path);
  mkdirSync(dirname(dest), { recursive: true });
  writeFileSync(dest, data);
  produced.add(resolve(dest));
}
/** Every file under `dir`, as absolute paths. */
function files(dir: string): string[] {
  return readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? files(join(dir, e.name)) : [join(dir, e.name)]));
}
const hash = (data: string | Uint8Array) => Bun.hash(data).toString(16).padStart(16, "0").slice(0, 10);
/* ---------- Fonts: served immutable, so their addresses carry their content hash too ---------- */
const fonts = (
  [
    ["inter-latin", "inter", "inter-latin-opsz-normal"],
    ["mono-latin", "jetbrains-mono", "jetbrains-mono-latin-wght-normal"],
  ] as const
).map(([font, pkg, file]) => {
  const dir = join(root, "node_modules/@fontsource-variable", pkg);
  const bytes = readFileSync(join(dir, "files", `${file}.woff2`));
  return { path: `/fonts/${font}.woff2`, url: `/fonts/${font}.woff2?v=${hash(bytes)}`, bytes, pkg, license: join(dir, "LICENSE") };
});
/** A static file's text as served: stylesheets name the fonts by their versioned addresses. */
function served(file: string) {
  const text = readFileSync(join(root, "static", file));
  if (!file.endsWith(".css")) return text;
  let css = text.toString("utf8");
  for (const f of fonts) css = css.replaceAll(`url(${f.path})`, `url(${f.url})`);
  return css;
}
const versions = new Map<string, string>();
/** A static file's address, with its content hash, so a deploy never mixes two versions. */
function asset(file: string) {
  if (file.startsWith("/fonts/")) {
    const font = fonts.find((f) => f.path === file);
    if (!font) throw new Error(`No font is served at ${file}.`);
    return font.url;
  }
  if (!versions.has(file)) versions.set(file, `${file}?v=${hash(served(file))}`);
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
// The pre-compressed binaries go under /engine/, which is served no-transform so the bytes the
// page counts are the bytes it inflates. Plain JSON goes under /data/, where the edge compresses it.
function engineFile(name: string, dir = "/engine") {
  const path = join(engineDir, name);
  if (!existsSync(path)) throw new Error(`${path} is missing. Run \`bun run wasm\` (engine/build.sh) first.`);
  const bytes = readFileSync(path);
  emit(`${dir}/${name}`, bytes);
  return { url: `${dir}/${name}?v=${hash(bytes)}`, bytes };
}
// The engine must be built from the engine sources this checkout holds (build.sh records them;
// the repository crates are checked against the commit just below).
{
  const recorded = join(engineDir, "engine.sources.json");
  if (!existsSync(recorded)) throw new Error(`${recorded} is missing. Run \`bun run wasm\` (engine/build.sh) first.`);
  const built = JSON.parse(readFileSync(recorded, "utf8")) as Record<string, string>;
  const engineSrc = join(root, "engine");
  const now: Record<string, string> = {};
  for (const f of ["Cargo.toml", "Cargo.lock", "build.rs", ...files(join(engineSrc, "src")).map((p) => p.slice(engineSrc.length + 1))])
    now[f] = createHash("sha256").update(readFileSync(join(engineSrc, f))).digest("hex");
  const differ = [...new Set([...Object.keys(built), ...Object.keys(now)])].filter((f) => built[f] !== now[f]).sort();
  if (differ.length) throw new Error(`engine/dist was built from other sources than engine/ holds now (${differ.join(", ")}). Run \`bun run wasm\`.`);
}
// And from exactly the repository bytes of the commit the page names: build.sh records every file cargo
// compiled into either binary, from dep-info. Other bytes (an older checkout, or someone's uncommitted edit)
// would make the demo run code the stated commit does not hold.
{
  const recorded = join(engineDir, "engine.compiled.json");
  if (!existsSync(recorded)) throw new Error(`${recorded} is missing. Run \`bun run wasm\` (engine/build.sh) again.`);
  const compiled = JSON.parse(readFileSync(recorded, "utf8")) as Record<string, string>;
  const names = Object.keys(compiled);
  if (names.length === 0) throw new Error(`${recorded} names no file.`);
  const atRev = blobsAt(names);
  const differ = names.filter((f) => createHash("sha256").update(atRev.get(f)!).digest("hex") !== compiled[f]).sort();
  if (differ.length)
    throw new Error(
      `engine/dist was compiled from other bytes than ${rev.slice(0, 9)} holds in ${differ.length} of ${names.length} files (${differ.slice(0, 5).join(", ")}${differ.length > 5 ? ", …" : ""}). Run \`bun run wasm\` at this commit.`,
    );
}
if (!existsSync(join(engineDir, "init-core.seal.json"))) throw new Error(`${engineDir}/init-core.seal.json is missing. Run \`bun run wasm\` (engine/build.sh) first.`);
const seal = JSON.parse(readFileSync(join(engineDir, "init-core.seal.json"), "utf8")) as {
  outcome: string;
  status: string;
  modules_verified: number;
  declarations_verified: number;
  bytes: number;
};
if (seal.outcome !== "complete" || seal.status !== "sealed") throw new Error("The site's capsule was not sealed cleanly.");
// The page names the release the capsule's modules came from. The seal does not record it, so the engine
// build does; a capsule from another release than SUITE.lock's pin would make that name false.
const toolchainRecord = join(engineDir, "init-core.toolchain.json");
if (!existsSync(toolchainRecord)) throw new Error(`${toolchainRecord} is missing. Run \`bun run wasm\` (engine/build.sh) again.`);
const capsuleToolchain = JSON.parse(readFileSync(toolchainRecord, "utf8")) as { pin: string; lib: string };
if (capsuleToolchain.pin !== pin.reference)
  throw new Error(`The site's capsule was sealed from Lean ${capsuleToolchain.pin}, but SUITE.lock pins ${pin.reference}. Run \`bun run wasm\`.`);
const engineAsset = engineFile("fln-engine.wasm.gz");
const judgeAsset = engineFile("fln-wasm-judge.wasm.gz");
const capsuleAsset = engineFile("init-core.flnpack.gz");
const indexAsset = engineFile("init-core.index.json", "/data");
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
  capsuleRelease: capsuleToolchain.pin,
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
  home: `FrankenLean: Lean's landmark proofs verified ${scorecard.speedup.toFixed(1)}× faster. ${capital(scorecard.targetsWord)} formalizations, ${n(scorecard.declarations)} declaration checks, two independent kernels.`,
  start: "FrankenLean: run it on your own proofs. A terminal shows fln compare-challenge verifying the Generalized Riemann Hypothesis formalization with both kernels.",
  roadmap: `FrankenLean roadmap: ${scorecard.speedup.toFixed(2)}× faster than leanchecker, ${n(stdlib.declarations)} standard-library declarations re-checked, the same answer at ${matrix.widths.join(", ")} threads.`,
};
// A card rendered from other numbers than this build's would preview one figure under alt text naming another.
// The stamp binds both ends: the card's HTML as this build would render it, and the JPEG on disk.
if (!existsSync(STAMPS)) throw new Error("media/share.stamps.json is missing; run `bun run share`.");
const stamps = JSON.parse(readFileSync(STAMPS, "utf8")) as Record<string, Stamp>;
for (const [card, html] of Object.entries(CARDS)) {
  const stamp = stamps[card];
  if (stamp?.html !== cardDigest(html)) throw new Error(`media/share/${card}.jpg was rendered from other numbers than this build's; run \`bun run share\`.`);
  if (stamp.jpeg !== cardDigest(readFileSync(join(root, `media/share/${card}.jpg`))))
    throw new Error(`media/share/${card}.jpg is not the image its stamp records; run \`bun run share\`.`);
}
function share(card: keyof typeof SHARE): Shell["share"] {
  const path = `/media/share/${card}.jpg`;
  return { src: `${path}?v=${hash(readFileSync(join(root, path)))}`, alt: SHARE[card] };
}
// Content waits for its entrance only in browsers that can run the bundle (Object.hasOwn marks the
// ES2022 runtimes; the bundle is not down-levelled), and only while the bundle actually starts: the
// home page drops the wait after 5 s if its script never announced itself.
const js = `<script>if(Object.hasOwn)document.documentElement.classList.add("js")</script>`;
const watchdog = `<script>setTimeout(function(){var d=document.documentElement;if(!d.classList.contains("live"))d.classList.remove("js")},5000)</script>`;
const page = (o: Omit<Shell, "version" | "share">, card: keyof typeof SHARE) =>
  emit(`${o.path}index.html`, shell({ ...o, share: share(card), version: asset }));

page({
  path: "/",
  title: `FrankenLean · Lean's landmark proofs, verified ${scorecard.speedup.toFixed(1)}× faster`,
  description: `The Lean 4 toolchain rebuilt in memory-safe Rust. Its two independent kernels re-verified ${scorecard.targetsWord} landmark formalizations (${n(scorecard.declarations)} declaration checks) ${scorecard.speedup.toFixed(2)}× faster than Lean's own checker.`,
  body: home(mapFiles, live),
  nav: homeNav,
  head: `${js}<link rel="stylesheet" href="${asset("/home.css")}"><link rel="modulepreload" href="${client}"><script type="module" src="${client}" onerror="document.documentElement.classList.remove('js')"></script>${watchdog}`,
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
for (const f of files(join(root, "static"))) produced.add(resolve(out, f.slice(join(root, "static").length + 1)));
// Stylesheets are re-emitted as served, with versioned font addresses.
for (const file of readdirSync(join(root, "static")).filter((f) => f.endsWith(".css"))) emit(file, served(`/${file}`));
cpSync(join(root, "media"), join(out, "media"), { recursive: true, filter: (from) => resolve(from) !== STAMPS });
for (const f of files(join(root, "media"))) if (resolve(f) !== STAMPS) produced.add(resolve(out, "media", f.slice(join(root, "media").length + 1)));
for (const f of fonts) {
  emit(f.path, f.bytes);
  emit(`fonts/${f.pkg}-license.txt`, readFileSync(f.license));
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
// Leftovers from earlier builds stay on disk (nothing here deletes) but are kept out of deploys.
const leftovers = files(out)
  .filter((f) => !produced.has(resolve(f)) && !f.endsWith("/.assetsignore"))
  .map((f) => `/${f.slice(out.length + 1)}`)
  .sort();
writeFileSync(join(out, ".assetsignore"), `# Written by src/build.ts: files in dist/ this build did not produce.\n${leftovers.join("\n")}${leftovers.length ? "\n" : ""}`);
console.log(
  `Built 3 pages and a 404 from commit ${history.head}: ${n(stdlib.modules)} mapped modules, client ${client}, engine ${live.engine}.${
    leftovers.length ? ` Kept out of deploys (left by earlier builds): ${leftovers.join(", ")}.` : ""
  }`,
);
console.log(
  kernel.loc !== undefined
    ? `Kernel: ${n(kernel.loc)} of ${n(kernel.budget)} lines, measured by structure-guard at this commit.`
    : `Kernel: no current count (${kernel.unmeasured}); the page shows the status check's dated figure.`,
);
