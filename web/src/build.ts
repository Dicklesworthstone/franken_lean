import { cpSync, existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { corpus, history, kernel, mapData, n, stdlib } from "./data";
import { home, homeNav } from "./home";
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

/* ---------- The module map's data, fetched by the hero figure ---------- */
function data(name: string, rows: unknown) {
  const body = JSON.stringify({ verdicts: mapData.verdicts, rows });
  emit(`/data/${name}.json`, body);
  return `/data/${name}.json?v=${hash(body)}`;
}
const mapFiles = { stdlib: data("stdlib", mapData.stdlib), corpus: data("corpus", mapData.corpus) };

/* ---------- Pages ---------- */
function share(): Shell["share"] {
  const path = "/media/share/home.jpg";
  return {
    src: `${path}?v=${hash(readFileSync(join(root, path)))}`,
    alt: `FrankenLean: Lean 4, rebuilt from the kernel up. ${n(stdlib.declarations)} standard-library declarations re-checked by two independent checkers, none failed.`,
  };
}
const js = `<script>document.documentElement.classList.add("js")</script>`;
const page = (o: Omit<Shell, "version" | "share">) => emit(`${o.path}index.html`, shell({ ...o, share: share(), version: asset }));

page({
  path: "/",
  title: "FrankenLean · Lean 4, rebuilt from the kernel up",
  description: `A from-scratch Rust implementation of the Lean 4 toolchain. Today it re-checks compiled Lean libraries with two independent checkers: ${n(stdlib.declarations)} standard-library declarations, none failed.`,
  body: home(mapFiles),
  nav: homeNav,
  head: `${js}<link rel="stylesheet" href="${asset("/home.css")}"><link rel="modulepreload" href="${client}"><link rel="preload" href="${mapFiles.corpus}" as="fetch" crossorigin><script type="module" src="${client}" onerror="document.documentElement.classList.remove('js')"></script>`,
});
page({
  path: "/start/",
  title: "Get started",
  description: "Build FrankenLean from source, check a theorem with no Lean installed, re-check a compiled library, judge a proof and seal a capsule.",
  body: start(),
  head: `${js}<link rel="stylesheet" href="${asset("/page.css")}">`,
  solid: true,
});
page({
  path: "/status/",
  title: "Status",
  description: "What FrankenLean can do today, what it cannot, and the evidence for each, read from the repository at build time.",
  body: status(),
  head: `${js}<link rel="stylesheet" href="${asset("/page.css")}">`,
  solid: true,
});
emit(
  "404.html",
  shell({
    path: "/404/",
    title: "Page not found",
    description: "This page does not exist.",
    body: missing(),
    head: `${js}<link rel="stylesheet" href="${asset("/page.css")}">`,
    solid: true,
    share: share(),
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
  "/assets/*\n  Cache-Control: public, max-age=31536000, immutable\n/data/*\n  Cache-Control: public, max-age=31536000, immutable\n/fonts/*\n  Cache-Control: public, max-age=31536000, immutable\n",
);
console.log(
  `Built 3 pages and a 404 from commit ${history.head}: ${n(stdlib.modules)} + ${n(corpus.modules)} mapped modules, client ${client}.`,
);
console.log(
  kernel.loc !== undefined
    ? `Kernel: ${n(kernel.loc)} of ${n(kernel.budget)} lines, measured by structure-guard at this commit.`
    : `Kernel: no current count (${kernel.unmeasured}); the page shows the status check's dated figure.`,
);
