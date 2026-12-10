// List every declaration in a sealed capsule by running the product's own fln-wasm-judge
// (the same wasm the site ships) with --browse, one page at a time, under node:wasi.
//
//   node index.mjs fln-wasm-judge.wasm capsule.flnpack out.json
//
// Each page re-verifies the whole capsule before it answers, as the Judge always does, so the
// index exists only for a capsule the Judge accepted.
import { closeSync, openSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { WASI } from "node:wasi";

const [wasmPath, capsulePath, outPath] = process.argv.slice(2);
const module = await WebAssembly.compile(readFileSync(wasmPath));
const scratch = join(tmpdir(), `fln-index-${process.pid}.json`);

async function judge(args) {
  const stdin = openSync(capsulePath, "r");
  const stdout = openSync(scratch, "w");
  const wasi = new WASI({ version: "preview1", args: ["fln-wasm-judge", ...args], env: {}, stdin, stdout, stderr: 2, returnOnExit: true });
  const code = wasi.start(await WebAssembly.instantiate(module, wasi.getImportObject()));
  closeSync(stdin);
  closeSync(stdout);
  if (code !== 0) throw new Error(`fln-wasm-judge ${args.join(" ")} exited ${code}`);
  return JSON.parse(readFileSync(scratch, "utf8"));
}

const items = [];
for (let offset = 0; ; ) {
  const page = await judge(["--flnpack", "--browse", "--offset", String(offset), "--page-size", "256"]);
  if (!page.accepted) throw new Error(`the Judge did not accept the capsule: ${JSON.stringify(page)}`);
  items.push(...page.items);
  if (!page.has_more) break;
  // A page that claims more but advances nothing would loop forever.
  if (page.items.length === 0) throw new Error(`the Judge reported more declarations after offset ${offset} but returned none`);
  offset += page.items.length;
}
const modules = [...new Set(items.map((d) => d.module))].sort();
const kinds = [...new Set(items.map((d) => d.kind))].sort();
// Compact rows: [name, module index, kind index, direct dependencies].
const rows = items.map((d) => [d.name, modules.indexOf(d.module), kinds.indexOf(d.kind), d.direct_dependencies]);
writeFileSync(outPath, JSON.stringify({ modules, kinds, rows }));
console.log(`indexed ${rows.length} declarations in ${modules.length} modules`);
