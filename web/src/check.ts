/**
 * Checks the built site before it can be deployed: one h1 per page, unique ids, every internal
 * link and anchor resolves, link previews point at a real image, and no template leaked.
 * Lists every problem on every page, and exits non-zero if there is any.
 */
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import { join, relative, resolve } from "node:path";

const out = resolve(process.env.OUT ?? resolve(import.meta.dir, "..", "dist"));
const pages = new Map<string, string>();
const walk = (dir: string) => {
  for (const name of readdirSync(dir)) {
    const path = join(dir, name);
    if (statSync(path).isDirectory()) walk(path);
    else if (name.endsWith(".html")) pages.set(`/${relative(out, path)}`, readFileSync(path, "utf8"));
  }
};
walk(out);
if (pages.size < 4) throw new Error(`Expected at least 4 pages in ${out}, found ${pages.size}: the build is incomplete`);

const idsOf = (html: string) => [...html.matchAll(/\sid="([^"]+)"/g)].map((m) => m[1]!);
/** The page a site path serves, mirroring the host's directory-index rule. */
const pageFor = (path: string) => (path.endsWith("/") ? `${path}index.html` : path);

let failed = 0;
for (const [page, html] of pages) {
  const problems: string[] = [];
  const h1 = (html.match(/<h1[\s>]/g) ?? []).length;
  if (h1 !== 1) problems.push(`${h1} h1 elements; a page needs exactly one`);

  const ids = idsOf(html);
  const seen = new Set<string>();
  for (const id of ids) {
    if (seen.has(id)) problems.push(`duplicate id "${id}"`);
    seen.add(id);
  }

  for (const [, href] of html.matchAll(/\shref="([^"]+)"/g)) {
    if (/^(https?:|mailto:)/.test(href!)) continue;
    const [pathPart, hash] = href!.split("#") as [string, string | undefined];
    const path = pathPart.split("?")[0]!;
    if (!path) {
      if (hash && !seen.has(hash)) problems.push(`anchor #${hash} has no target on this page`);
      continue;
    }
    if (!path.startsWith("/")) {
      problems.push(`relative link ${href}; use a site path`);
      continue;
    }
    const target = pageFor(path);
    if (!existsSync(join(out, target))) {
      problems.push(`link ${href} points at nothing`);
      continue;
    }
    if (hash) {
      const other = pages.get(target);
      if (!other || !idsOf(other).includes(hash)) problems.push(`link ${href}: no #${hash} on ${target}`);
    }
  }

  // Assets named by src, meta content, or a data-* attribute the client scripts fetch (engines, capsule, maps).
  for (const [, src] of html.matchAll(/\s(?:src|content|data-[a-z-]+)="(?:https?:\/\/[^/"]+)?(\/[^"]+\.(?:js|css|svg|jpg|png|woff2|json|gz|wasm))(?:\?[^"]*)?"/g))
    if (!existsSync(join(out, src!))) problems.push(`asset ${src} is missing`);

  const image = html.match(/property="og:image" content="([^"]+)"/)?.[1];
  if (!image || !/\.jpg\?v=/.test(image)) problems.push(`og:image is missing or not a versioned JPEG (${image})`);
  if (!html.includes('name="twitter:card" content="summary_large_image"')) problems.push("twitter:card is missing");

  // Text that only appears when a template or a number went wrong.
  const text = html.replace(/<script[\s\S]*?<\/script>/g, "").replace(/<[^>]+>/g, " ");
  // The same leaks inside attribute values: inline styles, data-* payloads, meta content.
  for (const [, value] of html.replace(/<script[\s\S]*?<\/script>/g, "").matchAll(/\s[a-z-]+="([^"]*)"/g))
    if (/\b(?:undefined|NaN)\b|\[object Object\]/.test(value!)) problems.push(`an attribute holds a broken value: "${value!.slice(0, 80)}"`);
  for (const leak of ["undefined", "NaN", "[object Object]", "null "])
    if (text.includes(leak)) problems.push(`the page text contains "${leak.trim()}"`);
  if (/\*[^*\s][^*]*\*/.test(text.replace(/\$ [^\n]*/g, ""))) problems.push("unrendered *emphasis* markers in the text");
  if (/\bQuill\b/.test(text)) problems.push(`"Quill" is reserved for Frankensearch; the parser is Vellum`);

  for (const [, tag] of html.matchAll(/(<a\s[^>]*href="https?:[^"]*"[^>]*>)/g))
    if (!/rel="[^"]*noopener/.test(tag!)) problems.push(`external link without rel="noopener": ${tag}`);
  for (const [, tag] of html.matchAll(/(<img\s[^>]*>)/g)) if (!/\salt="/.test(tag!)) problems.push(`image without alt: ${tag}`);

  if (problems.length) {
    failed++;
    console.error(`${page}\n  ${problems.join("\n  ")}`);
  }
}
if (failed) {
  console.error(`${failed} of ${pages.size} pages failed the check.`);
  process.exit(1);
}
console.log(`Checked ${pages.size} pages: headings, ids, links, anchors, assets and previews all resolve.`);
