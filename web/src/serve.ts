/** Serves `dist/` the way Workers Static Assets does: directory indexes, and 404.html for misses. */
import { existsSync, statSync } from "node:fs";
import { join, normalize, resolve } from "node:path";

const out = resolve(import.meta.dir, "..", "dist");
const port = Number(process.env.PORT ?? 9378);

function find(pathname: string) {
  const path = normalize(decodeURIComponent(pathname)).replace(/^(\.\.[/\\])+/, "");
  const file = join(out, path);
  if (!file.startsWith(out)) return;
  if (existsSync(file) && statSync(file).isFile()) return file;
  if (existsSync(join(file, "index.html"))) return join(file, "index.html");
}

// The same cross-origin isolation headers worker.js sends, so the engine runs here as it does live.
const isolation = {
  "cross-origin-opener-policy": "same-origin",
  "cross-origin-embedder-policy": "require-corp",
  "cross-origin-resource-policy": "cross-origin",
};

const server = Bun.serve({
  port,
  hostname: "127.0.0.1",
  fetch(request) {
    const { pathname } = new URL(request.url);
    // A directory without its trailing slash redirects, as the real host does.
    if (!pathname.endsWith("/") && !pathname.includes(".") && existsSync(join(out, pathname, "index.html")))
      return Response.redirect(`${pathname}/`, 307);
    const file = find(pathname);
    if (file) return new Response(Bun.file(file), { headers: { "cache-control": "no-store", ...isolation } });
    return new Response(Bun.file(join(out, "404.html")), { status: 404, headers: { "content-type": "text/html; charset=utf-8", ...isolation } });
  },
});
console.log(`Serving ${out} at http://${server.hostname}:${server.port}/`);
