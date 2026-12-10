import { history, pin, unpublished } from "./data";
import { escape, icon, repoUrl } from "./parts";

export const origin = "https://frankenlean.com";
/** Where this build is served. Link previews are fetched from here; the canonical address is always `origin`. */
export const host = process.env.SITE_ORIGIN?.replace(/\/$/, "") || origin;

/**
 * The mark: Lean's turnstile, ⊢ ("proves"), in a bolted frame with a stitched top.
 * The turnstile bar draws itself in once the page has loaded; without scripts it is whole.
 */
export const mark = `<svg class="mark" viewBox="0 0 40 40" aria-hidden="true"><path class="stitch" d="M13 2.5v5M20 2.5v5M27 2.5v5M10 5h20"/><rect class="frame" x="5" y="5" width="30" height="30" rx="8"/><rect class="bolt" x="1" y="16.5" width="4" height="7" rx="1.5"/><rect class="bolt" x="35" y="16.5" width="4" height="7" rx="1.5"/><path class="stem" d="M15 12.5v15"/><path class="tbar" pathLength="1" d="M15 20h12"/></svg>`;

export interface Shell {
  title: string;
  path: string;
  body: string;
  description: string;
  /** The middle of the header: the chapters of the home page, or the site's pages. */
  nav?: string;
  head?: string;
  solid?: boolean;
  share: { src: string; alt: string };
  version: (file: string) => string;
}

const PAGES: [path: string, label: string][] = [
  ["/", "Overview"],
  ["/start/", "Get started"],
  ["/status/", "Roadmap"],
];
const site = (path: string) =>
  PAGES.map(
    ([to, label]) =>
      `<a href="${to}"${path === to ? ' aria-current="page"' : ""}><span class="joint" aria-hidden="true"></span>${label}</a>`,
  ).join("");

export function shell(o: Shell) {
  const full = o.path === "/" ? o.title : `${o.title} · FrankenLean`;
  const commit = history.published
    ? `<a href="${repoUrl}/commit/${history.head}" rel="noopener"><code>${history.head}</code></a>`
    : `<code>${history.head}</code>`;
  const stamp = `Built from commit ${commit} (${history.headDate}). Every number on this site is read from the repository at build time.${unpublished ? ` ${escape(unpublished)}` : ""}`;
  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover"><meta name="theme-color" content="#06060d"><title>${escape(full)}</title><meta name="description" content="${escape(o.description)}">${o.path === "/404/" ? `<meta name="robots" content="noindex">` : `<link rel="canonical" href="${origin + o.path}">`}<meta property="og:type" content="website"><meta property="og:site_name" content="FrankenLean"><meta property="og:title" content="${escape(full)}"><meta property="og:description" content="${escape(o.description)}">${o.path === "/404/" ? "" : `<meta property="og:url" content="${host + o.path}">`}<meta property="og:image" content="${host + o.share.src}"><meta property="og:image:type" content="image/jpeg"><meta property="og:image:width" content="1200"><meta property="og:image:height" content="630"><meta property="og:image:alt" content="${escape(o.share.alt)}"><meta name="twitter:card" content="summary_large_image"><meta name="twitter:title" content="${escape(full)}"><meta name="twitter:description" content="${escape(o.description)}"><meta name="twitter:image" content="${host + o.share.src}"><meta name="twitter:image:alt" content="${escape(o.share.alt)}"><link rel="icon" href="/icon.svg" type="image/svg+xml"><link rel="preload" href="${o.version("/fonts/inter-latin.woff2")}" as="font" type="font/woff2" crossorigin><link rel="stylesheet" href="${o.version("/site.css")}">${o.head ?? ""}<script type="module" src="${o.version("/site.js")}"></script></head>
<body class="${o.solid ? "solid" : ""}"><a class="skip" href="#main">Skip to content</a><header class="top"><div class="bar"><a href="/" class="brand" aria-label="FrankenLean home">${mark}<span>FrankenLean</span></a><nav class="chapters" aria-label="${o.nav ? "Chapters" : "Site"}">${o.nav ?? site(o.path)}</nav><div class="tools"><a class="btn sm ghost hide-narrow" href="/start/">Get started</a><a class="btn go sm" href="${repoUrl}" rel="noopener">${icon("github")}<span>GitHub</span></a><details class="menu"><summary aria-label="Menu">${icon("menu")}</summary><nav aria-label="Menu">${o.nav ? `<p class="menu-label">On this page</p>${o.nav}<p class="menu-label">Pages</p>` : ""}${site(o.path)}<a class="btn go" href="${repoUrl}" rel="noopener">${icon("github")}GitHub</a></nav></details></div></div><span class="progress" aria-hidden="true"><i></i></span></header>
<main id="main">${o.body}</main>
<footer class="end"><div class="wrap"><div class="end-grid"><div class="end-brand"><a href="/" class="brand">${mark}<span>FrankenLean</span></a><p>The Lean 4 toolchain, rebuilt in memory-safe Rust. Open source, built in the open.</p><p class="end-pins"><span><b>Lean pin</b> ${escape(pin.reference)}</span><span><b>Mathlib pin</b> ${escape(pin.corpus)}</span><span><b>Rust</b> ${escape(pin.rust)}</span></p></div><nav class="end-links" aria-label="Footer"><div><p class="micro">Site</p><a href="/">Overview</a><a href="/start/">Get started</a><a href="/status/">Roadmap</a></div><div><p class="micro">Repository</p><a href="${repoUrl}" rel="noopener">Source</a><a href="${repoUrl}/blob/main/COMPREHENSIVE_PLAN_FOR_THE_DESIGN_OF_FRANKEN_LEAN.md" rel="noopener">The plan</a><a href="${repoUrl}/blob/main/IMPLEMENTATION_STATUS.md" rel="noopener">Implementation status</a><a href="${repoUrl}/blob/main/README.md" rel="noopener">README</a></div></nav></div><p class="end-stamp">${stamp}</p><p class="end-legal">© 2026 Jeffrey Emanuel. MIT license with an OpenAI/Anthropic rider. Lean is a project of the Lean FRO; FrankenLean is independent of it.</p></div></footer></body></html>`;
}
