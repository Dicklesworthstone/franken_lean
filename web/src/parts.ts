import { onGitHub } from "./data";
export const escape = (s: string) =>
  s.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;").replaceAll('"', "&quot;");

export const icon = (name: keyof typeof ICONS, cls = "") =>
  `<svg class="ic${cls ? ` ${cls}` : ""}" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">${ICONS[name]}</svg>`;
const ICONS = {
  search: '<circle cx="11" cy="11" r="7"/><path d="m20 20-3.6-3.6"/>',
  down: '<path d="M12 5v14M6 13l6 6 6-6"/>',
  right: '<path d="M5 12h14M13 6l6 6-6 6"/>',
  out: '<path d="M8 6h10v10M18 6 6 18"/>',
  check: '<path d="m5 12.5 4.5 4.5L19 7.5"/>',
  cross: '<path d="M6 6l12 12M18 6 6 18"/>',
  pause: '<path d="M9 5v14M15 5v14"/>',
  play: '<path d="M8 5.5v13l10.5-6.5z"/>',
  redo: '<path d="M4 12a8 8 0 1 0 2.6-5.9M4 4v5h5"/>',
  star: '<path d="m12 3.6 2.6 5.3 5.8.8-4.2 4.1 1 5.8-5.2-2.7-5.2 2.7 1-5.8-4.2-4.1 5.8-.8z"/>',
  github:
    '<path d="M9 19c-4.3 1.4-4.3-2.5-6-3m12 5v-3.5c0-1 .1-1.4-.5-2 2.8-.3 5.5-1.4 5.5-6a4.6 4.6 0 0 0-1.3-3.2 4.2 4.2 0 0 0-.1-3.2s-1.1-.3-3.5 1.3a12.3 12.3 0 0 0-6.2 0C6.5 2.8 5.4 3.1 5.4 3.1a4.2 4.2 0 0 0-.1 3.2A4.6 4.6 0 0 0 4 9.5c0 4.6 2.7 5.7 5.5 6-.6.6-.6 1.2-.5 2V21"/>',
  book: '<path d="M4 5a2 2 0 0 1 2-2h13v15H6a2 2 0 0 0-2 2zM4 19a2 2 0 0 0 2 2h13v-3"/>',
  terminal: '<path d="M4 5h16v14H4zM7 9l3 3-3 3M12 15h5"/>',
  shield: '<path d="M12 3 5 6v5c0 4.4 3 8.4 7 10 4-1.6 7-5.6 7-10V6z"/><path d="m9 12 2 2 4-4"/>',
  layers: '<path d="m12 3 9 5-9 5-9-5z"/><path d="m3 13 9 5 9-5"/>',
  clock: '<circle cx="12" cy="12" r="8"/><path d="M12 8v4l3 2"/>',
  bot: '<rect x="5" y="8" width="14" height="11" rx="3"/><path d="M12 4v4M9 13h.01M15 13h.01M9 16.5h6"/>',
  scale: '<path d="M12 4v16M6 20h12M5 8h14M5 8l-2.5 6a3 3 0 0 0 5 0zM19 8l-2.5 6a3 3 0 0 0 5 0z"/>',
  file: '<path d="M6 3h9l4 4v14H6zM15 3v4h4M9 12h7M9 16h7"/>',
  menu: '<path d="M4 8h16M4 16h16"/>',
  alert: '<path d="M12 4 2.5 20h19z"/><path d="M12 10v4M12 17h.01"/>',
  cone: '<circle cx="12" cy="5" r="2"/><circle cx="6" cy="12" r="2"/><circle cx="18" cy="12" r="2"/><circle cx="12" cy="19" r="2"/><path d="m10.6 6.4-3.2 4.2M13.4 6.4l3.2 4.2M7.4 13.4l3.2 4.2M16.6 13.4l-3.2 4.2"/>',
  turnstile: '<path d="M6 4v16M6 12h12"/>',
  engine: '<circle cx="12" cy="12" r="3.2"/><path d="M12 3v3M12 18v3M3 12h3M18 12h3M5.6 5.6l2.1 2.1M16.3 16.3l2.1 2.1M18.4 5.6l-2.1 2.1M7.7 16.3l-2.1 2.1"/>',
  plug: '<path d="M9 3v5M15 3v5M6 8h12v3a6 6 0 0 1-12 0zM12 17v4"/>',
  copy: '<rect x="8" y="8" width="12" height="12" rx="2"/><path d="M16 8V6a2 2 0 0 0-2-2H6a2 2 0 0 0-2 2v8a2 2 0 0 0 2 2h2"/>',
} as const;
export type IconName = keyof typeof ICONS;

/** A heading with one phrase picked out: `Lean 4, rebuilt from *the kernel up*.` */
export const title = (s: string) => escape(s).replace(/\*(.+?)\*/g, '<em class="g">$1</em>');

/** Inline copy: `code`, **bold** and [links](url). The text is ours, and is escaped all the same. */
export const copy = (s: string) => {
  // Code spans are set aside first, so bold, link and date rewriting never reach inside them.
  const spans: string[] = [];
  const marked = escape(s)
    // A short code span such as `--permitted-axiom NAME` stays on one line instead of breaking at its hyphens.
    .replace(/`(.+?)`/g, (_, c: string) => `\u0000${spans.push(`<code${c.length <= 28 ? ' class="nw"' : ""}>${c}</code>`) - 1}\u0000`)
    .replace(/\*\*(.+?)\*\*/g, "<strong>$1</strong>")
    .replace(/\[(.+?)\]\((.+?)\)/g, (_, text: string, to: string) => {
      const external = /^https?:/.test(to);
      return `<a class="txt" href="${to}"${external ? ' rel="noopener"' : ""}>${text}</a>`;
    })
    // Dates in running text never break at a hyphen. Tags are left exactly as written.
    .replace(/<[^>]+>|\b(\d{4})-(\d{2})-(\d{2})\b/g, (m, y?: string, mo?: string, d?: string) => (y ? `${y}‑${mo}‑${d}` : m));
  return marked.replace(/\u0000(\d+)\u0000/g, (_, i: string) => spans[Number(i)]!);
};

/** "a", "a and b", "a, b and c". */
export const and = (xs: string[]) => (xs.length < 2 ? xs.join("") : `${xs.slice(0, -1).join(", ")} and ${xs.at(-1)}`);

/** Paragraphs from a list of strings. */
export const paras = (...ps: string[]) => ps.map((p) => `<p>${copy(p)}</p>`).join("");

/**
 * Where a capability stands. Every claim on the site carries one of these, so a reader can tell
 * what runs today from what the plan describes.
 */
export type State = "live" | "partial" | "designed" | "measured" | "illustration" | "provisional";
const STATE: Record<State, string> = {
  live: "Runs today",
  partial: "Partly built",
  designed: "Designed, not built",
  measured: "Measured",
  illustration: "Illustration",
  provisional: "Provisional run",
};
export const chip = (s: State, text = STATE[s]) => `<span class="chip ${s}"><i aria-hidden="true"></i>${escape(text)}</span>`;

export interface Chapter {
  id: string;
  number: string;
  label: string;
  short: string;
  colour: string;
  title: string;
  thesis: string;
  sections: [id: string, label: string][];
}

export const chapterOpen = (c: Chapter) => `
<div class="chapter" data-chapter="${c.id}" style="--chapter:${c.colour}">
<section class="opener" aria-labelledby="${c.id}-title"><div class="wrap" id="${c.id}"><div class="reveal">
<p class="kick"><span class="num">${c.number}</span>${escape(c.label)}</p>
<h2 class="d2" id="${c.id}-title">${title(c.title)}</h2><p class="lede">${copy(c.thesis)}</p>
<ul class="opener-index">${c.sections.map(([id, label]) => `<li><a href="#${id}">${escape(label)}</a></li>`).join("")}</ul></div></div></section>`;
export const chapterClose = "</div>";

export function section(o: {
  id: string;
  eyebrow: string;
  title: string;
  kicker?: string;
  state?: State;
  body: string;
  layout?: "wide" | "split";
}) {
  const head = `<p class="kick small">${escape(o.eyebrow)}${o.state ? chip(o.state) : ""}</p><h3 class="d3" id="${o.id}-title">${title(o.title)}</h3>`;
  const kicker = o.kicker ? `<p class="kicker">${copy(o.kicker)}</p>` : "";
  return o.layout === "split"
    ? `<section class="sec split" id="${o.id}" aria-labelledby="${o.id}-title"><div class="wrap split-grid"><div class="sec-head reveal">${head}${kicker}</div><div class="sec-body">${o.body}</div></div></section>`
    : `<section class="sec" id="${o.id}" aria-labelledby="${o.id}-title"><div class="wrap"><div class="sec-head reveal">${head}${kicker}</div><div class="sec-body">${o.body}</div></div></section>`;
}

/**
 * A figure's corner brackets, its first and last child. They are elements rather than ::before and
 * ::after because the figure's entrance animates the figure itself, and Chromium resolves a pseudo-element's
 * style again on every frame its originating element animates, while child elements are left alone.
 */
export const cornerFirst = `<span class="fig-tl" aria-hidden="true"></span>`;
export const cornerLast = `<span class="fig-br" aria-hidden="true"></span>`;

/** A figure: what to do with it, whether it is real or an illustration, the thing itself, and a footnote. */
export function figure(o: { name: string; todo: string; state: State; note?: string; body: string; className?: string }) {
  return `<figure class="fig reveal ${o.className ?? ""}" id="fig-${o.name}" data-fig="${o.name}">${cornerFirst}
<header class="fig-head"><p class="todo">${copy(o.todo)}</p>${chip(o.state)}</header>
<div class="fig-body">${o.body}</div>${o.note ? `<figcaption class="fig-foot">${copy(o.note)}</figcaption>` : ""}${cornerLast}</figure>`;
}

export const seg = (name: string, label: string, options: [value: string, text: string][], on: string) =>
  `<div class="seg" role="group" aria-label="${escape(label)}" data-seg="${name}">${options
    .map(([v, text]) => `<button type="button" data-v="${v}" aria-pressed="${v === on}">${escape(text)}</button>`)
    .join("")}</div>`;

/** A shell transcript or code sample. Lines starting with `$ ` are commands; `#` lines are comments. */
export function terminal(label: string, lines: string[], className = "") {
  // A command ending in a backslash continues on the next line: those lines belong to the
  // command, both in how they look and in what the Copy button copies.
  const kinds: ("cmd" | "more" | "cmt" | "out")[] = [];
  lines.forEach((l, i) => {
    const continued = i > 0 && (kinds[i - 1] === "cmd" || kinds[i - 1] === "more") && lines[i - 1]!.endsWith("\\");
    kinds.push(continued ? "more" : l.startsWith("$ ") ? "cmd" : l.startsWith("#") ? "cmt" : "out");
  });
  const body = lines
    .map((l, i) => {
      if (kinds[i] === "cmd") return `<span class="cmd"><span class="ps" aria-hidden="true">$ </span>${escape(l.slice(2))}</span>`;
      if (kinds[i] === "more") return `<span class="cmd">${escape(l)}</span>`;
      if (kinds[i] === "cmt") return `<span class="cmt">${escape(l)}</span>`;
      return `<span class="outl">${escape(l)}</span>`;
    })
    .join("\n");
  const commands = lines
    .flatMap((l, i) => (kinds[i] === "cmd" ? [l.slice(2)] : kinds[i] === "more" ? [l] : []))
    .join("\n");
  return `<div class="term ${className}"><div class="term-bar"><span class="dots" aria-hidden="true"><i></i><i></i><i></i></span><span class="term-label">${escape(label)}</span>${
    commands ? `<button type="button" class="copy" data-copy="${escape(commands)}" aria-label="Copy the commands">${icon("copy")}<span>Copy</span></button>` : ""
  }</div><pre tabindex="0"><code>${body}</code></pre></div>`;
}

/** A link to a file or directory in the repository on GitHub, or just its name while GitHub's main lacks it. */
export const source = (path: string, text = path) => {
  const there = onGitHub(path);
  if (there) return `<a class="src" href="${repoUrl}/blob/main/${path}" rel="noopener">${icon("file")}<span>${escape(text)}</span></a>`;
  const why = there === false ? "Not on GitHub's main yet" : "Whether GitHub's main has this file is unknown here";
  return `<span class="src plain" title="${why}">${icon("file")}<span>${escape(text)}</span></span>`;
};
export const repoUrl = "https://github.com/Dicklesworthstone/franken_lean";
