/**
 * The module field: every module of a real run as one square, grouped by top-level namespace,
 * coloured by its verdict. The replay lights them in the order the run recorded them, and the
 * counts below the field climb with it to the receipt's totals.
 */
import { calm, wireSeg } from "./seg";

type Packed = [shared: number, suffix: string, decls: number, verdict: number, recorded: number];
interface Module {
  name: string;
  decls: number;
  verdict: number;
  recorded: number;
  x: number;
  y: number;
}
/** One namespace: a band of full rows, its name in the label column to the left. */
interface Group {
  name: string;
  modules: Module[];
  y: number;
  h: number;
}
interface Dataset {
  verdicts: string[];
  groups: Group[];
  byRecord: Module[];
  /** Where the squares start, and how many fit in a row; set by layout(). */
  x0: number;
  cols: number;
}

const COLOURS: Record<string, string> = {
  accepted: "#4ade80",
  "accepted-under-assumptions": "#5eead4",
  inconclusive: "#fbbf24",
  blocked: "#7b86a3",
  failed: "#fb7185",
};
const LABELS: Record<string, string> = {
  accepted: "Accepted",
  "accepted-under-assumptions": "Accepted under assumptions",
  inconclusive: "Inconclusive",
  blocked: "Blocked",
  failed: "Failed",
};
const PENDING = "rgba(200,190,255,0.09)";
const TALLY_CLASS: Record<string, string> = {
  accepted: "v-accepted",
  "accepted-under-assumptions": "v-assumed",
  inconclusive: "v-inconclusive",
  blocked: "v-blocked",
  failed: "v-failed",
};

/**
 * `n.toLocaleString("en-US")` for the whole numbers this figure shows. The page's first Intl call
 * starts the browser's locale data, 12 ms on desktop and 50 ms on a throttled phone, and without this
 * it landed inside the map's first draw. A non-negative safe integer is grouped in threes by hand,
 * exactly as en-US groups it; anything else still goes to Intl.
 */
const THOUSANDS = /\B(?=(\d{3})+(?!\d))/g;
const grouped = (n: number) =>
  Number.isSafeInteger(n) && (n > 0 || Object.is(n, 0)) ? String(n).replace(THOUSANDS, ",") : n.toLocaleString("en-US");

async function load(url: string): Promise<Dataset> {
  const response = await fetch(url);
  if (!response.ok) throw new Error(`${url}: ${response.status}`);
  const raw = (await response.json()) as { verdicts: string[]; rows: Packed[] };
  let previous = "";
  const modules: Module[] = raw.rows.map(([shared, suffix, decls, verdict, recorded]) => {
    previous = previous.slice(0, shared) + suffix;
    return { name: previous, decls, verdict, recorded, x: 0, y: 0 };
  });
  // Namespaces under 1% of the run share one group, so every group is big enough to read.
  const counts = new Map<string, number>();
  for (const m of modules) {
    const top = m.name.split(".")[0]!;
    counts.set(top, (counts.get(top) ?? 0) + 1);
  }
  const small = (top: string) => counts.get(top)! < modules.length * 0.01;
  const map = new Map<string, Module[]>();
  for (const m of modules) {
    const top = m.name.split(".")[0]!;
    const key = small(top) ? "Other" : top;
    if (!map.has(key)) map.set(key, []);
    map.get(key)!.push(m);
  }
  const groups = [...map]
    .map(([name, list]) => ({ name, modules: list, y: 0, h: 0 }))
    .sort((a, b) => (a.name === "Other" ? 1 : b.name === "Other" ? -1 : b.modules.length - a.modules.length));
  return { verdicts: raw.verdicts, groups, byRecord: [...modules].sort((a, b) => a.recorded - b.recorded), x0: 0, cols: 1 };
}

const PAD = 8;
const GAP = 5;
/** A band is at least one label line tall, however few modules it holds. */
const LINE = 14;
const labelWidth = (w: number) => (w < 420 ? 66 : 96);

/** The largest square cell with which every band fits the stage, each band starting on a new row. */
function layout(data: Dataset, w: number, h: number) {
  data.x0 = PAD + labelWidth(w);
  const room = w - data.x0 - PAD;
  const height = (s: number) => {
    const cols = Math.max(1, Math.floor(room / s));
    return data.groups.reduce((sum, g) => sum + Math.max(LINE, Math.ceil(g.modules.length / cols) * s), 0) + GAP * (data.groups.length - 1);
  };
  let lo = 0.5;
  let hi = 48;
  for (let i = 0; i < 30; i++) {
    const mid = (lo + hi) / 2;
    if (height(mid) <= h - 2 * PAD) lo = mid;
    else hi = mid;
  }
  const s = lo;
  data.cols = Math.max(1, Math.floor(room / s));
  let y = PAD + Math.max(0, (h - 2 * PAD - height(s)) / 2);
  for (const g of data.groups) {
    g.y = y;
    g.h = Math.max(LINE, Math.ceil(g.modules.length / data.cols) * s);
    g.modules.forEach((m, i) => {
      m.x = data.x0 + (i % data.cols) * s;
      m.y = y + Math.floor(i / data.cols) * s;
    });
    y += g.h + GAP;
  }
  return s;
}

export default function field(root: HTMLElement) {
  const canvas = root.querySelector("canvas")!;
  const stage = root.querySelector<HTMLElement>(".field-stage")!;
  const tip = root.querySelector<HTMLElement>(".field-tip")!;
  // The tooltip follows the pointer, so it is not announced; failures are, on this line.
  const status = root.querySelector<HTMLElement>("[data-field-status]");
  const ctx = canvas.getContext("2d")!;
  const cache = new Map<string, Promise<Dataset>>();
  let data: Dataset | undefined;
  let which = "";
  let drawn = ""; // the run whose data `data` holds
  let cell = 4;
  let shown = 0; // how many modules, in recorded order, have their verdict drawn
  let frame = 0;
  let width = 0;
  let height = 0;
  let pinned: Module | undefined;

  const get = (name: string) => {
    if (!cache.has(name)) cache.set(name, load(root.dataset[name]!));
    return cache.get(name)!;
  };

  function size() {
    const box = stage.getBoundingClientRect();
    width = box.width;
    height = box.height;
    const dpr = Math.min(2, devicePixelRatio || 1);
    canvas.width = Math.round(width * dpr);
    canvas.height = Math.round(height * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    if (data) cell = layout(data, width, height);
  }

  function colour(m: Module) {
    return COLOURS[data!.verdicts[m.verdict]!] ?? "#fff";
  }
  function dot(m: Module, done: boolean) {
    const gap = cell > 5 ? 1.2 : cell > 3 ? 0.8 : 0.4;
    ctx.globalAlpha = done ? 0.42 + 0.58 * Math.min(1, Math.log10(m.decls + 1) / 2.6) : 1;
    ctx.fillStyle = done ? colour(m) : PENDING;
    ctx.fillRect(m.x, m.y, cell - gap, cell - gap);
  }
  function drawAll() {
    if (!data) return;
    ctx.globalAlpha = 1;
    ctx.clearRect(0, 0, width, height);
    const small = width < 420;
    const room = labelWidth(width) - 10;
    data.groups.forEach((g, i) => {
      if (i) {
        ctx.fillStyle = "rgba(200,190,255,0.09)";
        ctx.fillRect(PAD, g.y - GAP / 2 - 0.5, width - 2 * PAD, 1);
      }
      ctx.font = `600 ${small ? 9.5 : 10.5}px 'JetBrains Mono', ui-monospace, monospace`;
      ctx.fillStyle = "rgba(236,235,246,0.92)";
      ctx.fillText(g.name, PAD, g.y + 10, room);
      if (g.h >= 26) {
        ctx.font = `500 ${small ? 9 : 10}px 'JetBrains Mono', ui-monospace, monospace`;
        ctx.fillStyle = "rgba(160,158,186,0.9)";
        ctx.fillText(grouped(g.modules.length), PAD, g.y + 23, room);
      }
    });
    const done = new Set(data.byRecord.slice(0, shown));
    for (const g of data.groups) for (const m of g.modules) dot(m, done.has(m));
    ctx.globalAlpha = 1;
    if (pinned) outline(pinned);
  }
  function outline(m: Module) {
    ctx.globalAlpha = 1;
    ctx.strokeStyle = "#fff";
    ctx.lineWidth = 1.5;
    ctx.strokeRect(m.x - 1.5, m.y - 1.5, cell + 2, cell + 2);
  }

  // The counts climb with the replay and finish at the receipt's own numbers.
  // No run is chosen until the figure first scrolls into view, so there may be no box yet.
  const tallies = () => {
    const box = which ? root.querySelector<HTMLElement>(`[data-tally="${which}"]`) : null;
    const dd = box ? [...box.querySelectorAll<HTMLElement>("dd")] : [];
    return { box, dd, finals: dd.map((d) => d.textContent ?? "") };
  };
  let tallyState = tallies();
  function counts(k: number) {
    if (!data || !tallyState.box) return;
    const by = new Map<string, number>();
    let decls = 0;
    for (const m of data.byRecord.slice(0, k)) {
      const v = data.verdicts[m.verdict]!;
      by.set(v, (by.get(v) ?? 0) + 1);
      if (v === "accepted" || v === "accepted-under-assumptions") decls += m.decls;
    }
    const [mods, dec, ...rest] = tallyState.dd;
    mods!.textContent = grouped(k);
    dec!.textContent = grouped(decls);
    const rows = [...tallyState.box.querySelectorAll<HTMLElement>(":scope > div")].slice(2);
    rows.forEach((row, i) => {
      const v = Object.keys(TALLY_CLASS).find((key) => row.classList.contains(TALLY_CLASS[key]!));
      rest[i]!.textContent = grouped(v ? (by.get(v) ?? 0) : 0);
    });
  }
  function finish() {
    tallyState.dd.forEach((d, i) => (d.textContent = tallyState.finals[i]!));
  }

  function play() {
    cancelAnimationFrame(frame);
    if (!data) return;
    const total = data.byRecord.length;
    if (calm()) {
      shown = total;
      drawAll();
      finish();
      return;
    }
    shown = 0;
    drawAll();
    const duration = 2600 + Math.min(2400, total * 0.25);
    const t0 = performance.now();
    const step = (now: number) => {
      // A frame time can precede t0, so progress is clamped below as well as above.
      const p = Math.min(1, Math.max(0, (now - t0) / duration));
      const eased = 1 - Math.pow(1 - p, 2.2);
      const next = Math.round(eased * total);
      for (let i = shown; i < next; i++) dot(data!.byRecord[i]!, true);
      ctx.globalAlpha = 1;
      shown = next;
      counts(shown);
      if (p < 1) frame = requestAnimationFrame(step);
      else {
        finish();
        // A square pinned while the replay ran gets its outline now, over the finished map.
        if (pinned) drawAll();
      }
    };
    frame = requestAnimationFrame(step);
  }

  async function show(name: string, replay = true) {
    which = name;
    for (const el of root.querySelectorAll<HTMLElement>("[data-chip],[data-tally],[data-foot]")) {
      const key = el.dataset.chip ?? el.dataset.tally ?? el.dataset.foot;
      el.hidden = key !== name;
    }
    finish();
    tallyState = tallies();
    pinned = undefined;
    hide();
    stage.setAttribute("aria-busy", "true");
    let loaded: Dataset;
    try {
      loaded = await get(name);
    } catch {
      // Forget the failed load so Replay can try again, and say so where the map would be.
      cache.delete(name);
      stage.removeAttribute("aria-busy");
      if (which === name) {
        tip.textContent = "The module map did not load. Press Replay to try again.";
        tip.classList.add("on");
        if (status) status.textContent = tip.textContent;
      }
      return;
    }
    if (which !== name) return;
    data = loaded;
    drawn = name;
    if (status) status.textContent = "";
    stage.removeAttribute("aria-busy");
    size();
    if (replay) play();
    else {
      shown = data.byRecord.length;
      drawAll();
    }
  }

  function hit(clientX: number, clientY: number) {
    if (!data) return;
    const box = canvas.getBoundingClientRect();
    const x = clientX - box.left;
    const y = clientY - box.top;
    if (x < data.x0) return;
    const g = data.groups.find((g) => y >= g.y && y < g.y + g.h);
    if (!g) return;
    const col = Math.floor((x - data.x0) / cell);
    const row = Math.floor((y - g.y) / cell);
    if (col >= data.cols) return;
    return g.modules[row * data.cols + col];
  }
  function tell(m: Module) {
    const v = data!.verdicts[m.verdict]!;
    tip.replaceChildren();
    const code = document.createElement("code");
    code.textContent = m.name;
    const verdict = document.createElement("span");
    verdict.className = "v";
    verdict.style.color = COLOURS[v] ?? "#fff";
    verdict.textContent = LABELS[v] ?? v;
    const decls = document.createElement("span");
    decls.className = "d";
    decls.textContent = `${grouped(m.decls)} declaration${m.decls === 1 ? "" : "s"}`;
    tip.append(code, verdict, decls);
    tip.classList.add("on");
  }
  function hide() {
    tip.classList.remove("on");
  }

  canvas.addEventListener("pointermove", (e) => {
    if (e.pointerType === "touch") return;
    const m = hit(e.clientX, e.clientY);
    if (m) tell(m);
    else if (!pinned) hide();
  });
  canvas.addEventListener("pointerleave", () => {
    if (pinned) tell(pinned);
    else hide();
  });
  canvas.addEventListener("click", (e) => {
    const m = hit(e.clientX, e.clientY);
    pinned = m && m !== pinned ? m : undefined;
    if (pinned) tell(pinned);
    else hide();
    if (shown === data?.byRecord.length) drawAll();
    else if (pinned) outline(pinned);
  });

  let resizeTimer = 0;
  // An observer reports once as soon as it starts watching; only a real change of size redraws,
  // so that first report cannot cut a replay short.
  let seenBox = "";
  new ResizeObserver(([entry]) => {
    const box = `${entry!.contentRect.width}x${entry!.contentRect.height}`;
    const first = !seenBox;
    if (box === seenBox) return;
    seenBox = box;
    if (first) return;
    clearTimeout(resizeTimer);
    resizeTimer = window.setTimeout(() => {
      if (!data) return;
      size();
      cancelAnimationFrame(frame);
      shown = data.byRecord.length;
      finish();
      drawAll();
    }, 120);
  }).observe(stage);

  // One run, or a choice of runs: the figure offers whichever runs the page gives it data for.
  const choice = root.querySelector("[data-seg=\"field\"]");
  const runs = ["stdlib", "corpus"].filter((r) => root.dataset[r]);
  if (!runs.length) throw new Error("The module map has no run to draw.");
  const start = choice ? wireSeg(root, "field", (v) => void show(v)) : runs[0]!;
  root.querySelector("[data-replay]")!.addEventListener("click", () => {
    pinned = undefined;
    hide();
    // Nothing drawn yet means the data never arrived: load it again rather than replay nothing.
    if (data && drawn === which) play();
    else if (started) void show(which || start);
  });

  // The replay starts when the figure is in view, so it is not over before anyone sees it.
  let started = false;
  const watch = new IntersectionObserver(
    (entries) => {
      if (started || !entries.some((e) => e.isIntersecting)) return;
      started = true;
      watch.disconnect();
      void show(start);
    },
    { threshold: 0.35 },
  );
  watch.observe(stage);
  // Warm the other run's data once the first is drawn.
  for (const other of runs.filter((r) => r !== start)) setTimeout(() => void get(other).catch(() => {}), 4000);
}
