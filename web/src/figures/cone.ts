/**
 * What one edit costs under file-granular rebuilds (Lake today) and declaration-granular ones (the
 * Ledger design, plan §13.2). A small hand-made graph: the point is the shape of the cone, not the size.
 */
import { calm, wireSeg } from "./seg";

const SVG = "http://www.w3.org/2000/svg";
type Kind = "def" | "thm";
interface Node {
  id: string;
  kind: Kind;
  file: number;
  uses: string[];
}
// Main.lean sits between the two files it imports, so every edge joins neighbouring columns.
const FILES: { name: string; imports: number[] }[] = [
  { name: "Basic.lean", imports: [] },
  { name: "Order.lean", imports: [0] },
  { name: "Main.lean", imports: [1, 3] },
  { name: "Sum.lean", imports: [] },
];
const NODES: Node[] = [
  { id: "double", kind: "def", file: 0, uses: [] },
  { id: "double_add", kind: "thm", file: 0, uses: ["double"] },
  { id: "double_zero", kind: "thm", file: 0, uses: ["double"] },
  { id: "half", kind: "def", file: 0, uses: [] },
  { id: "half_double", kind: "thm", file: 0, uses: ["half", "double_add"] },
  { id: "double_le", kind: "thm", file: 1, uses: ["double", "double_add"] },
  { id: "double_mono", kind: "thm", file: 1, uses: ["double_le"] },
  { id: "clamp", kind: "def", file: 1, uses: [] },
  { id: "clamp_le", kind: "thm", file: 1, uses: ["clamp"] },
  { id: "clamp_double", kind: "thm", file: 1, uses: ["clamp", "double_mono"] },
  { id: "sumTo", kind: "def", file: 3, uses: [] },
  { id: "sumTo_zero", kind: "thm", file: 3, uses: ["sumTo"] },
  { id: "sumTo_succ", kind: "thm", file: 3, uses: ["sumTo"] },
  { id: "sumTo_le", kind: "thm", file: 3, uses: ["sumTo_succ"] },
  { id: "sumTo_pos", kind: "thm", file: 3, uses: ["sumTo_succ"] },
  { id: "bound", kind: "def", file: 2, uses: ["clamp", "sumTo"] },
  { id: "bound_le", kind: "thm", file: 2, uses: ["bound", "sumTo_le"] },
  { id: "bound_double", kind: "thm", file: 2, uses: ["bound", "double_le"] },
  { id: "total", kind: "def", file: 2, uses: ["bound"] },
  { id: "total_eq", kind: "thm", file: 2, uses: ["total", "sumTo_succ"] },
];
const EDITED = "double_add";

const WHY: Record<string, string> = {
  "file:proof": "Basic.lean changed, so Lake elaborates it again, then Order.lean, which imports it, and Main.lean, which imports Order.lean. Sum.lean does not depend on it and is reused.",
  "file:statement": "Lake sees the same thing as for a proof edit: Basic.lean changed, so it and every file that imports it are elaborated again.",
  "file:comment": "A comment shifts the positions recorded in the compiled file, so to Lake it is a change like any other: the same three files are elaborated again.",
  "decl:proof": "Other declarations depend on what a theorem states, never on how it is proved, so only double_add is checked again.",
  "decl:statement": "The two declarations that use double_add are elaborated again, one of them in Order.lean. Their own statements do not change, so the rebuild stops there.",
  "decl:comment": "No declaration's content changed, so nothing is elaborated again. Only the recorded positions are updated.",
};

/** Which declarations each choice rebuilds, and in which wave. */
function rebuilt(edit: string, policy: string): Map<string, number> {
  const out = new Map<string, number>();
  if (policy === "file") {
    const edited = NODES.find((n) => n.id === EDITED)!.file;
    const depth = new Map<number, number>([[edited, 0]]);
    for (let changed = true; changed; ) {
      changed = false;
      FILES.forEach((f, i) => {
        if (depth.has(i)) return;
        const from = f.imports.filter((j) => depth.has(j));
        if (!from.length) return;
        depth.set(i, 1 + Math.max(...from.map((j) => depth.get(j)!)));
        changed = true;
      });
    }
    for (const n of NODES) if (depth.has(n.file)) out.set(n.id, depth.get(n.file)!);
    return out;
  }
  if (edit === "comment") return out;
  out.set(EDITED, 0);
  if (edit === "statement") for (const n of NODES) if (n.uses.includes(EDITED)) out.set(n.id, 1);
  return out;
}

interface Layout {
  w: number;
  h: number;
  box: { x: number; y: number; w: number; h: number }[];
  at: Map<string, { x: number; y: number; w: number }>;
}
function layout(narrow: boolean): Layout {
  const cols = narrow ? 2 : 4;
  const colW = narrow ? 180 : 180;
  const rowH = narrow ? 40 : 46;
  const head = 34;
  const boxH = head + 5 * rowH + 4;
  const gap = narrow ? 14 : 0;
  const at = new Map<string, { x: number; y: number; w: number }>();
  const box = FILES.map((_, i) => {
    const c = i % cols;
    const r = Math.floor(i / cols);
    return { x: 6 + c * colW, y: 6 + r * (boxH + gap), w: colW - 12, h: boxH };
  });
  const count = new Map<number, number>();
  for (const n of NODES) {
    const b = box[n.file]!;
    const k = count.get(n.file) ?? 0;
    count.set(n.file, k + 1);
    at.set(n.id, { x: b.x + 12, y: b.y + head + k * rowH + (rowH - 26) / 2, w: b.w - 24 });
  }
  const rows = Math.ceil(FILES.length / cols);
  return { w: cols * colW, h: 12 + rows * boxH + (rows - 1) * gap, box, at };
}

function el<K extends keyof SVGElementTagNameMap>(name: K, attrs: Record<string, string | number>, parent?: Element) {
  const node = document.createElementNS(SVG, name);
  for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, String(v));
  parent?.append(node);
  return node;
}

export default function cone(root: HTMLElement) {
  const svg = root.querySelector<SVGSVGElement>("svg.cone")!;
  const stage = root.querySelector<HTMLElement>(".cone-stage")!;
  const countEl = root.querySelector("[data-rebuilt]")!;
  root.querySelector("[data-total]")!.textContent = String(NODES.length);
  const why = root.querySelector("[data-why]");
  let edit = "proof";
  let policy = "file";
  let narrow: boolean | undefined;
  const nodeEls = new Map<string, SVGGElement>();
  const edgeEls: { from: string; to: string; path: SVGPathElement }[] = [];

  function draw() {
    const isNarrow = stage.getBoundingClientRect().width < 560;
    if (isNarrow === narrow) return;
    narrow = isNarrow;
    const L = layout(isNarrow);
    svg.replaceChildren();
    nodeEls.clear();
    edgeEls.length = 0;
    svg.setAttribute("viewBox", `0 0 ${L.w} ${L.h}`);
    FILES.forEach((f, i) => {
      const b = L.box[i]!;
      const g = el("g", { class: "file" }, svg);
      el("rect", { x: b.x, y: b.y, width: b.w, height: b.h, rx: 12 }, g);
      el("text", { x: b.x + 12, y: b.y + 21 }, g).textContent = f.name;
    });
    const edges = el("g", { class: "edges" }, svg);
    for (const n of NODES)
      for (const used of n.uses) {
        const a = L.at.get(n.id)!;
        const b = L.at.get(used)!;
        const same = NODES.find((m) => m.id === used)!.file === n.file;
        let d: string;
        if (same) {
          // Inside one file: a loop out to the left of the column.
          const x = a.x - 1;
          d = `M${x} ${a.y + 13}C${x - 18} ${a.y + 13} ${x - 18} ${b.y + 13} ${x} ${b.y + 13}`;
        } else if (Math.abs(a.x - b.x) < 1) {
          // Different files stacked in one column: a loop out to the right.
          const x = a.x + a.w + 1;
          d = `M${x} ${a.y + 13}C${x + 16} ${a.y + 13} ${x + 16} ${b.y + 13} ${x} ${b.y + 13}`;
        } else {
          const x1 = a.x;
          const y1 = a.y + 13;
          const x2 = b.x + b.w;
          const y2 = b.y + 13;
          const bend = Math.max(30, Math.abs(x1 - x2) * 0.4);
          d = x1 > x2 ? `M${x1} ${y1}C${x1 - bend} ${y1} ${x2 + bend} ${y2} ${x2} ${y2}` : `M${x1 + a.w} ${y1}C${x1 + a.w + bend} ${y1} ${b.x - bend} ${y2} ${b.x} ${y2}`;
        }
        edgeEls.push({ from: n.id, to: used, path: el("path", { class: "edge", d }, edges) });
      }
    for (const n of NODES) {
      const p = L.at.get(n.id)!;
      const g = el("g", { class: "node" }, svg);
      el("rect", { x: p.x, y: p.y, width: p.w, height: 26, rx: 7 }, g);
      const t = el("text", { x: p.x + 10, y: p.y + 17 }, g);
      el("tspan", { class: "kind" }, t).textContent = `${n.kind} `;
      t.append(n.id);
      nodeEls.set(n.id, g);
    }
    paint(false);
  }

  function paint(animate = true) {
    const set = rebuilt(edit, policy);
    const motion = animate && !calm();
    for (const n of NODES) {
      const g = nodeEls.get(n.id)!;
      const wave = set.get(n.id);
      g.style.transitionDelay = motion && wave !== undefined ? `${wave * 160}ms` : "0ms";
      for (const child of g.children) (child as SVGElement).style.transitionDelay = g.style.transitionDelay;
      g.classList.toggle("rebuilt", wave !== undefined);
      g.classList.toggle("edited", n.id === EDITED);
    }
    for (const e of edgeEls) e.path.classList.toggle("hot", set.has(e.from) && (set.has(e.to) || e.to === EDITED));
    countEl.textContent = String(set.size);
    if (why) why.textContent = WHY[`${policy}:${edit}`] ?? "";
    root.dataset.policy = policy;
  }

  edit = wireSeg(root, "edit", (v) => {
    edit = v;
    paint();
  });
  policy = wireSeg(root, "policy", (v) => {
    policy = v;
    paint();
  });
  draw();
  new ResizeObserver(() => draw()).observe(stage);
}
