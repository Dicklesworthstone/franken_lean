/** What `verify-capsule --require-semantic` reports for each kind of input. Each case is a tested outcome. */
import { wireSeg } from "./seg";

type Tone = "accept" | "reject" | "open" | "skip";
interface Case {
  hash: [Tone, string];
  decl: [Tone, string];
  verdict: [Tone, string, string];
  note: string;
}

export default function capsule(root: HTMLElement) {
  const box = root.querySelector<HTMLElement>(".capsule")!;
  const declared = box.querySelector("[data-decl]")!.textContent ?? "";
  const CASES: Record<string, Case> = {
    sealed: {
      hash: ["accept", "Match"],
      decl: ["accept", declared],
      verdict: ["accept", "declarations_verified", "exit 0"],
      note: "Every declaration is rebuilt from an empty environment and checked again. No Lean installation, import path or cache is consulted.",
    },
    forged: {
      hash: ["accept", "Match: every checksum was recomputed"],
      decl: ["reject", "A theorem fails the kernel"],
      verdict: ["reject", "kernel-rejection", "exit 1"],
      note: "Whoever forged the proof also resealed every object, so all the checksums agree. A checksum-only check would pass it. Re-checking the declarations does not.",
    },
    budget: {
      hash: ["skip", "Not reached"],
      decl: ["skip", "Not reached"],
      verdict: ["open", "resource", "exit 3"],
      note: "With --max-bytes set below the capsule's size, verification stops before reading it and says so. Running out of budget is never reported as a pass or a fail.",
    },
  };
  const tone = (el: Element, t: Tone) => {
    el.classList.remove("reject", "open", "skip");
    if (t !== "accept") el.classList.add(t);
  };
  const show = (name: string) => {
    const c = CASES[name]!;
    box.dataset.case = name;
    const hash = box.querySelector('[data-step="hash"]')!;
    const decl = box.querySelector('[data-step="decl"]')!;
    const verdict = box.querySelector('[data-step="verdict"]')!;
    tone(hash, c.hash[0]);
    hash.querySelector("[data-hash]")!.textContent = c.hash[1];
    tone(decl, c.decl[0]);
    decl.querySelector("[data-decl]")!.textContent = c.decl[1];
    tone(verdict, c.verdict[0]);
    verdict.querySelector("[data-verdict]")!.textContent = c.verdict[1];
    verdict.querySelector("[data-exit]")!.textContent = c.verdict[2];
    box.querySelector("[data-note]")!.textContent = c.note;
  };
  show(wireSeg(root, "capsule", show));
}
