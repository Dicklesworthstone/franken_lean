/** How the kernel's and the independent checker's verdicts combine, case by case. */
import { wireSeg } from "./seg";

type Seat = "accept" | "reject" | "open";
interface Case {
  decl: string;
  k1: [Seat, string];
  ck: [Seat, string];
  outcome: [Seat, string, string];
  text: string;
}
const CASES: Record<string, Case> = {
  sound: {
    decl: "theorem add_comm (a b : Nat) : a + b = b + a",
    k1: ["accept", "Accepts"],
    ck: ["accept", "Accepts"],
    outcome: ["accept", "Accepted", "exit 0"],
    text: "Both checkers accept, so the declaration is admitted and counted as checked.",
  },
  bad: {
    decl: "theorem bad : (1 : Nat) = 2 := rfl",
    k1: ["reject", "Rejects"],
    ck: ["reject", "Rejects"],
    outcome: ["reject", "Rejected", "exit 1"],
    text: "Both checkers reject it. The module fails, the report names the declaration, and nothing from it enters the environment.",
  },
  bug: {
    decl: "theorem bad : (1 : Nat) = 2 := rfl",
    k1: ["accept", "Accepts (planted bug)"],
    ck: ["reject", "Rejects"],
    outcome: ["reject", "Disagreement: failed", "exit 1"],
    text: "One checker accepts what the other rejects. There is no vote and no tie-break: the module fails and the report records both readings, so the bug shows up instead of the proof getting through.",
  },
  budget: {
    decl: "theorem big : Nat.ack 4 2 = …  := by decide",
    k1: ["open", "Ran out of steps"],
    ck: ["open", "No answer"],
    outcome: ["open", "Inconclusive", "exit 3"],
    text: "No checker reached a verdict within its budget. The result is inconclusive: never cached, and never reported as accepted or as rejected. A larger --max-steps may settle it.",
  },
};

export default function council(root: HTMLElement) {
  const box = root.querySelector<HTMLElement>(".council")!;
  const set = (el: Element, state: Seat) => {
    el.classList.remove("accept", "reject", "open");
    if (state !== "accept") el.classList.add(state);
  };
  const show = (name: string) => {
    const c = CASES[name]!;
    box.dataset.case = name;
    box.querySelector("[data-decl]")!.textContent = c.decl;
    for (const [seat, [state, text]] of [
      ["k1", c.k1],
      ["ck", c.ck],
    ] as const) {
      const el = box.querySelector(`[data-seat="${seat}"]`)!;
      set(el, state);
      el.querySelector("[data-v]")!.textContent = text;
    }
    const out = box.querySelector("[data-outcome]")!;
    set(out, c.outcome[0]);
    out.querySelector("[data-o-title]")!.textContent = c.outcome[1];
    out.querySelector("[data-o-exit]")!.textContent = c.outcome[2];
    out.querySelector("[data-o-text]")!.textContent = c.text;
  };
  show(wireSeg(root, "council", show));
}
