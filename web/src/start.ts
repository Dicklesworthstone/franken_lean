import { cli, n, pin, pinLib, reality, stdlib, unpublished } from "./data";
import { and, chip, copy, escape, icon, paras, repoUrl, terminal, title, type State } from "./parts";


interface Step {
  id: string;
  title: string;
  state: State;
  body: string;
}

const STEPS: Step[] = [
  {
    id: "build",
    title: "Build from source",
    state: "live",
    body:
      paras(
        "On Linux, with Git and Rust installed through rustup. The provisioning script fetches the exact asupersync revision named in `SUITE.lock` into a sibling directory, and `rust-toolchain.toml` selects the pinned Rust nightly by itself. There are no release binaries yet.",
      ) +
      terminal("shell", [
        `$ git clone ${repoUrl}`,
        "$ cd franken_lean",
        "$ bash scripts/ci/checkout_asupersync.sh",
        "$ cargo build --release --locked -p fln-cli --bins",
        "# Binaries: target/release/fln, lean, lake and leanc",
      ]),
  },
  {
    id: "theorem",
    title: "Check a theorem with no Lean installed",
    state: "live",
    body:
      paras(
        "A `prelude` file imports nothing, so this needs no Lean library on the machine. The `lean` binary here is FrankenLean's, built in the previous step.",
      ) +
      terminal("shell", [
        "$ printf '%s\\n' 'prelude' 'theorem keep (P : Prop) (h : P) : P := h' | target/release/lean --stdin",
        "# exit 0: elaborated, then checked by the kernel and the independent checker",
      ]),
  },
  {
    id: "module",
    title: "Re-check one compiled module",
    state: "live",
    body:
      paras(
        `Install Lean ${pin.reference}'s compiled library with elan, then re-check \`Init.Prelude\` and everything it imports. FrankenLean reads only the files you point it at: no \`LEAN_PATH\`, no cache, no Lean executable.`,
      ) +
      terminal("shell", [
        `$ elan toolchain install leanprover/lean4:${pin.reference}`,
        `$ target/release/fln check-module --json --jobs 2 Init.Prelude ${pinLib}`,
        '# exit 0, "authority": true, "trust": "recheck", 2,314 declarations',
      ]) +
      paras("The report names every module it checked and the content hash of each file it read."),
  },
  {
    id: "recheck",
    title: "Re-check a whole library",
    state: "live",
    body:
      paras(
        `This is the command behind the standard-library receipt: ${n(stdlib.modules)} modules and ${n(stdlib.declarations)} declarations. It took ${Math.round(stdlib.seconds / 60)} minutes with ${stdlib.jobs} jobs on a busy host with ${stdlib.cpus} CPU threads, under a ${stdlib.memoryGiB} GiB virtual-memory limit. Point it at your own build output (for example \`.lake/build/lib/lean\`) to re-check your library and its imports. Add \`--receipts FILE\` to also write a hash-chained receipt set with a row per module. The rows carry no clock values, so the same inputs reproduce the file byte for byte.`,
      ) + terminal("shell", [`$ target/release/fln ${stdlib.command.replace(/^fln /, "")}`]),
  },
  {
    id: "judge",
    title: "Judge a submitted proof",
    state: "live",
    body:
      paras(
        "Give it the challenge module that states the problem, the solution module, the theorem names and the build directory. Options can also come from a `comparator.json` manifest.",
      ) +
      terminal("shell", [
        "$ target/release/fln compare-challenge --challenge-module Challenge --solution-module Solution \\",
        "    --theorem main --json .lake/build/lib/lean",
        "# or: target/release/fln compare-challenge --config comparator.json .lake/build/lib/lean",
      ]) +
      paras(
        "Exit 0 means the solution's whole import closure checked through both checkers, every target is a theorem matching the challenge, and its axioms stay within `propext`, `Quot.sound` and `Classical.choice`. `--permitted-axiom NAME` widens that list explicitly.",
      ),
  },
  {
    id: "capsule",
    title: "Seal a proof into one file, and verify it anywhere",
    state: "live",
    body:
      paras(
        "Put the `.olean` files of a closed set of modules in a directory, named by module path (`A/B.olean` holds `A.B`), with their `.olean.server` and `.olean.private` companions. Sealing checks them all before it writes anything.",
      ) +
      terminal("shell", [
        "$ target/release/fln seal-capsule --output proof.flnpack capsule-modules/",
        "$ target/release/fln verify-capsule --require-semantic --json proof.flnpack",
        '# "status": "declarations_verified", "verification_method": "full_recomputation"',
      ]) +
      paras(
        `Verification needs only the capsule and the \`fln\` binary. In the status check of ${reality.date}, a ${n(reality.capsuleBytes)}-byte capsule verified with \`LEAN_PATH\` pointing nowhere.`,
      ),
  },
];

const EXITS: [code: string, meaning: string][] = [
  ["0", "Success: checked, verified or complete."],
  ["1", "Rejected or failed: a kernel rejection, a disagreement between the checkers, a malformed file or a mismatch."],
  ["2", "Usage error."],
  ["3", "Inconclusive: a time, memory or byte budget ran out, so there is no verdict either way."],
  ["4", "Internal fault in FrankenLean itself."],
  ["5", "Not implemented yet, with a notice naming the gate it waits on."],
];

const NOT_YET = [
  "Bare `lake build` refuses; build explicit module targets such as `lake build +My.Module:olean`.",
  "Lean's own library cannot yet be elaborated from source: the source path stops on `Init/Prelude.lean`.",
  `${and(cli.exit5.map((v) => `\`fln ${v}\``))} exit 5, as the CLI's own tests require.`,
  "`leanc` passes its arguments to your system C compiler, and its link flags name Lean's own runtime libraries.",
  "No install script, release binaries or elan toolchain package exist yet.",
];

export const start = () => `
<section class="page-head"><div class="wrap"><p class="kick">Get started</p><h1 class="d2">${title("Run the part *that works today*.")}</h1>
<p class="lede">${copy(
  "Each step below uses commands and flags from the current source, says what it needs, and shows what it prints. What is not built yet is listed in the last section.",
)}</p>${unpublished ? `<p class="page-note">${copy(unpublished)}</p>` : ""}
<nav class="page-toc" aria-label="Steps">${STEPS.map((s, i) => `<a href="#${s.id}"><span class="num">${String(i + 1).padStart(2, "0")}</span>${escape(s.title)}</a>`).join("")}<a href="#exits"><span class="num">${String(STEPS.length + 1).padStart(2, "0")}</span>Exit codes</a><a href="#not-yet"><span class="num">${String(STEPS.length + 2).padStart(2, "0")}</span>Not there yet</a></nav></div></section>
<div class="wrap steps">${STEPS.map(
  (s, i) =>
    `<section class="step" id="${s.id}" aria-labelledby="${s.id}-title"><div class="step-n num" aria-hidden="true">${String(i + 1).padStart(2, "0")}</div><div class="step-body"><div class="step-head"><h2 id="${s.id}-title">${escape(s.title)}</h2>${chip(s.state)}</div>${s.body}</div></section>`,
).join("")}
<section class="step" id="exits" aria-labelledby="exits-title"><div class="step-n num" aria-hidden="true">${String(STEPS.length + 1).padStart(2, "0")}</div><div class="step-body"><div class="step-head"><h2 id="exits-title">Exit codes</h2></div>${paras(
  "Every `fln` command uses the same codes, so a script can tell a rejection from a budget that ran out.",
)}<dl class="exits">${EXITS.map(([c, m]) => `<div><dt class="num">${c}</dt><dd>${copy(m)}</dd></div>`).join("")}</dl></div></section>
<section class="step" id="not-yet" aria-labelledby="not-yet-title"><div class="step-n num" aria-hidden="true">${String(STEPS.length + 2).padStart(2, "0")}</div><div class="step-body"><div class="step-head"><h2 id="not-yet-title">Not there yet</h2>${chip("designed", "Open")}</div><ul class="ticks open">${NOT_YET.map((t) => `<li>${copy(t)}</li>`).join("")}</ul>
<div class="cta"><a class="btn" href="/status/">Full status${icon("right")}</a><a class="btn ghost" href="${repoUrl}/blob/main/README.md" rel="noopener">README${icon("out")}</a></div></div></section></div>`;
