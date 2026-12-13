import { atPin, epochs, n, pin, pinLib, preludeDeclarations, reality, stdlib, unpublished } from "./data";
import { chip, copy, escape, icon, paras, repoUrl, terminal, title, type State } from "./parts";


interface Step {
  id: string;
  title: string;
  state: State;
  body: string;
}

/** The newest Lean release whose .olean files FrankenLean reads. */
const latestEpoch = epochs.at(-1)!;

const STEPS: Step[] = [
  {
    id: "build",
    title: "Build from source",
    state: "live",
    body:
      paras(
        "On Linux, with Git and Rust installed through rustup. The provisioning script fetches the exact asupersync revision named in `SUITE.lock` into a sibling directory, and `rust-toolchain.toml` selects the pinned Rust nightly by itself.",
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
        `# exit 0, "authority": true, "trust": "recheck", ${n(preludeDeclarations)} declarations`,
      ]) +
      paras("The report names every module it checked and the content hash of each file it read."),
  },
  {
    id: "recheck",
    title: "Re-check a whole library",
    state: "live",
    body:
      paras(
        `This is the command behind the standard-library receipt: ${n(stdlib.modules)} modules and ${n(stdlib.declarations)} declarations, through both checkers, in ${Math.round(stdlib.seconds / 60)} minutes on a ${stdlib.cpus}-CPU host under a ${Math.round(stdlib.memoryGiB)} GiB memory limit. Point it at your own build output (for example \`.lake/build/lib/lean\`) to re-check your library and its imports. Add \`--receipts FILE\` to also write a hash-chained receipt set with a row per module. The rows carry no clock values, so the same inputs reproduce the file byte for byte.`,
      ) + terminal("shell", [`$ target/release/fln ${stdlib.command.replace(/^fln /, "")}`]),
  },
  {
    id: "judge",
    title: "Judge a submitted proof",
    state: "live",
    body:
      paras(
        `Give it the challenge module that states the problem, the solution module and the theorem names, then every directory the import closure lives in: your toolchain's \`lib/lean\`, your project's build output and each package's. It reads nothing else. \`--olean-epoch\` names the Lean release that built the files (${epochs.map((e) => `\`${e}\``).join(", ")}). Options can also come from a \`comparator.json\` manifest.`,
      ) +
      terminal("shell", [
        `$ LIB=~/.elan/toolchains/leanprover--lean4---${latestEpoch}/lib/lean`,
        "$ target/release/fln compare-challenge --challenge-module Challenge --solution-module Solution \\",
        `    --theorem main --olean-epoch ${latestEpoch} --json \\`,
        "    $LIB .lake/build/lib/lean .lake/packages/*/.lake/build/lib/lean",
        `# or: target/release/fln compare-challenge --config comparator.json --olean-epoch ${latestEpoch} --json <the same directories>`,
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
        `Verification needs only the capsule and the \`fln\` binary. In the status check of ${reality.capsule.date}${atPin(reality.capsule.pin, "short")}, a ${n(reality.capsule.bytes)}-byte capsule verified with \`LEAN_PATH\` pointing nowhere.`,
      ),
  },
];

const EXITS: [code: string, meaning: string][] = [
  ["0", "Success: checked, verified or complete."],
  ["1", "Rejected or failed: a kernel rejection, a disagreement between the checkers, a malformed file or a mismatch."],
  ["2", "Usage error."],
  ["3", "Inconclusive: a time, memory or byte budget ran out, so there is no verdict either way."],
  ["4", "Internal fault in FrankenLean itself."],
  ["5", "On the roadmap: the command names the milestone it waits on."],
];

const TIPS = [
  "Name the module targets you want built, as in `lake build +My.Module:olean`; the `.olean` files it writes are ones Lean itself imports.",
  "To re-check compiled code, point `fln check-module` or `fln compare-challenge` at the `.lake/build/lib/lean` directories your project already has: no rebuild is needed.",
  "`leanc` passes its arguments to your system C compiler (`LEAN_CC`, else `cc`); `--print-cflags` and `--print-ldflags` print the pinned toolchain's flags.",
];

export const start = () => `
<section class="page-head"><div class="wrap"><p class="kick">Get started</p><h1 class="d2">${title("Run FrankenLean *on your own proofs*.")}</h1>
<p class="lede">${copy(
  "Each step below uses commands and flags from the current source, says what it needs, and shows what it prints.",
)}</p>${unpublished ? `<p class="page-note">${copy(unpublished)}</p>` : ""}
<nav class="page-toc" aria-label="Steps">${STEPS.map((s, i) => `<a href="#${s.id}"><span class="num">${String(i + 1).padStart(2, "0")}</span>${escape(s.title)}</a>`).join("")}<a href="#exits"><span class="num">${String(STEPS.length + 1).padStart(2, "0")}</span>Exit codes</a><a href="#tips"><span class="num">${String(STEPS.length + 2).padStart(2, "0")}</span>Good to know</a></nav></div></section>
<div class="wrap steps">${STEPS.map(
  (s, i) =>
    `<section class="step" id="${s.id}" aria-labelledby="${s.id}-title"><div class="step-n num" aria-hidden="true">${String(i + 1).padStart(2, "0")}</div><div class="step-body"><div class="step-head"><h2 id="${s.id}-title">${escape(s.title)}</h2>${chip(s.state)}</div>${s.body}</div></section>`,
).join("")}
<section class="step" id="exits" aria-labelledby="exits-title"><div class="step-n num" aria-hidden="true">${String(STEPS.length + 1).padStart(2, "0")}</div><div class="step-body"><div class="step-head"><h2 id="exits-title">Exit codes</h2></div>${paras(
  "Every `fln` command uses the same codes, so a script can tell a rejection from a budget that ran out.",
)}<dl class="exits">${EXITS.map(([c, m]) => `<div><dt class="num">${c}</dt><dd>${copy(m)}</dd></div>`).join("")}</dl></div></section>
<section class="step" id="tips" aria-labelledby="tips-title"><div class="step-n num" aria-hidden="true">${String(STEPS.length + 2).padStart(2, "0")}</div><div class="step-body"><div class="step-head"><h2 id="tips-title">Good to know</h2></div><ul class="ticks">${TIPS.map((t) => `<li>${copy(t)}</li>`).join("")}</ul>
<div class="cta"><a class="btn" href="/status/">Roadmap${icon("right")}</a><a class="btn ghost" href="${repoUrl}/blob/main/README.md" rel="noopener">README${icon("out")}</a></div></div></section></div>`;
