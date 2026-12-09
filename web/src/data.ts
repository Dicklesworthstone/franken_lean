/**
 * Every number on the site, read from the repository when the site is built.
 *
 * The rule this file exists for: a figure on the page must name the artifact that produced it,
 * and the build must fail if that artifact disappears or changes shape. Nothing below is typed in
 * by hand except the paths of the artifacts themselves.
 */
import { existsSync, statSync } from "node:fs";
import { join, resolve } from "node:path";

export const repoRoot = resolve(import.meta.dir, "../..");

function git(...args: string[]) {
  const run = Bun.spawnSync(["git", "-C", repoRoot, ...args], { stdout: "pipe", stderr: "pipe" });
  if (run.exitCode !== 0) throw new Error(`git ${args.join(" ")} failed: ${run.stderr.toString()}`);
  return run.stdout.toString().trim();
}

/**
 * The commit the site is built from, resolved once. Every artifact below is read from this commit
 * and never from the working tree, so other people's uncommitted edits cannot reach a page that is
 * stamped with it, and a commit landing mid-build cannot mix two states.
 */
export const rev = git("rev-parse", "HEAD");

/** Many files from `rev` through one `git cat-file --batch`. A path missing from the commit throws. */
function readMany(paths: string[]): Map<string, string> {
  const run = Bun.spawnSync(["git", "-C", repoRoot, "cat-file", "--batch"], {
    stdin: new TextEncoder().encode(paths.map((p) => `${rev}:${p}\n`).join("")),
    stdout: "pipe",
    stderr: "pipe",
  });
  if (run.exitCode !== 0) throw new Error(`git cat-file failed: ${run.stderr.toString()}`);
  const bytes = run.stdout;
  const decoder = new TextDecoder();
  const files = new Map<string, string>();
  let at = 0;
  for (const path of paths) {
    const eol = bytes.indexOf(10, at);
    const header = decoder.decode(bytes.subarray(at, eol));
    const size = Number(header.match(/^[0-9a-f]+ blob (\d+)$/)?.[1] ?? Number.NaN);
    if (!Number.isFinite(size)) throw new Error(`The site cannot be built: ${path} is not a file at ${rev} (${header}).`);
    files.set(path, decoder.decode(bytes.subarray(eol + 1, eol + 1 + size)));
    at = eol + 1 + size + 1;
  }
  return files;
}
const read = (path: string) => readMany([path]).get(path)!;
const json = <T>(path: string): T => JSON.parse(read(path)) as T;

function need<T>(value: T | undefined | null, what: string): T {
  if (value === undefined || value === null || (typeof value === "number" && !Number.isFinite(value)))
    throw new Error(`The site cannot be built: ${what} is missing from the repository artifacts.`);
  return value;
}

const seconds = (exit: string) => Number(need(exit.match(/elapsed=(\d+)s/)?.[1], "an elapsed time"));
const day = (iso: string) => need(iso.match(/^\d{4}-\d{2}-\d{2}/)?.[0], "a date");

/* ---------- The evidence directory ---------- */
const EVIDENCE = "crates/fln-conformance/evidence";
export const paths = {
  stdlibReceipt: `${EVIDENCE}/stdlib_frontier/v4.32.0.receipt.json`,
  stdlibRows: `${EVIDENCE}/stdlib_frontier/v4.32.0.json`,
  matrix: `${EVIDENCE}/corpus_thread_matrix/v4.32.0.jsonl`,
  t2: `${EVIDENCE}/t2_differential/ledger.tsv`,
  unsafe: "ci/UNSAFE_LEDGER.txt",
  registry: "ci/SUBSYSTEM_REGISTRY.txt",
  lock: "SUITE.lock",
  epochs: "crates/fln-olean/src/pin.rs",
  status: "IMPLEMENTATION_STATUS.md",
  verbsTest: "crates/fln-cli/tests/cli_personalities_and_verbs.rs",
  mcpTest: "crates/fln-cli/tests/cache_replay_mcp_e2e.rs",
  landmarks: "web/evidence/landmarks.json",
};

interface FrontierResult {
  modules: number;
  accepted: number;
  failed: number;
  inconclusive: number;
  blocked: number;
  acceptedDeclarations: number;
  authority: boolean;
  provisional?: boolean;
  acceptedUnderAssumptions?: number;
  checkerPolicy?: { k1Checked: number; checkerSelected: number; skipped: number };
}

/* ---------- The standard library run: the authoritative one ---------- */
const stdlibReceipt = json<{
  command: string;
  limits: string;
  exit: string;
  host: { cpus: number; captured_utc: string };
  result: FrontierResult;
  not_established: string;
}>(paths.stdlibReceipt);
/** The receipt as committed. The page's excerpt is a subset of these keys, never a retyping. */
export const stdlibReceiptRaw = stdlibReceipt as unknown as Record<string, unknown>;
export const stdlib = {
  modules: need(stdlibReceipt.result.modules, "the stdlib module count"),
  accepted: need(stdlibReceipt.result.accepted, "the stdlib accepted count"),
  failed: need(stdlibReceipt.result.failed, "the stdlib failure count"),
  inconclusive: need(stdlibReceipt.result.inconclusive, "the stdlib inconclusive count"),
  declarations: need(stdlibReceipt.result.acceptedDeclarations, "the stdlib declaration count"),
  authority: stdlibReceipt.result.authority,
  seconds: seconds(stdlibReceipt.exit),
  date: day(stdlibReceipt.host.captured_utc),
  cpus: stdlibReceipt.host.cpus,
  command: stdlibReceipt.command,
  jobs: Number(need(stdlibReceipt.command.match(/--jobs (\d+)/)?.[1], "the stdlib run's --jobs")),
  /** The run's ulimit -v, in GiB. */
  memoryGiB: Number(need(stdlibReceipt.limits.match(/ulimit -v (\d+)/)?.[1], "the stdlib run's memory limit")) / 1024 ** 2,
  caveat: stdlibReceipt.not_established,
};
if (!stdlib.authority || stdlib.accepted !== stdlib.modules)
  throw new Error("The stdlib receipt no longer says what the site says about it.");

/* ---------- Per-module rows for the hero map ---------- */
interface Row {
  module: string;
  verdict: string;
  declarations: number;
  totalDeclarations?: number;
}
const VERDICTS = ["accepted", "accepted-under-assumptions", "inconclusive", "blocked", "failed"] as const;
export type Verdict = (typeof VERDICTS)[number];
const verdictCode = (v: string) => {
  const i = (VERDICTS as readonly string[]).indexOf(v);
  if (i < 0) throw new Error(`Unknown verdict in a frontier row: ${v}`);
  return i;
};
/**
 * The rows, front-coded: each name stores how many leading characters it shares with the one
 * before it. Sorted names share long prefixes (`Mathlib.Algebra.Group.…`), so this is small.
 * Each row also keeps its position in the file, which is the order the run recorded it.
 */
function packRows(rows: Row[]) {
  const sorted = rows
    .map((r, recorded) => ({ r, recorded }))
    .sort((a, b) => (a.r.module < b.r.module ? -1 : a.r.module > b.r.module ? 1 : 0));
  let previous = "";
  const out: [number, string, number, number, number][] = [];
  for (const { r, recorded } of sorted) {
    let shared = 0;
    while (shared < previous.length && shared < r.module.length && previous[shared] === r.module[shared]) shared++;
    out.push([shared, r.module.slice(shared), Math.max(r.declarations, r.totalDeclarations ?? 0), verdictCode(r.verdict), recorded]);
    previous = r.module;
  }
  return out;
}
const stdlibRows = json<{ rows: Row[] }>(paths.stdlibRows).rows;
if (stdlibRows.length !== stdlib.modules) throw new Error("The stdlib frontier result file and its receipt disagree on the module count.");
export const mapData = {
  verdicts: VERDICTS,
  stdlib: packRows(stdlibRows),
};

/* ---------- Thread-count determinism of kernel re-checking ---------- */
const matrixRuns = read(paths.matrix)
  .split("\n")
  .filter((l) => l.trim())
  .map(
    (l) =>
      JSON.parse(l) as {
        widths: number[];
        units_compared: number;
        diverging_modules: number;
        corpus_digests: string[];
        observed_unix_s: number;
        per_width_ms: number[];
        class: string;
        modules: number;
      },
  );
const lastRun = need(matrixRuns.at(-1), "a thread-matrix observation");
export const matrix = {
  runs: matrixRuns.length,
  widths: lastRun.widths,
  units: lastRun.units_compared,
  modules: lastRun.modules,
  diverging: matrixRuns.reduce((n, r) => n + r.diverging_modules, 0),
  digests: lastRun.corpus_digests,
  identical: matrixRuns.every((r) => new Set(r.corpus_digests).size === 1),
  date: new Date(lastRun.observed_unix_s * 1000).toISOString().slice(0, 10),
  perWidthMinutes: lastRun.per_width_ms.map((ms) => ms / 60000),
  claimClass: lastRun.class,
};
if (!matrix.identical || matrix.diverging !== 0)
  throw new Error("The thread matrix now records a divergence. The determinism section must change.");

/* ---------- Source elaboration against Lean, file by file ---------- */
const t2Rows = read(paths.t2)
  .split("\n")
  .filter((l) => l && !l.startsWith("#"))
  .map((l) => l.split("\t"));
const bothAccept = t2Rows.filter((r) => r[2] === "accept" && r[3] === "accept");
export const t2 = {
  files: t2Rows.length,
  verdictsAgree: t2Rows.filter((r) => r[2] === r[3]).length,
  bothAccept: bothAccept.length,
  bothReject: t2Rows.filter((r) => r[2] === "reject" && r[3] === "reject").length,
  /** The declarations written in the file. */
  primaryIdentical: bothAccept.filter((r) => r[4] === "identical").length,
  /** Every declaration, including the equations, matchers and other auxiliaries Lean generates. */
  fullIdentical: bothAccept.filter((r) => r[5] === "identical").length,
};

/* ---------- Ledgers ---------- */
export const unsafeSites = [...read(paths.unsafe).matchAll(/^row FLN-UL-/gm)].length;

export const subsystems = [...read(paths.registry).matchAll(/^row ([^|]+)\|([^|]+)\|([^|]+)\|([^|]+)\|([^|]+)\|([^|]+)\|(.*)$/gm)]
  .map((m) => ({
    name: m[1]!.trim(),
    owner: m[2]!.trim(),
    scope: m[3]!.trim(),
    crates: m[4]!.trim() === "-" ? [] : m[4]!.trim().split(","),
    status: m[6]!.trim(),
  }))
  .filter((s) => s.owner === "franken_lean" && s.status === "active");

/* ---------- Pins ---------- */
const lock = read(paths.lock);
export const pin = {
  reference: need(lock.match(/^reference \S+ tag=(\S+)/m)?.[1], "the Reference pin"),
  corpus: need(lock.match(/^corpus \S+ tag=(\S+)/m)?.[1], "the Corpus pin"),
  rust: need(lock.match(/^rust-nightly (\S+)/m)?.[1], "the Rust pin"),
};
/** Where elan installs the pinned release's compiled library. */
export const pinLib = `~/.elan/toolchains/leanprover--lean4---${pin.reference}/lib/lean`;
const epochSource = read(paths.epochs);
const recognized = epochSource.slice(epochSource.indexOf("pub const RECOGNIZED_EPOCHS"));
export const epochs = [pin.reference, ...[...recognized.slice(0, recognized.indexOf("];")).matchAll(/tag: "(v[^"]+)"/g)].map((m) => m[1]!)];

/* ---------- The code itself ---------- */
const tracked = git("ls-tree", "-r", "-z", "--name-only", rev, "--", "crates", "tools", "tribunal")
  .split("\0")
  .filter((p) => p.endsWith(".rs"));
let rustLines = 0;
let tests = 0;
const crateLines = new Map<string, number>();
for (const [path, text] of readMany(tracked)) {
  const lines = text.split("\n").length;
  rustLines += lines;
  tests += text.match(/^\s*#\[test\]/gm)?.length ?? 0;
  const crate = path.match(/^(?:crates|tools)\/([^/]+)\//)?.[1];
  if (crate) crateLines.set(crate, (crateLines.get(crate) ?? 0) + lines);
}
export const code = {
  files: tracked.length,
  rustLines,
  tests,
  crates: git("ls-tree", "-r", "--name-only", rev, "--", "crates")
    .split("\n")
    .filter((p) => /^crates\/[^/]+\/Cargo\.toml$/.test(p)).length,
  crateLines: Object.fromEntries(crateLines),
};

/**
 * The trusted kernel's line budget, as the CI covenant states it. The site quotes the budget and
 * not a count: the covenant's exact counting rule (tools/structure-guard, `count_loc` and
 * `release_authority_source`) is not reproduced here, and an approximate count would be a number
 * nobody produced.
 */
const budget = Number(need(read("ci/WORKSPACE_GRAPH.txt").match(/covenant fln-kernel max-loc=(\d+)/)?.[1], "the kernel budget"));

/**
 * The kernel's current line count, from structure-guard itself, and only when its answer provably
 * describes `rev`: the guard reads the working tree, so the kernel and its covenant must be
 * unmodified there, and the binary must be newer than the last change to the guard's own source.
 * Otherwise there is no current count, and the page uses the status check's dated one instead.
 */
function measureKernel(): { loc: number; why?: undefined } | { loc?: undefined; why: string } {
  if (process.env.FLN_SITE_QUICK) return { why: "skipped for a quick build (FLN_SITE_QUICK)" };
  const target = process.env.CARGO_TARGET_DIR ?? join(repoRoot, "target");
  const guardChanged = Number(git("log", "-1", "--format=%ct", rev, "--", "tools/structure-guard")) * 1000;
  const binary = [process.env.FLN_STRUCTURE_GUARD, join(target, "release/structure-guard"), join(target, "debug/structure-guard")]
    .filter((p): p is string => !!p && existsSync(p) && statSync(p).mtimeMs > guardChanged)
    .sort((x, y) => statSync(y).mtimeMs - statSync(x).mtimeMs)[0];
  if (!binary) return { why: "no structure-guard binary newer than its source" };
  if (git("status", "--porcelain", "--", "crates/fln-kernel", "ci/WORKSPACE_GRAPH.txt"))
    return { why: "the kernel or its covenant has uncommitted changes" };
  const run = Bun.spawnSync([binary, "--root", repoRoot], { stdout: "pipe", stderr: "pipe" });
  const line = `${run.stdout.toString()}${run.stderr.toString()}`.match(/line-count-covenant fln-kernel loc=(\d+) max-loc=(\d+)/);
  if (!line) return { why: "structure-guard printed no kernel covenant line" };
  if (Number(line[2]) !== budget) throw new Error("structure-guard and ci/WORKSPACE_GRAPH.txt disagree on the kernel budget.");
  if (git("rev-parse", "HEAD") !== rev) return { why: "HEAD moved while structure-guard ran" };
  return { loc: Number(line[1]) };
}
const kernelNow = measureKernel();
export const kernel = {
  budget,
  /** The count at `rev`, or undefined when it could not be measured; `unmeasured` says why. */
  loc: kernelNow.loc,
  unmeasured: kernelNow.why,
};

/* ---------- History ---------- */
const beads = read(".beads/issues.jsonl")
  .split("\n")
  .filter(Boolean)
  .map((l) => (JSON.parse(l) as { status: string }).status);
/**
 * Whether GitHub's main (as of this checkout's last fetch) already contains `rev`. Development
 * happens in a shared checkout that can run ahead of GitHub; when it does, the pages say so, since
 * a reader following a link or cloning the repository gets GitHub's main, not `rev`.
 */
function publication(): { published: boolean; notOnGitHub: number } {
  const origin = Bun.spawnSync(["git", "-C", repoRoot, "rev-parse", "--verify", "-q", "refs/remotes/origin/main"]);
  if (origin.exitCode !== 0) return { published: false, notOnGitHub: Number.NaN };
  const tip = origin.stdout.toString().trim();
  const ancestor = Bun.spawnSync(["git", "-C", repoRoot, "merge-base", "--is-ancestor", rev, tip]).exitCode;
  if (ancestor > 1) throw new Error("git merge-base --is-ancestor failed");
  return { published: ancestor === 0, notOnGitHub: Number(git("rev-list", "--count", `${tip}..${rev}`)) };
}
export const history = {
  ...publication(),
  commits: Number(git("rev-list", "--count", rev)),
  first: git("log", "--reverse", "--format=%cs", "--max-parents=0", rev).split("\n")[0]!,
  head: rev.slice(0, 10),
  headDate: git("log", "-1", "--format=%cs", rev),
  beads: beads.length,
  closed: beads.filter((s) => s === "closed").length,
  examples: git("ls-tree", "-r", "--name-only", rev, "--", "examples")
    .split("\n")
    .filter((p) => /^examples\/native_.*\.lean$/.test(p)).length,
};

/** One sentence for every page while `rev` is not on GitHub's main, and nothing once it is. */
export const unpublished = history.published
  ? ""
  : Number.isFinite(history.notOnGitHub)
    ? `GitHub's main does not include this commit yet: ${history.notOnGitHub.toLocaleString("en-US")} commits here have not been pushed, so a fresh clone may lack commands this site describes.`
    : "This checkout has no record of GitHub's main, so whether a fresh clone has every command described here is unknown.";

/*
 * ---------- The command line as its own tests describe it ----------
 * The status check is dated, and commands land after it. These two facts come from the tests that
 * assert them at `rev`, so a verb that starts working, or stops, moves the page with it.
 */
const unimplemented = need(
  read(paths.verbsTest).match(/fn unimplemented_verbs_exit_five_with_a_typed_notice\(\) \{\s*for \(args, expected_gate\) in \[(.*)\] \{/)?.[1],
  "the list of verbs that exit 5",
);
const mcpCalls = [...read(paths.mcpTest).matchAll(/"tools\/call","params":\{+"name":"(fln_[a-z_]+)"/g)].map((m) => m[1]!);
export const cli = {
  /** Each verb the tests require to exit 5 with a not-implemented notice, e.g. "doctor --sql". */
  exit5: [...unimplemented.matchAll(/vec!\[([^\]]*)\]/g)].map((m) => (JSON.parse(`[${m[1]}]`) as string[]).join(" ")),
  /** The MCP tools the end-to-end test calls over stdio, in the order it first calls them. */
  mcpTools: [...new Set(mcpCalls)],
  mcpSince: git("log", "--diff-filter=A", "--format=%cs", rev, "--", paths.mcpTest).split("\n").at(-1)!,
};
// The page says nothing records elaboration traces yet; at `rev` only the CLI (a reader) depends on fln-trace.
const traceUsers = git("grep", "-l", "-e", "^fln-trace", rev, "--", "crates/*/Cargo.toml")
  .split("\n")
  .map((l) => l.slice(rev.length + 1))
  .filter((p) => p !== "crates/fln-trace/Cargo.toml");
if (traceUsers.join() !== "crates/fln-cli/Cargo.toml")
  throw new Error(`fln-trace now has other consumers (${traceUsers.join(", ")}); recheck the site's replay item.`);
// The page names these four tools.
const named = ["fln_check_source", "fln_goal_state", "fln_fork_snapshot", "fln_search_lemmas"];
if (cli.exit5.length === 0 || !cli.mcpSince || named.some((t) => !cli.mcpTools.includes(t)))
  throw new Error("The CLI tests no longer say what the site says about the command line.");

/* ---------- The latest reality check in IMPLEMENTATION_STATUS.md ---------- */
const statusText = read(paths.status);
const latestStart = need(statusText.match(/^## Reality check, (\d{4}-\d{2}-\d{2})$/m), "the latest reality check");
const latest = statusText.slice(latestStart.index!, statusText.indexOf("\n---", latestStart.index!));
const num = (s: string | undefined, what: string) => Number(need(s, what).replaceAll(",", ""));
const grab = (re: RegExp, what: string) => need(latest.match(re), what);
const parser = grab(/\*\*([\d,]+) of ([\d,]+) commands\*\* across ([\d,]+) pinned/, "the parser tree count");
const rebuild = grab(/verify-rebuild` on pinned Prelude \| Exit 0, all three parts, ([\d,]+) bytes, byte identity/, "the Prelude rebuild");
const kernelUse = grab(/reported ([\d,]+) of ([\d,]+) kernel LOC/, "the kernel line count");
const capsule = grab(/The ([\d,]+)-byte capsule verifies (\w+) modules and (\w+) declarations/, "the capsule example");
const words: Record<string, number> = { two: 2, three: 3, four: 4, five: 5 };
const preludeStop = grab(/exits 1 at command (\d+), byte ([\d,]+)/, "the Prelude source stop");
export const reality = {
  date: latestStart[1]!,
  headline: need(latest.match(/^\*\*(FrankenLean can [^*]+)\*\*/m)?.[1], "the status headline"),
  parserExact: num(parser[1], "parser exact"),
  parserTotal: num(parser[2], "parser total"),
  parserFiles: num(parser[3], "parser files"),
  rebuildBytes: num(rebuild[1], "rebuild bytes"),
  kernelUsed: num(kernelUse[1], "kernel used"),
  kernelBudget: num(kernelUse[2], "kernel budget"),
  capsuleBytes: num(capsule[1], "capsule bytes"),
  capsuleModules: need(words[capsule[2]!], "capsule modules"),
  capsuleDeclarations: need(words[capsule[3]!], "capsule declarations"),
  preludeCommand: num(preludeStop[1], "the Prelude stop command"),
  /** The vision checklist: what the plan promises and where each part stands. */
  vision: [...latest.matchAll(/^\| (\d+) \| ([^|]+) \| ([^|]+) \| ([^|]+) \|$/gm)].map((m) => ({
    n: Number(m[1]),
    vision: m[2]!.trim(),
    state: m[3]!.trim(),
    done: m[4]!.trim(),
  })),
  /** The table of entry points exercised in that check. */
  live: [...latest.matchAll(/^\| ([^|]+) \| ([^|]+) \|$/gm)]
    .map((m) => ({ entry: m[1]!.trim(), result: m[2]!.trim() }))
    .filter((r) => r.entry !== "Entry point" && !/^-+$/.test(r.entry)),
};
if (reality.vision.length < 20 || reality.live.length < 4)
  throw new Error("The status tables changed shape; the status page would be empty.");
if (reality.kernelBudget !== kernel.budget)
  throw new Error("The status document and the CI covenant disagree on the kernel budget.");
export const statusDate = reality.date;

/* ---------- Formatting ---------- */
export const n = (v: number) => v.toLocaleString("en-US");
export const k = (v: number) => (v >= 1e6 ? `${(v / 1e6).toFixed(2)}M` : v >= 1e4 ? `${Math.round(v / 1000)}K` : n(v));

/* ---------- Six landmark formalizations, head to head with stock leanchecker ---------- */
interface LandmarkFile {
  recorded: string;
  host: string;
  method: string;
  targets: {
    id: string;
    title: string;
    authors: string;
    claim: string;
    repo: string;
    commit: string;
    frankenlean: {
      result: {
        outcome: string;
        authority: boolean;
        oleanEpoch: string;
        checkers: string[];
        solutionModuleCount: number;
        solutionDeclarations: number;
        artifactBytes: number;
        permittedAxioms: string[];
        usedAxioms: string[];
        forbiddenAxiomsFound: unknown[];
        unsafeDepsFound: unknown[];
        resultLogicalRoot: string;
        verifiedTargets: { name: string; axioms: string[] }[];
      };
      time: Record<string, string>;
    };
    leanchecker: { time: Record<string, string> };
  }[];
}
const WALL = "Elapsed (wall clock) time (h:mm:ss or m:ss)";
/** GNU time's wall clock, h:mm:ss or m:ss(.ss), in seconds. */
const wall = (s: string | undefined, what: string) => {
  const parts = need(s, what).split(":").map(Number);
  if (parts.length < 2 || parts.some((p) => !Number.isFinite(p))) throw new Error(`${what}: not a wall-clock time (${s})`);
  return parts.reduce((total, p) => total * 60 + p, 0);
};
const landmarkFile = json<LandmarkFile>(paths.landmarks);
export const landmarks = landmarkFile.targets.map((t) => {
  const r = t.frankenlean.result;
  const ok =
    r.outcome === "verified" &&
    r.authority &&
    r.checkers.join() === "k1,independent" &&
    r.forbiddenAxiomsFound.length === 0 &&
    r.unsafeDepsFound.length === 0 &&
    t.frankenlean.time["Exit status"] === "0" &&
    t.leanchecker.time["Exit status"] === "0" &&
    r.usedAxioms.every((a) => r.permittedAxioms.includes(a));
  if (!ok) throw new Error(`${paths.landmarks}: ${t.id} no longer records a verified, dual-checked run that matches leanchecker.`);
  const fln = wall(t.frankenlean.time[WALL], `${t.id} FrankenLean wall time`);
  const stock = wall(t.leanchecker.time[WALL], `${t.id} leanchecker wall time`);
  return {
    id: t.id,
    title: t.title,
    authors: t.authors,
    claim: t.claim,
    repo: t.repo,
    epoch: r.oleanEpoch,
    modules: r.solutionModuleCount,
    declarations: r.solutionDeclarations,
    bytes: r.artifactBytes,
    axioms: r.usedAxioms,
    theorems: r.verifiedTargets.map((v) => v.name),
    root: r.resultLogicalRoot,
    fln,
    stock,
    speedup: stock / fln,
  };
});
const totalStock = landmarks.reduce((s, l) => s + l.stock, 0);
const totalFln = landmarks.reduce((s, l) => s + l.fln, 0);
// Every FrankenLean run used the same --jobs, and every stock run was leanchecker --fresh; the page says both.
const jobs = new Set(landmarkFile.targets.map((t) => t.frankenlean.time["Command being timed"]?.match(/ --jobs (\d+) /)?.[1]));
if (jobs.size !== 1 || [...jobs][0] === undefined) throw new Error(`${paths.landmarks}: the FrankenLean runs do not share one --jobs value`);
if (!landmarkFile.targets.every((t) => /\/leanchecker --fresh /.test(t.leanchecker.time["Command being timed"] ?? "")))
  throw new Error(`${paths.landmarks}: not every stock run is leanchecker --fresh`);
export const scorecard = {
  jobs: Number([...jobs][0]),
  ramGiB: Number(need(landmarkFile.host.match(/(\d+) GiB RAM/)?.[1], "the landmark host's memory")),
  targets: landmarks.length,
  stock: totalStock,
  fln: totalFln,
  speedup: totalStock / totalFln,
  min: Math.min(...landmarks.map((l) => l.speedup)),
  max: Math.max(...landmarks.map((l) => l.speedup)),
  declarations: landmarks.reduce((s, l) => s + l.declarations, 0),
  bytes: landmarks.reduce((s, l) => s + l.bytes, 0),
  theorems: landmarks.reduce((s, l) => s + l.theorems.length, 0),
  recorded: landmarkFile.recorded,
  host: landmarkFile.host,
  method: landmarkFile.method,
};
/** 29,320 s → "8h 08m 40s". */
export const hms = (s: number) => {
  const t = Math.round(s);
  const h = Math.floor(t / 3600);
  const m = Math.floor((t % 3600) / 60);
  const sec = t % 60;
  return h ? `${h}h ${String(m).padStart(2, "0")}m ${String(sec).padStart(2, "0")}s` : `${m}m ${String(sec).padStart(2, "0")}s`;
};

/* ---------- What the two checkers stand on, from their manifests ---------- */
const deps = (crate: string) => {
  const manifest = read(`crates/${crate}/Cargo.toml`);
  if (/^\[(?:target\..*\.)?(?:build-)?dependencies\./m.test(manifest) || /^\[target\./m.test(manifest))
    throw new Error(`crates/${crate}/Cargo.toml declares dependencies in a form this reader does not follow.`);
  const start = manifest.indexOf("\n[dependencies]\n");
  if (start < 0) return [];
  const body = manifest.slice(start + "\n[dependencies]\n".length);
  const block = body.slice(0, body.search(/^\[/m) < 0 ? undefined : body.search(/^\[/m));
  return [...block.matchAll(/^([a-z0-9_-]+)(?:\.[a-z-]+)?\s*=/gm)].map((m) => m[1]!);
};
const forbids = (crate: string) => /^#!\[forbid\(unsafe_code\)\]/m.test(read(`crates/${crate}/src/lib.rs`));
const kernelDeps = deps("fln-kernel");
const checkerDeps = deps("fln-checker");
/** Every crate a crate depends on, transitively, through [dependencies] tables only. */
const closure = (crate: string, seen = new Set<string>()): Set<string> => {
  for (const d of deps(crate)) {
    if (seen.has(d)) continue;
    if (!d.startsWith("fln-")) throw new Error(`${crate} depends on ${d}, from outside the workspace.`);
    seen.add(d);
    closure(d, seen);
  }
  return seen;
};
export const checkers = { kernelDeps, checkerDeps, kernelClosure: [...closure("fln-kernel")].sort(), checkerClosure: [...closure("fln-checker")].sort() };
// The page says the independent checker reads .olean files and builds terms with its own code: it
// may not reach the kernel, the shared environment, or the shared .olean codec.
if (checkers.kernelClosure.includes("fln-checker") || ["fln-kernel", "fln-env", "fln-olean"].some((d) => checkers.checkerClosure.includes(d)))
  throw new Error("The independent checker now shares code the page says it does not.");
if (!forbids("fln-kernel") || !forbids("fln-checker")) throw new Error("A checker no longer forbids unsafe code.");
if (checkers.kernelDeps.some((d) => !d.startsWith("fln-")) || checkers.checkerDeps.some((d) => !d.startsWith("fln-")))
  throw new Error("A checker now depends on a crate from outside the workspace.");
