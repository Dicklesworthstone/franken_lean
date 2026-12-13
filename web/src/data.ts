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

/** Many files' exact bytes from `rev` through one `git cat-file --batch`. A path missing from the commit throws. */
export function blobsAt(paths: string[]): Map<string, Uint8Array> {
  const run = Bun.spawnSync(["git", "-C", repoRoot, "cat-file", "--batch"], {
    stdin: new TextEncoder().encode(paths.map((p) => `${rev}:${p}\n`).join("")),
    stdout: "pipe",
    stderr: "pipe",
  });
  if (run.exitCode !== 0) throw new Error(`git cat-file failed: ${run.stderr.toString()}`);
  const bytes = run.stdout;
  const decoder = new TextDecoder();
  const files = new Map<string, Uint8Array>();
  let at = 0;
  for (const path of paths) {
    const eol = bytes.indexOf(10, at);
    const header = decoder.decode(bytes.subarray(at, eol));
    const size = Number(header.match(/^[0-9a-f]+ blob (\d+)$/)?.[1] ?? Number.NaN);
    if (!Number.isFinite(size)) throw new Error(`The site cannot be built: ${path} is not a file at ${rev} (${header}).`);
    files.set(path, bytes.subarray(eol + 1, eol + 1 + size));
    at = eol + 1 + size + 1;
  }
  return files;
}
function readMany(paths: string[]): Map<string, string> {
  const decoder = new TextDecoder();
  return new Map([...blobsAt(paths)].map(([path, bytes]) => [path, decoder.decode(bytes)]));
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
  stdlibReceipt: `${EVIDENCE}/stdlib_frontier/v4.36.0.receipt.json`,
  stdlibRows: `${EVIDENCE}/stdlib_frontier/v4.36.0.json`,
  matrix: `${EVIDENCE}/corpus_thread_matrix/v4.36.0.jsonl`,
  t2: `${EVIDENCE}/t2_differential/ledger.tsv`,
  unsafe: "ci/UNSAFE_LEDGER.txt",
  registry: "ci/SUBSYSTEM_REGISTRY.txt",
  lock: "SUITE.lock",
  epochs: "crates/fln-olean/src/pin.rs",
  status: "IMPLEMENTATION_STATUS.md",
  mcpTest: "crates/fln-cli/tests/cache_replay_mcp_e2e.rs",
  landmarks: "web/evidence/landmarks.json",
  pg1: `${EVIDENCE}/pg1_baseline/v4.36.0.json`,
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
  identity: { reference: { tag: string } };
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
/** Init.Prelude's accepted declarations in the stdlib run; it imports nothing, so this is its whole check. */
export const preludeDeclarations = need(
  stdlibRows.find((r) => r.module === "Init.Prelude" && r.verdict === "accepted")?.declarations,
  "the accepted Init.Prelude row",
);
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
        pin: string;
        unmatrixed_modules: number;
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
const t2Text = read(paths.t2);
const t2Rows = t2Text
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
  /** When the ledger last changed at `rev`. */
  date: git("log", "-1", "--format=%cs", rev, "--", paths.t2),
  /** The Lean release the ledger's runs compared against, from its own header. */
  pin: need(t2Text.match(/^# pin_tag=(v\S+)$/m)?.[1], "the T2 ledger's pin"),
};
if (!t2.date) throw new Error("The T2 ledger has no history at this commit.");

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

/* ---------- Lean's parallel checker on the standard library ---------- */
const pg1 = json<{ reference_baselines: { leanchecker_full_stdlib_parallel_tripartite: { command: string; peak_rss_kib: number } } }>(paths.pg1);
const parallelRun = pg1.reference_baselines.leanchecker_full_stdlib_parallel_tripartite;
// The page says this is leanchecker's parallel mode (no --fresh) over the whole standard library.
if (!/ leanchecker Init Std Lean$/.test(parallelRun.command)) throw new Error(`${paths.pg1}: the parallel leanchecker baseline is no longer the whole-stdlib run.`);
/** Peak memory of `leanchecker Init Std Lean` (parallel mode), in GiB. */
export const parallelStockPeakGiB = need(parallelRun.peak_rss_kib, "the parallel leanchecker peak memory") / 1024 ** 2;

/* ---------- Pins ---------- */
const lock = read(paths.lock);
export const pin = {
  reference: need(lock.match(/^reference \S+ tag=(\S+)/m)?.[1], "the Reference pin"),
  corpus: need(lock.match(/^corpus \S+ tag=(\S+)/m)?.[1], "the Corpus pin"),
  rust: need(lock.match(/^rust-nightly (\S+)/m)?.[1], "the Rust pin"),
};
// The evidence files are keyed by pin; the pages label them with SUITE.lock's. A pin bump must move both.
const pinned = [paths.stdlibReceipt, paths.stdlibRows, paths.matrix, paths.pg1];
if (stdlibReceipt.identity.reference.tag !== pin.reference || matrixRuns.some((r) => r.pin !== pin.reference) || pinned.some((p) => !p.includes(`/${pin.reference}.`)))
  throw new Error(`The stdlib evidence, thread matrix or PG-1 baseline was recorded at another pin than SUITE.lock's ${pin.reference}.`);
// "The run over Lean's standard library", "in each of N recorded runs": every run covers every
// module, at the same widths and over the same units, or the sentence names only the last one.
if (matrixRuns.some((r) => r.unmatrixed_modules !== 0 || r.modules !== stdlib.modules))
  throw new Error("A thread-matrix run does not cover the whole standard library.");
if (matrixRuns.some((r) => r.widths.join() !== lastRun.widths.join() || r.units_compared !== lastRun.units_compared))
  throw new Error("The thread-matrix runs differ in widths or units compared; the determinism sentence describes only the last.");
/** Where elan installs the pinned release's compiled library. */
export const pinLib = `~/.elan/toolchains/leanprover--lean4---${pin.reference}/lib/lean`;
const epochSource = read(paths.epochs);
const recognizedTags = epochSource.slice(epochSource.indexOf("pub const RECOGNIZED_EPOCH_TAGS"));
export const epochs = [...recognizedTags.slice(0, recognizedTags.indexOf("];")).matchAll(/"(v[^"]+)"/g)].map((m) => m[1]!);
if (!epochs.includes(pin.reference))
  throw new Error(`${paths.epochs}: recognized epochs (${epochs.join(", ")}) do not include SUITE.lock pin ${pin.reference}.`);
// The pages call the last of these the latest, so they must climb.
const version = (tag: string) => need(tag.match(/^v(\d+)\.(\d+)\.(\d+)/), `a version in ${tag}`).slice(1).map(Number);
for (let i = 1; i < epochs.length; i++) {
  const [a, b] = [version(epochs[i - 1]!), version(epochs[i]!)];
  const later = a[0]! !== b[0]! ? b[0]! > a[0]! : a[1]! !== b[1]! ? b[1]! > a[1]! : b[2]! > a[2]!;
  if (!later) throw new Error(`${paths.epochs}: the recognized epochs are not in ascending order (${epochs[i - 1]} before ${epochs[i]}).`);
}

/* ---------- The code itself ---------- */
const tracked = git("ls-tree", "-r", "-z", "--name-only", rev, "--", "crates", "tools", "tribunal")
  .split("\0")
  .filter((p) => p.endsWith(".rs"));
let rustLines = 0;
let tests = 0;
const crateLines = new Map<string, number>();
for (const [path, text] of readMany(tracked)) {
  // Newline-terminated lines, plus a final line that lacks its newline.
  const lines = (text.match(/\n/g)?.length ?? 0) + (text.length > 0 && !text.endsWith("\n") ? 1 : 0);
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
const onGitHubCache = new Map<string, boolean>();
const knowsGitHub = Bun.spawnSync(["git", "-C", repoRoot, "rev-parse", "--verify", "--quiet", "refs/remotes/origin/main"], { stdout: "ignore", stderr: "ignore" }).exitCode === 0;
/**
 * Whether GitHub's main (as of the last fetch) has `path`, so a link to it there resolves; undefined
 * when this checkout has no record of GitHub's main at all.
 */
export function onGitHub(path: string): boolean | undefined {
  if (!knowsGitHub) return undefined;
  let has = onGitHubCache.get(path);
  if (has === undefined) {
    has = Bun.spawnSync(["git", "-C", repoRoot, "cat-file", "-e", `refs/remotes/origin/main:${path}`], { stdout: "ignore", stderr: "ignore" }).exitCode === 0;
    onGitHubCache.set(path, has);
  }
  return has;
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
 * ---------- The MCP tools, as the CLI's end-to-end test drives them ----------
 * A tool the test calls only as a labelled negative control (the default-off write tool, which
 * must answer "disabled") is not a working tool. A working tool may also have control calls.
 */
const mcpSource = read(paths.mcpTest);
const callMatches = [...mcpSource.matchAll(/"tools\/call","params":\{+"name":"(fln_[a-z_]+)"/g)];
const mcpCalls = callMatches.map((m, i) => {
  const lineStart = mcpSource.lastIndexOf("\n", m.index!);
  const previous = mcpSource.slice(mcpSource.lastIndexOf("\n", lineStart - 1) + 1, lineStart);
  const control = /negative control/i.test(previous) || /negative control/i.test(mcpSource.slice(lineStart, m.index!));
  // What the test asserts about this call: the source up to the next call.
  const asserts = mcpSource.slice(m.index!, callMatches[i + 1]?.index ?? mcpSource.length);
  return { tool: m[1]!, control, asserts };
});
export const cli = {
  /** The MCP tools the end-to-end test calls over stdio and expects to work, in the order it first calls them. */
  mcpTools: [...new Set(mcpCalls.filter((c) => !c.control).map((c) => c.tool))],
};
const controlOnly = [...new Set(mcpCalls.map((c) => c.tool))].filter((t) => !cli.mcpTools.includes(t));
// The page names these four tools; a tool called only as a control must still be asserted disabled.
const named = ["fln_check_source", "fln_goal_state", "fln_fork_snapshot", "fln_search_lemmas"];
const assertedDisabled = (t: string) => mcpCalls.some((c) => c.tool === t && c.control && /disabled/.test(c.asserts));
if (named.some((t) => !cli.mcpTools.includes(t)) || !controlOnly.every(assertedDisabled))
  throw new Error("The MCP end-to-end test no longer says what the site says about the agent tools.");

/* ---------- The reality checks in IMPLEMENTATION_STATUS.md ---------- */
// Each reality check measured the pin of its day, and a later check need not repeat every measurement: the
// v4.36.0 audit restates the Prelude rebuild and the kernel count in its own words, but not the parser share
// or a capsule's size. So each figure comes from the newest check that states it, with that check's date and
// pin. A heading names only a date, so a check's pin is SUITE.lock's at the commit that added the heading:
// the oldest commit that changed its occurrence count.
const statusText = read(paths.status);
const checks = [...statusText.matchAll(/^## Reality check, (\d{4}-\d{2}-\d{2})$/gm)]
  .map((h) => {
    const body = h.index! + h[0].length;
    const next = statusText.slice(body).search(/^## /m);
    return { heading: h[0], date: h[1]!, text: statusText.slice(h.index!, next < 0 ? undefined : body + next) };
  })
  .sort((a, b) => b.date.localeCompare(a.date));
if (checks.length === 0) throw new Error(`The site cannot be built: ${paths.status} holds no reality check.`);
const checkPins = new Map<string, string>();
const pinOf = (heading: string) => {
  if (!checkPins.has(heading)) {
    const added = need(
      git("log", "--reverse", "--format=%H", "-S", heading, rev, "--", paths.status).split("\n")[0] || undefined,
      `the commit that added "${heading}"`,
    );
    checkPins.set(heading, need(git("show", `${added}:SUITE.lock`).match(/^reference \S+ tag=(\S+)/m)?.[1], `the pin at "${heading}"`));
  }
  return checkPins.get(heading)!;
};
/** The newest check stating a figure in any of its known wordings, with that check's date and pin. */
const stated = (what: string, ...wordings: RegExp[]) => {
  for (const check of checks)
    for (const wording of wordings) {
      const m = check.text.match(wording);
      if (m) return { m, date: check.date, pin: pinOf(check.heading) };
    }
  throw new Error(`The site cannot be built: no reality check in ${paths.status} states ${what}.`);
};
const num = (s: string | undefined, what: string) => Number(need(s, what).replaceAll(",", ""));
const parser = stated("the parser tree count", /\*\*([\d,]+) of ([\d,]+) commands\*\* across ([\d,]+) pinned/);
const rebuild = stated(
  "the Prelude rebuild",
  /verify-rebuild` on pinned Prelude \| Exit 0, all three parts, ([\d,]+) bytes, byte identity/,
  /Rebuild reported byte identity over three parts and ([\d,]+) bytes/,
);
const kernelUse = stated("the kernel line count", /reported ([\d,]+) of ([\d,]+) kernel LOC/, /counted ([\d,]+) of ([\d,]+) kernel lines/);
const capsule = stated("a sealed capsule's size", /The ([\d,]+)-byte capsule verifies/);
/**
 * The road ahead, from the newest check that lists it: the v4.36.0 audit lists the plan's twenty product
 * promises, each with the test that would settle it; earlier checks list the plan's commitments, each with
 * its completion condition.
 */
const road = (() => {
  for (const check of checks) {
    const promises = check.text.search(/^### The twenty product promises/m);
    if (promises >= 0) {
      const part = check.text.slice(promises);
      const end = part.slice(1).search(/^### /m);
      const table = end < 0 ? part : part.slice(0, end + 1);
      const items = [...table.matchAll(/^\| (\d+) · ([^|]+) \| [^|]+ \| ([^|]+) \| [^|]+ \|$/gm)].map((m) => ({
        n: Number(m[1]),
        name: m[2]!.trim(),
        next: m[3]!.trim(),
      }));
      // A heading without rows, or a numbered row the pattern cannot read (a `|` inside a cell), is a table
      // that changed shape: stop rather than quietly show a shorter list or an older check's.
      const rows = (table.match(/^\| \d+ · /gm) ?? []).length;
      if (items.length === 0 || items.length !== rows)
        throw new Error(`The site cannot be built: the ${check.date} product promises table changed shape (${items.length} of ${rows} rows read).`);
      return { kind: "promises" as const, date: check.date, items };
    }
    const items = [...check.text.matchAll(/^\| (\d+) \| ([^|]+) \| ([^|]+) \| ([^|]+) \|$/gm)].map((m) => ({
      n: Number(m[1]),
      name: m[2]!.trim(),
      next: m[4]!.trim(),
    }));
    const rows = (check.text.match(/^\| \d+ \| /gm) ?? []).length;
    if (items.length !== rows)
      throw new Error(`The site cannot be built: the ${check.date} commitment table changed shape (${items.length} of ${rows} rows read).`);
    if (items.length > 0) return { kind: "commitments" as const, date: check.date, items };
  }
  throw new Error(`The site cannot be built: no reality check in ${paths.status} lists the road ahead.`);
})();
export const reality = {
  parser: {
    exact: num(parser.m[1], "parser exact"),
    total: num(parser.m[2], "parser total"),
    files: num(parser.m[3], "parser files"),
    date: parser.date,
    pin: parser.pin,
  },
  rebuild: { bytes: num(rebuild.m[1], "rebuild bytes"), date: rebuild.date, pin: rebuild.pin },
  kernel: { used: num(kernelUse.m[1], "kernel used"), budget: num(kernelUse.m[2], "kernel budget"), date: kernelUse.date },
  capsule: { bytes: num(capsule.m[1], "capsule bytes"), date: capsule.date, pin: capsule.pin },
  road,
};
if (reality.road.items.length < 10) throw new Error("The road ahead changed shape; the status page would be nearly empty.");
if (reality.kernel.budget !== kernel.budget)
  throw new Error("The status document and the CI covenant disagree on the kernel budget.");
/**
 * A figure measured at another Lean release than SUITE.lock's pin names that release; at the pin it
 * says nothing. `short` fits a one-line fact, `sentence` follows a full sentence.
 */
export const atPin = (tag: string, form: "short" | "sentence") =>
  tag === pin.reference
    ? ""
    : form === "short"
      ? ` (Lean\u00a0${tag})`
      : ` Measured at Lean\u00a0${tag}; the pin is now ${pin.reference}.`;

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
        solutionModule: string;
        /** The published statement file the theorems were matched against; null when none was supplied. */
        challengeModule: string | null;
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
/** The landmark runs exactly as recorded at `rev`, for anything that quotes a run verbatim. */
export const landmarkRuns = landmarkFile.targets as unknown as { id: string; frankenlean: { result: Record<string, unknown>; time: Record<string, string> } }[];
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
    // The page says only Lean's standard three were permitted, and that leanchecker checked the same module.
    [...r.permittedAxioms].sort().join() === "Classical.choice,Quot.sound,propext" &&
    r.usedAxioms.every((a) => r.permittedAxioms.includes(a)) &&
    (t.leanchecker.time["Command being timed"] ?? "").endsWith(` --fresh ${r.solutionModule}`);
  if (!ok) throw new Error(`${paths.landmarks}: ${t.id} no longer records a verified, dual-checked run that matches leanchecker.`);
  const fln = wall(t.frankenlean.time[WALL], `${t.id} FrankenLean wall time`);
  const stock = wall(t.leanchecker.time[WALL], `${t.id} leanchecker wall time`);
  /** CPU-seconds from GNU time's share of one CPU over the wall clock. */
  const cpu = (time: Record<string, string>, what: string) =>
    (Number(need(time["Percent of CPU this job got"]?.match(/^(\d+)%$/)?.[1], `${t.id} ${what} CPU share`)) / 100) * wall(time[WALL], what);
  const rssKiB = (time: Record<string, string>, what: string) => Number(need(time["Maximum resident set size (kbytes)"], `${t.id} ${what} peak memory`));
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
    /** Whether the theorems were matched against a published statement file. */
    challenged: r.challengeModule !== null,
    root: r.resultLogicalRoot,
    flnCpu: cpu(t.frankenlean.time, "FrankenLean"),
    stockCpu: cpu(t.leanchecker.time, "leanchecker"),
    flnPeakKiB: rssKiB(t.frankenlean.time, "FrankenLean"),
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
  /** The landmark count as prose spells it: "six". */
  targetsWord: need(["two", "three", "four", "five", "six", "seven", "eight", "nine", "ten"][landmarks.length - 2], "the landmark count in words"),
  stock: totalStock,
  fln: totalFln,
  speedup: totalStock / totalFln,
  min: Math.min(...landmarks.map((l) => l.speedup)),
  max: Math.max(...landmarks.map((l) => l.speedup)),
  declarations: landmarks.reduce((s, l) => s + l.declarations, 0),
  bytes: landmarks.reduce((s, l) => s + l.bytes, 0),
  theorems: landmarks.reduce((s, l) => s + l.theorems.length, 0),
  /** Theorems matched against a statement file their authors published. */
  matched: landmarks.reduce((s, l) => s + (l.challenged ? l.theorems.length : 0), 0),
  /** Total CPU time over total CPU time: FrankenLean spends more CPU to finish sooner. */
  cpuRatio: landmarks.reduce((s, l) => s + l.flnCpu, 0) / landmarks.reduce((s, l) => s + l.stockCpu, 0),
  /** FrankenLean's largest peak resident memory across the runs, in GiB. */
  flnPeakGiB: Math.max(...landmarks.map((l) => l.flnPeakKiB)) / 1024 ** 2,
  recorded: landmarkFile.recorded,
  host: landmarkFile.host,
  method: landmarkFile.method,
};
/** "six" → "Six". */
export const capital = (s: string) => s.charAt(0).toUpperCase() + s.slice(1);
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
  // A header with trailing space, a comment or CRLF still counts; a table the reader cannot find
  // while the text names one is refused rather than read as "no dependencies".
  const text = manifest.replace(/\r\n/g, "\n");
  const header = /^\[dependencies\][ \t]*(?:#.*)?$/m.exec(text);
  if (!header) {
    if (/\[dependencies\]/.test(text)) throw new Error(`crates/${crate}/Cargo.toml has a [dependencies] table this reader cannot find.`);
    return [];
  }
  const body = text.slice(header.index + header[0].length + 1);
  const end = body.search(/^\[/m);
  const block = end < 0 ? body : body.slice(0, end);
  return [...block.matchAll(/^([a-z0-9_-]+)(?:\.[a-z-]+)?\s*=/gm)].map((m) => m[1]!);
};
const forbids = (crate: string) => /^#!\[forbid\(unsafe_code\)\]/m.test(read(`crates/${crate}/src/lib.rs`));
const kernelDeps = deps("fln-kernel");
const checkerDeps = deps("fln-checker");
// Both checkers build on fln-core; an empty list means the reader failed, not that they have none.
if (!kernelDeps.length || !checkerDeps.length) throw new Error("A checker's [dependencies] read as empty; the guards below would pass vacuously.");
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
