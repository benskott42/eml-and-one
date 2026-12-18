/**
 * Local release gate. Runs the checks CI runs, in order, and stops at the first failure.
 *
 *   npm run release:gate
 *   npm run release:gate -- --skip-build      (skip `next build`)
 *   npm run release:gate -- --jobs 2          (parallel shards, default 3)
 *   npm run release:gate -- --only lean,build (just those stages: tsc, eslint, check, golden, near-cut, tripwires, lean, build)
 *
 * Stages: tsc, eslint, 6 check shards, 4 + 4 golden shards (typed, --wire),
 * near-cut fixture, fact tripwires (reported, never fatal), Lean (only when
 * `lake` is on PATH), next build. No dependencies beyond node, the repo's own
 * node_modules, and python3 with mpmath for the near-cut oracle.
 * RELEASE_GATE_NEXT_ARGS adds arguments to `next build` (a worktree whose node_modules is a junction needs
 * `--webpack`: Turbopack rejects a root outside the workspace). Full logs go to a temp directory named in the summary.
 */
import { spawn, spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { delimiter, join, resolve } from "node:path";

const ROOT = resolve(import.meta.dirname, "..");
const NODE = process.execPath;
const TSX = join(ROOT, "node_modules", "tsx", "dist", "cli.mjs");
const TSC = join(ROOT, "node_modules", "typescript", "bin", "tsc");
const ESLINT = join(ROOT, "node_modules", "eslint", "bin", "eslint.js");
const NEXT = join(ROOT, "node_modules", "next", "dist", "bin", "next");

const argv = process.argv.slice(2);
const skipBuild = argv.includes("--skip-build");
const jobsAt = argv.indexOf("--jobs");
const JOBS = jobsAt >= 0 ? Math.max(1, Number(argv[jobsAt + 1]) || 3) : 3;

const onlyAt = argv.indexOf("--only");
const only = onlyAt >= 0 ? String(argv[onlyAt + 1] ?? "").split(",") : null;
const want = (key) => only === null || only.includes(key);

const logDir = mkdtempSync(join(tmpdir(), "eml-release-gate-"));
mkdirSync(logDir, { recursive: true });

/** A command is { cmd, args, env?, cwd? }. A step is { name, cmds: [command, ...], informational? }. */
const tsx = (file, args = [], env = {}) => ({ cmd: NODE, args: [TSX, file, ...args], env });

function onPath(exe) {
  const exts = process.platform === "win32" ? ["", ".exe", ".cmd", ".bat"] : [""];
  for (const dir of (process.env.PATH ?? "").split(delimiter)) {
    if (!dir) continue;
    for (const ext of exts) if (existsSync(join(dir, exe + ext))) return true;
  }
  return false;
}

function pythonExe() {
  for (const exe of ["python3", "python"]) {
    const r = spawnSync(exe, ["-c", "import mpmath"], { stdio: "ignore" });
    if (r.status === 0) return exe;
  }
  return null;
}

/** Run one command, capture all output to a log, resolve { code, log, ms }. */
function run(label, c) {
  const log = join(logDir, `${label.replace(/[^A-Za-z0-9._-]+/g, "_")}.log`);
  const started = Date.now();
  return new Promise((done) => {
    const chunks = [];
    const child = spawn(c.cmd, c.args, {
      cwd: c.cwd ?? ROOT,
      env: { ...process.env, ...(c.env ?? {}) },
      stdio: ["ignore", "pipe", "pipe"],
    });
    child.stdout.on("data", (d) => chunks.push(d));
    child.stderr.on("data", (d) => chunks.push(d));
    child.on("error", (err) => {
      chunks.push(Buffer.from(`spawn error: ${err.message}\n`));
      finish(127);
    });
    child.on("close", (code) => finish(code ?? 1));
    let finished = false;
    function finish(code) {
      if (finished) return;
      finished = true;
      const text = Buffer.concat(chunks).toString("utf8");
      writeFileSync(log, text);
      done({ code, log, text, ms: Date.now() - started });
    }
  });
}

const secs = (ms) => `${(ms / 1000).toFixed(1)}s`;
const tail = (text, n = 40) => text.trimEnd().split(/\r?\n/).slice(-n).join("\n");

const results = [];

function fail(name, r) {
  console.log(`\nFAIL  ${name}  (exit ${r.code}, ${secs(r.ms)})`);
  console.log(`--- last lines of ${r.log} ---`);
  console.log(tail(r.text));
  console.log("---");
  summary(name);
  process.exit(1);
}

function summary(stoppedAt) {
  console.log("\n==== release gate summary ====");
  for (const r of results) console.log(`${r.status.padEnd(8)} ${r.name}${r.note ? `  ${r.note}` : ""}`);
  if (stoppedAt) console.log(`STOPPED at the first failure: ${stoppedAt}`);
  else if (results.every((r) => r.status !== "FAIL")) console.log("GATE PASSED (informational and skipped stages are listed above).");
  console.log(`logs: ${logDir}`);
}

async function stepSerial(name, cmds, opts = {}) {
  process.stdout.write(`... ${name}\n`);
  const started = Date.now();
  let last = null;
  for (const [i, c] of cmds.entries()) {
    last = await run(cmds.length > 1 ? `${name}-${i + 1}` : name, c);
    if (last.code !== 0) {
      if (opts.informational) {
        results.push({ name, status: "DIFF", note: `exit ${last.code}, ${secs(Date.now() - started)}, log ${last.log}` });
        console.log(`    ${name}: exit ${last.code} (informational, not a gate failure); log ${last.log}`);
        return;
      }
      results.push({ name, status: "FAIL" });
      fail(name, last);
    }
  }
  results.push({ name, status: "PASS", note: secs(Date.now() - started) });
  console.log(`    ok ${secs(Date.now() - started)}`);
}

/** Run labelled commands with at most JOBS at once; wait for all, then fail on the first failing label in order. */
async function stepParallel(group, items) {
  process.stdout.write(`... ${group} (${items.length} runs, up to ${JOBS} at once)\n`);
  const outcomes = new Array(items.length);
  let next = 0;
  async function worker() {
    for (;;) {
      const i = next++;
      if (i >= items.length) return;
      outcomes[i] = await run(`${group}-${items[i].label}`, items[i].cmd);
      console.log(`    ${group} ${items[i].label}: ${outcomes[i].code === 0 ? "ok" : "FAIL"} ${secs(outcomes[i].ms)}`);
    }
  }
  const started = Date.now();
  await Promise.all(Array.from({ length: Math.min(JOBS, items.length) }, worker));
  for (let i = 0; i < items.length; i++) {
    if (outcomes[i].code !== 0) {
      results.push({ name: `${group} ${items[i].label}`, status: "FAIL" });
      fail(`${group} ${items[i].label}`, outcomes[i]);
    }
  }
  results.push({ name: group, status: "PASS", note: secs(Date.now() - started) });
}

async function main() {
  console.log(`release gate in ${ROOT}\nlogs: ${logDir}\n`);
  for (const f of [TSX, TSC, ESLINT]) {
    if (!existsSync(f)) {
      console.log(`missing ${f}; run npm ci first`);
      process.exit(2);
    }
  }

  if (want("tsc")) await stepSerial("tsc", [{ cmd: NODE, args: [TSC, "--noEmit", "-p", "tsconfig.json"] }]);
  if (want("eslint")) await stepSerial("eslint", [{ cmd: NODE, args: [ESLINT, "--max-warnings", "0", "lib", "components", "scripts"] }]);

  if (want("check")) {
    await stepParallel(
      "check",
      [0, 1, 2, 3, 4, 5].map((k) => ({
        label: `shard ${k}/6`,
        cmd: tsx("lib/eml/check.ts", [], { EML_SHARD: `${k}/6` }),
      })),
    );
  }

  if (want("golden")) {
    for (const mode of ["", "--wire"]) {
      await stepParallel(
        mode ? "golden --wire" : "golden typed",
        [0, 1, 2, 3].map((k) => ({
          label: `shard ${k}/4`,
          cmd: tsx("lib/eml/golden/harness.ts", mode ? [mode] : [], { GOLDEN_SHARD: `${k}/4` }),
        })),
      );
    }
  }

  // Near-cut: the same four commands as .github/workflows/near-cut.yml, all of which must pass.
  const py = want("near-cut") ? pythonExe() : "unused";
  if (!py) {
    results.push({ name: "near-cut", status: "FAIL", note: "python3 with mpmath not found" });
    console.log("FAIL  near-cut: python3 with mpmath (pip install mpmath==1.3.0) is required");
    summary("near-cut");
    process.exit(1);
  }
  const nearCutJson = join(logDir, "near-cut.json");
  if (want("near-cut")) {
    await stepSerial("near-cut", [
      { cmd: py, args: ["tools/fuzz/near-cut-oracle.py", "--self-test"], env: { PYTHONIOENCODING: "utf-8" } },
      tsx("tools/fuzz/near-cut-fixture.ts"),
      tsx("tools/fuzz/near-cut.ts", ["--json", nearCutJson]),
      { cmd: py, args: ["tools/fuzz/near-cut-oracle.py", nearCutJson], env: { PYTHONIOENCODING: "utf-8" } },
    ]);
  }

  // Fact tripwires: the named strip, as in fact-tripwires.yml (EML_KEY_CHECK=1). Results can differ by
  // machine, so a non-zero exit is reported, not fatal. The long obligations pass is not run here.
  if (want("tripwires")) {
    await stepSerial("fact-tripwires (informational)", [tsx("tools/fuzz/strip-facts.ts", [], { EML_KEY_CHECK: "1" })], { informational: true });
  }

  const lean = join(ROOT, "formal", "lean");
  const mathlibBuilt = existsSync(join(lean, ".lake", "packages", "mathlib", ".lake", "build", "lib", "lean", "Mathlib.olean"));
  if (!want("lean")) {
    // not selected
  } else if (!onPath("lake")) {
    results.push({ name: "lean", status: "SKIPPED", note: "lake not on PATH" });
    console.log("... lean: SKIPPED (lake not on PATH)");
  } else if (!mathlibBuilt) {
    // Without the Mathlib cache, `lake build` compiles Mathlib from source (hours). CI runs `lake exe cache get` first.
    results.push({ name: "lean", status: "SKIPPED", note: "Mathlib not built; run `lake exe cache get` in formal/lean first" });
    console.log("... lean: SKIPPED (Mathlib not built; run `lake exe cache get` in formal/lean, then rerun with --only lean)");
  } else {    await stepSerial("lean", [
      { cmd: "lake", args: ["build"], cwd: lean },
      { cmd: "lake", args: ["env", "lean", "AxiomCheck.lean"], cwd: lean },
      tsx("scripts/lean-bridge-check.ts"),
    ]);
  }

  if (!want("build")) {
    // not selected
  } else if (skipBuild) {
    results.push({ name: "next build", status: "SKIPPED", note: "--skip-build" });
  } else {
    await stepSerial("next build", [{ cmd: NODE, args: [NEXT, "build", ...(process.env.RELEASE_GATE_NEXT_ARGS ?? "").split(/\s+/).filter(Boolean)], env: { PAGES_BASE_PATH: "/eml-and-one" } }]);
  }

  summary(null);
}

main().catch((err) => {
  console.error(err);
  process.exit(2);
});
