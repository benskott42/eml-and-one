/**
 * Ball-engine measurement over the golden, open, or fuzz corpora.
 *
 * Usage:
 *   npx tsx tools/ball-measure/measure.ts --corpus golden|open|fuzz [--seeds 1,2] [--count 750] [--shard k/n]
 *     [--ball engine] [--no-today] --json out.json
 * Then:
 *   python tools/ball-measure/compare.py out.json [more.json ...]
 */
import { writeFileSync } from "node:fs";
import path from "node:path";
import type Decimal from "decimal.js";
import { reportText } from "../../lib/eml/report";
import { ballExactReport } from "../../lib/eml/ball-report";
import { compileExpression } from "../../lib/eml/parse";
import { fuzzCases, goldenCases, openCases, type Case } from "./corpus";

const ROOT = path.resolve(__dirname, "../..");
const MAX_NODES = 80_000;
const DEADLINE_MS = 15_000;

function flags(argv: string[]) {
  const out = { corpus: "golden", seeds: [1, 2, 3, 4], count: 750, json: "", limit: 0, shard: [0, 1], ball: "engine" };
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    const v = argv[i + 1];
    if (a === "--no-today") continue;
    if (!v) continue;
    if (a === "--corpus") out.corpus = v;
    else if (a === "--seeds") out.seeds = v.split(",").map(Number);
    else if (a === "--count") out.count = Number(v);
    else if (a === "--json") out.json = v;
    else if (a === "--limit") out.limit = Number(v);
    else if (a === "--shard") out.shard = v.split("/").map(Number);
    else if (a === "--ball") out.ball = v;
    else continue;
    i += 1;
  }
  return out;
}

const s = (d: Decimal, digits = 520) => (d.isFinite() && !d.isZero() ? d.toSignificantDigits(digits).toString() : d.isZero() ? (d.isNeg() ? "-0" : "0") : d.toString());

/** The ball engine (lib/eml/ball-report.ts), as the screen calls it. */
function runEngine(src: string) {
  let node;
  try {
    node = compileExpression(src, {});
  } catch (err) {
    return { status: "error" as const, reason: String(err instanceof Error ? err.message : err).slice(0, 120), ms: 0 };
  }
  const tc = performance.now();
  try {
    const rep = ballExactReport(node, {}, { maxNodes: MAX_NODES, deadline: tc + DEADLINE_MS });
    const ms = performance.now() - tc;
    if (rep.unverified) return { status: "refused" as const, reason: rep.ballReason, ms };
    return { status: "certified" as const, text: reportText(rep), re: s(rep.value.re, 40), im: s(rep.value.im, 40), zeroBound: rep.zeroBound ?? null, singular: rep.singular, digits: rep.digits, ms };
  } catch (err) {
    return { status: "error" as const, reason: String(err instanceof Error ? err.name + ":" + err.message : err).slice(0, 120), ms: performance.now() - tc };
  }
}

const f = flags(process.argv.slice(2));
if (f.ball !== "engine") {
  console.error(`measure.ts: unknown --ball ${f.ball} (only "engine" is supported; exact-ball.ts is retired)`);
  process.exit(1);
}
let cases: Case[] = f.corpus === "golden" ? goldenCases(ROOT) : f.corpus === "open" ? openCases() : fuzzCases(f.count, f.seeds);
if (f.limit) cases = cases.slice(0, f.limit);
const [shardK = 0, shardN = 1] = f.shard;
cases = cases.filter((_, k) => k % shardN === shardK);
// eslint-disable-next-line @typescript-eslint/no-explicit-any
const rows: any[] = [];
const t0 = performance.now();
for (const [k, c] of cases.entries()) {
  const today = { status: "skipped" as const, ms: 0 };
  const ball = runEngine(c.source);
  rows.push({ ...c, today, ball });
  if ((k + 1) % 100 === 0) console.error(`${f.corpus} ${k + 1}/${cases.length} ${Math.round((performance.now() - t0) / 1000)}s`);
}
const tally = (key: "today" | "ball") => rows.reduce<Record<string, number>>((m, r) => ((m[r[key].status] = (m[r[key].status] ?? 0) + 1), m), {});
console.log(`${f.corpus}: ${rows.length} rows, today ${JSON.stringify(tally("today"))}, ball ${JSON.stringify(tally("ball"))}`);
if (f.json) writeFileSync(f.json, JSON.stringify({ corpus: f.corpus, seeds: f.seeds, ball: f.ball, rows }), "utf8");
