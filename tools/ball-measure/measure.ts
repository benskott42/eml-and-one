/**
 * Ball-only measurement. For each expression, run
 *   (a) today's engine: exactReport(compileExpression(src, {}))
 *   (b) a ball-only decision: ballEnclose at 120, 240, 480 digits, stopping as
 *       soon as the balls decide the value (the same decision exact.ts uses as a
 *       tie-breaker, `provedByBalls`, copied below because it is not exported),
 *       refusing otherwise.
 * No heuristic is added on the ball side: no snap, no dust scrub, no re-read.
 *
 * Usage:
 *   npx tsx tools/ball-measure/measure.ts --corpus golden|open|fuzz [--seeds 1,2] [--count 750] [--shard k/n]
 *     [--ball as-is|pure|engine] [--no-today] --json out.json
 * Then:
 *   python tools/ball-measure/compare.py out.json [more.json ...]
 */
import { writeFileSync } from "node:fs";
import path from "node:path";
import Decimal from "decimal.js";
import { ballEnclose as ballEncloseAsIs, type BallCompOut, type BallOut } from "../../lib/eml/exact-ball";
import { pureBallEnclose } from "./pure";
import { exactReport, formatExact, reportText } from "../../lib/eml/exact";
import { ballExactReport } from "../../lib/eml/ball-report";
import { compileExpression } from "../../lib/eml/parse";
import { fuzzCases, goldenCases, openCases, type Case } from "./corpus";

const ROOT = path.resolve(__dirname, "../..");
const LADDER = [120, 240, 480];
/** Digits the screen shows. A ball that proves fewer keeps doubling; at the cap it is "short". */
const SCREEN_DIGITS = 12;
const MAX_NODES = 80_000;
const DEADLINE_MS = 15_000;

function flags(argv: string[]) {
  const out = { corpus: "golden", seeds: [1, 2, 3, 4], count: 750, json: "", limit: 0, shard: [0, 1], ball: "as-is", today: true };
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    const v = argv[i + 1];
    if (a === "--no-today") {
      out.today = false;
      continue;
    }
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

// ---- provedByBalls, copied from lib/eml/exact.ts (provedComponent / provedByBalls). ----
// The only change: the digit cap is the enclosure precision P, not the module's D.precision.
type Proved = { text: string; negZero: boolean; digits: number };
function provedComponent(part: BallCompOut, P: number): Proved | null {
  if (part.v.isNaN()) return null;
  if (!part.v.isFinite()) {
    if (!part.exact) return null;
    return { text: part.v.isNeg() ? "-Infinity" : "Infinity", negZero: false, digits: P };
  }
  if (part.v.isZero()) {
    if (!part.exact && !part.r.isZero()) return null;
    return { text: "0", negZero: part.v.isNeg(), digits: P };
  }
  let digits = P;
  if (!part.exact && !part.r.isZero()) {
    if (!part.r.isFinite() || part.r.gte(part.v.abs())) return null;
    const decades = part.v.abs().div(part.r).ln().div(Math.LN10);
    if (decades.isFinite() && decades.lt(1)) return null;
    digits = decades.isFinite() ? Math.min(P, Math.floor(decades.toNumber())) : P;
  }
  return { text: part.v.toSignificantDigits(digits).toString(), negZero: false, digits };
}
function provedByBalls(balls: BallOut[], P: number): { re: Proved; im: Proved; digits: number } | "loose" | null {
  if (balls.length === 0) return null;
  const parts = balls.map((b) => {
    const re = provedComponent(b.re, P);
    const im = provedComponent(b.im, P);
    return re && im ? { re, im } : null;
  });
  if (parts.some((p) => p === null)) return "loose";
  const first = parts[0]!;
  if (parts.some((p) => !p || p.re.text !== first.re.text || p.im.text !== first.im.text || p.re.negZero !== first.re.negZero || p.im.negZero !== first.im.negZero)) return null;
  return { re: first.re, im: first.im, digits: Math.min(first.re.digits, first.im.digits) };
}
// ---- end copy ----

const proved2D = (p: Proved) => (p.text === "Infinity" ? new Decimal(Infinity) : p.text === "-Infinity" ? new Decimal(-Infinity) : p.text === "0" ? new Decimal(p.negZero ? -0 : 0) : new Decimal(p.text));

/** What one part of a ball shows, for the per-part (F3) reading of a refusal. */
function partClass(c: BallCompOut, P: number): string {
  if (c.v.isNaN()) return "nan";
  if (c.exact) return c.v.isFinite() ? (c.v.isZero() ? "exact0" : "exact") : "exact-inf";
  if (!c.v.isFinite() || !c.r.isFinite()) return "overflow";
  if (c.r.isZero()) return c.v.isZero() ? "point0" : "point";
  if (c.r.lt(c.v.abs())) {
    const p = provedComponent(c, P);
    return p ? `digits:${p.digits}` : "digits:0";
  }
  // The interval contains 0: the absolute bound |part| < 10^(-N).
  const bound = c.v.abs().add(c.r);
  const n = bound.isZero() ? P : Math.floor(-bound.log(10).toNumber());
  return `contains0:${n}`;
}

const s = (d: Decimal, digits = 520) => (d.isFinite() && !d.isZero() ? d.toSignificantDigits(digits).toString() : d.isZero() ? (d.isNeg() ? "-0" : "0") : d.toString());
const compOut = (c: BallCompOut) => ({ v: s(c.v), r: s(c.r, 25), exact: c.exact });

function runBall(src: string) {
  const t0 = performance.now();
  const deadline = t0 + DEADLINE_MS;
  let last: { P: number; reason?: string; balls?: BallOut[]; proved?: ReturnType<typeof provedByBalls> } = { P: 0 };
  let node;
  try {
    node = compileExpression(src, {});
  } catch (err) {
    return { status: "error" as const, reason: String(err instanceof Error ? err.message : err).slice(0, 120), ms: performance.now() - t0 };
  }
  const tc = performance.now();
  for (const P of LADDER) {
    let enc;
    try {
      enc = ballEnclose(node, {}, P, { maxNodes: MAX_NODES, deadline });
    } catch (err) {
      last = { P, reason: `throw:${String(err instanceof Error ? err.name + ":" + err.message : err).slice(0, 80)}` };
      if (performance.now() > deadline) break;
      continue;
    }
    if (!enc.ok) {
      last = { P, reason: enc.reason };
      continue;
    }
    const proved = provedByBalls(enc.balls, P);
    last = { P, balls: enc.balls, proved };
    if (proved === null) break; // candidates prove different values: decided, refuse
    if (proved === "loose") continue;
    const exactish = proved.re.digits >= P && proved.im.digits >= P;
    if (proved.digits >= SCREEN_DIGITS || exactish) break;
  }
  const ms = performance.now() - tc;
  const balls = last.balls?.map((b) => ({ re: compOut(b.re), im: compOut(b.im) }));
  const parts = last.balls?.map((b) => ({ re: partClass(b.re, last.P), im: partClass(b.im, last.P) }));
  const pr = last.proved;
  if (pr && pr !== "loose") {
    const value = { re: proved2D(pr.re), im: proved2D(pr.im) };
    const anyExact = !!last.balls?.some((b) => b.re.exact || b.im.exact);
    return {
      status: pr.digits >= SCREEN_DIGITS || (pr.re.digits >= last.P && pr.im.digits >= last.P) ? ("certified" as const) : ("short" as const),
      prec: last.P,
      digits: pr.digits,
      text: formatExact(value).replace(/​/g, ""),
      re: s(value.re, 40),
      im: s(value.im, 40),
      anyExact,
      balls,
      parts,
      ms,
    };
  }
  return { status: "refused" as const, prec: last.P, reason: last.reason ?? (pr === null ? "candidates-differ" : "loose"), balls, parts, ms };
}

/** The flagged ball engine (lib/eml/ball-report.ts), as the screen would call it. */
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

function runToday(src: string) {
  let node;
  try {
    node = compileExpression(src, {});
  } catch (err) {
    return { status: "error" as const, reason: String(err instanceof Error ? err.message : err).slice(0, 120), ms: 0 };
  }
  const tc = performance.now();
  try {
    const rep = exactReport(node, {}, { maxNodes: MAX_NODES, deadline: tc + DEADLINE_MS });
    const ms = performance.now() - tc;
    if (rep.unverified) return { status: "unverified" as const, ms };
    const text = formatExact(rep.value).replace(/​/g, "");
    return {
      status: rep.singular !== null ? ("singular" as const) : ("certified" as const),
      singular: rep.singular,
      text,
      re: s(rep.value.re, 40),
      im: s(rep.value.im, 40),
      ms,
    };
  } catch (err) {
    return { status: "error" as const, reason: String(err instanceof Error ? err.name + ":" + err.message : err).slice(0, 120), ms: performance.now() - tc };
  }
}

const f = flags(process.argv.slice(2));
if (f.ball !== "as-is" && f.ball !== "pure" && f.ball !== "engine") {
  console.error(`measure.ts: unknown --ball ${f.ball} (as-is, pure, or engine)`);
  process.exit(1);
}
/** as-is: lib/eml/exact-ball.ts. pure: the same file with builder facts ignored (see pure.ts). */
const ballEnclose = f.ball === "pure" ? pureBallEnclose() : ballEncloseAsIs; // unused for --ball engine
let cases: Case[] = f.corpus === "golden" ? goldenCases(ROOT) : f.corpus === "open" ? openCases() : fuzzCases(f.count, f.seeds);
if (f.limit) cases = cases.slice(0, f.limit);
const [shardK = 0, shardN = 1] = f.shard;
cases = cases.filter((_, k) => k % shardN === shardK);
// eslint-disable-next-line @typescript-eslint/no-explicit-any
const rows: any[] = [];
const t0 = performance.now();
for (const [k, c] of cases.entries()) {
  const today = f.today ? runToday(c.source) : { status: "skipped" as const, ms: 0 };
  const ball = f.ball === "engine" ? runEngine(c.source) : runBall(c.source);
  rows.push({ ...c, today, ball });
  if ((k + 1) % 100 === 0) console.error(`${f.corpus} ${k + 1}/${cases.length} ${Math.round((performance.now() - t0) / 1000)}s`);
}
const tally = (key: "today" | "ball") => rows.reduce<Record<string, number>>((m, r) => ((m[r[key].status] = (m[r[key].status] ?? 0) + 1), m), {});
console.log(`${f.corpus}: ${rows.length} rows, today ${JSON.stringify(tally("today"))}, ball ${JSON.stringify(tally("ball"))}`);
if (f.json) writeFileSync(f.json, JSON.stringify({ corpus: f.corpus, seeds: f.seeds, ball: f.ball, rows }), "utf8");
