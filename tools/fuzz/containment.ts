/**
 * Random-precision ball-containment property fuzzer: evaluates deterministic
 * random expression sets via `engineEnclose` at random precisions
 * P in [40, 60, 80, 120, 180, 240, 320, 480] and words in [true, false],
 * writing full-precision candidate rectangles `{ re: { v, r, exact }, im: { v, r, exact } }`
 * for verification against 2,500-digit mpmath (`tools/fuzz/containment-oracle.py`).
 *
 * Usage:
 *   npx tsx tools/fuzz/containment.ts [--count 500] [--seed 201] [--max-nodes 80000] [--json containment.json]
 */
import { readFileSync, writeFileSync } from "node:fs";
import { dirname } from "node:path";
import { fileURLToPath } from "node:url";
import type Decimal from "decimal.js";
import { engineEnclose, type BallCompOut } from "../../lib/eml/ball-engine";
import { KeyCheckTripwire, syncKeyCheck } from "../../lib/eml/key-check";
import { structuralRefusal } from "../../lib/eml/ball-report";
import { compileExpression } from "../../lib/eml/parse";
import { FILED_ON, filedGap } from "./filed-exact";
import { generateFuzzCases } from "./generate";

const PRECISIONS = [40, 60, 80, 120, 180, 240, 320, 480] as const;

type CompJson = {
  v: string;
  r: string;
  exact: boolean;
};

type BallJson = {
  re: CompJson;
  im: CompJson;
};

type ContainmentRow = {
  category: string;
  source: string;
  P: number;
  words: boolean;
  ok: boolean;
  finite?: boolean;
  reason?: string;
  balls?: BallJson[];
};

function mulberry32(seed: number): () => number {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function parseFlags(argv: string[]) {
  let count = 500;
  let seed = 1;
  let maxNodes = 80_000;
  let timeoutMs = 10_000;
  let jsonOut = "";
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--count" && argv[i + 1]) count = Number(argv[++i]);
    else if (arg === "--seed" && argv[i + 1]) seed = Number(argv[++i]);
    else if (arg === "--max-nodes" && argv[i + 1]) maxNodes = Number(argv[++i]);
    else if (arg === "--timeout-ms" && argv[i + 1]) timeoutMs = Number(argv[++i]);
    else if (arg === "--json" && argv[i + 1]) jsonOut = argv[++i] ?? "";
  }
  return { count, seed, maxNodes, timeoutMs, jsonOut };
}

function decimalString(d: Decimal): string {
  if (d.isZero() && d.isNeg()) return "-0";
  return d.toString();
}

function compJson(c: BallCompOut): CompJson {
  return {
    v: decimalString(c.v),
    r: decimalString(c.r),
    exact: c.exact,
  };
}

const { count, seed, maxNodes, timeoutMs, jsonOut } = parseFlags(process.argv.slice(2));
// The key-check tripwire is on for fuzz and off for production. An explicit
// EML_KEY_CHECK=0 leaves it off.
if (process.env.EML_KEY_CHECK === undefined) process.env.EML_KEY_CHECK = "1";
syncKeyCheck();
const cases = generateFuzzCases(count, seed);
const rand = mulberry32((seed ^ 0x9e3779b9) >>> 0);
const rows: ContainmentRow[] = [];

let finite = 0;
let nonfinite = 0;
let refused = 0;
let structural = 0;
let errors = 0;

const t0 = performance.now();

const keyHits: { fixtureId: string; source: string; observed: string }[] = [];
cases.forEach((item, i) => {
  const P = PRECISIONS[Math.floor(rand() * PRECISIONS.length)] as number;
  const words = rand() < 0.5;
  try {
    const node = compileExpression(item.source, {});
    const refusal = structuralRefusal(node);
    if (refusal !== null) {
      structural += 1;
      rows.push({
        category: item.category,
        source: item.source,
        P,
        words,
        ok: false,
        reason: `structural:${refusal}`,
      });
      return;
    }

    const enc = engineEnclose(node, {}, P, {
      words,
      maxNodes,
      deadline: performance.now() + timeoutMs,
    });

    if (!enc.ok) {
      refused += 1;
      rows.push({
        category: item.category,
        source: item.source,
        P,
        words,
        ok: false,
        reason: enc.reason,
      });
      return;
    }

    const allFinite =
      enc.balls.length > 0 &&
      enc.balls.every(
        (b) => b.re.v.isFinite() && b.re.r.isFinite() && b.im.v.isFinite() && b.im.r.isFinite(),
      );

    if (!allFinite) {
      nonfinite += 1;
      rows.push({
        category: item.category,
        source: item.source,
        P,
        words,
        ok: true,
        finite: false,
      });
      return;
    }

    finite += 1;
    rows.push({
      category: item.category,
      source: item.source,
      P,
      words,
      ok: true,
      finite: true,
      balls: enc.balls.map((b) => ({
        re: compJson(b.re),
        im: compJson(b.im),
      })),
    });
  } catch (err) {
    if (err instanceof KeyCheckTripwire) {
      const fixtureId = `containment-${i}`;
      keyHits.push({ fixtureId, source: item.source, observed: err.message });
      console.error(`KEY CHECK ${fixtureId} ${item.source}: ${err.message}`);
    } else errors += 1;
    rows.push({
      category: item.category,
      source: item.source,
      P,
      words,
      ok: false,
      reason: err instanceof Error ? err.message : String(err),
    });
  }
});

const elapsedMs = Math.round(performance.now() - t0);
console.log(
  `containment seed=${seed} count=${cases.length} (${elapsedMs}ms): finite=${finite} nonfinite=${nonfinite} refused=${refused} structural=${structural} errors=${errors} keyChecks=${keyHits.length}`,
);

if (jsonOut) {
  writeFileSync(
    jsonOut,
    `${JSON.stringify({ seed, count: cases.length, elapsedMs, finite, nonfinite, refused, structural, errors, rows }, null, 2)}\n`,
    "utf8",
  );
}

const keyFiled = JSON.parse(readFileSync(`${dirname(fileURLToPath(import.meta.url))}/fixtures/key-check-filed.json`, "utf8")) as {
  measuredOn: string;
  containment: { fixtureId: string }[];
};
if (keyFiled.measuredOn !== FILED_ON) {
  console.error(`FAIL key check filed list names a different main ${keyFiled.measuredOn}`);
  process.exit(2);
}
const gap = filedGap(
  keyHits.map((hit) => hit.fixtureId),
  keyFiled.containment.map((row) => row.fixtureId),
);
for (const id of gap.unlisted) console.error(`FAIL key check unlisted ${id}`);
for (const id of gap.stale) console.error(`FAIL key check stale ${id}`);
process.exit(errors > 0 || gap.unlisted.length > 0 || gap.stale.length > 0 ? 1 : 0);
