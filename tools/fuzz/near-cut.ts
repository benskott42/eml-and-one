/**
 * Near-cut expressions for the branch cuts built in `lib/eml/library.ts`.
 *
 * Cuts, read off the builders:
 * - `tLn`, `tSqrt`, and `tPow` (a non-integer power): the negative real axis,
 *   branch point 0. `-0` is the signed endpoint `tSqrt` and `tLn` treat apart from +0.
 * - `tLogBase`: that same axis, once on the value and once on the base.
 * - `tArcsin`, `tArccos`, `tArtanh`: (−∞, −1] and [1, ∞), branch points ±1.
 * - `tArcosh`: (−∞, 1], branch points ±1. Past −1 along the real axis is still on the cut.
 * - `tArctan`, `tArsinh`: the imaginary rays beyond ±i, branch points ±i.
 * - `tHypot`: `sqrt(z² + w²)`. With w = 0 the cut is the imaginary axis, branch point 0.
 *
 * exp, sin, cos, tan, sinh, cosh, tanh, and sigmoid are entire or have poles.
 * abs, min, and max refuse a non-real argument. Those are not sampled.
 *
 * Each point c is written two ways, for N in {50, 300, 2000} and both signs:
 *   f(c + i*((pi ± exp(-N)) - pi))
 *   f(c + ((pi ± exp(-N)) - pi))
 * The cancelled pi is what makes the tiny offset appear inside the engine.
 * c is on the cut, at each finite branch point, and just past that point.
 *
 * A bare call often returns one ball per bank, so a later check that accepts
 * any ball misses a wrong sign. Each call is also composed three ways that
 * drop the other bank on main: `f+1`, `f-1`, and `(f+sin(10^(-300)))*1`.
 * Two of those compositions are fixed seeds, the reported atanh and ln failures.
 * The point table also includes the shapes those failures use: magnitude
 * 10^300, powers `^(1/2)` and `^(1/3)`, `hypot(z, 1)`, and a real-leading
 * offset on an imaginary-axis cut.
 *
 * Precisions are the exact-mode ladder 120, 240, 480. `words` stays on, which is
 * `engineEnclose`'s default. Each source also gets one `ballExactReport` at the
 * fixture budget. The oracle fails a row only when every ball excludes the
 * truth, a certified report part excludes it, or a throw is not the named limit.
 *
 * Usage:
 *   npx tsx tools/fuzz/near-cut.ts --json near-cut.json
 */
import { writeFileSync } from "node:fs";
import type Decimal from "decimal.js";
import { engineEnclose, type BallCompOut } from "../../lib/eml/ball-engine";
import { ballExactReport, structuralRefusal } from "../../lib/eml/ball-report";
import type { ExactParts } from "../../lib/eml/exact-parts";
import { compileExpression } from "../../lib/eml/parse";
import { ENCLOSE_DEADLINE_MS, FIXTURE_DEADLINE_MS, MAX_NODES, namedLimitRefusal } from "./near-cut-limit";

const PRECISIONS = [120, 240, 480] as const;
const NS = [50, 300, 2000] as const;
const SIGNS = ["+", "-"] as const;

type Role = "on-cut" | "branch-point" | "just-past";

type CutPoint = {
  role: Role;
  expr: string;
};

type OffsetKind = "imag" | "real" | "lead";

type CutFn = {
  name: string;
  points: readonly CutPoint[];
  wrap: (arg: string) => string;
  /** Default is the imaginary offset and the same offset on the real part. `lead` is bump+c. */
  forms?: readonly OffsetKind[];
};

/** (−∞, 0]. `1` is just past the branch point, off the cut. */
const NEGATIVE_RAY: readonly CutPoint[] = [
  { role: "on-cut", expr: "-4" },
  { role: "on-cut", expr: "-2" },
  { role: "on-cut", expr: "-1" },
  { role: "on-cut", expr: "-8" },
  { role: "on-cut", expr: "-10^300" },
  { role: "on-cut", expr: "-10^(-300)" },
  { role: "branch-point", expr: "0" },
  { role: "branch-point", expr: "-0" },
  { role: "just-past", expr: "1" },
];

/** (−∞, −1] and [1, ∞). ±0.5 is just past ±1, in the gap. */
const REAL_OUTER: readonly CutPoint[] = [
  { role: "on-cut", expr: "-4" },
  { role: "on-cut", expr: "-2" },
  { role: "on-cut", expr: "2" },
  { role: "on-cut", expr: "4" },
  { role: "on-cut", expr: "10^300" },
  { role: "on-cut", expr: "-10^300" },
  { role: "branch-point", expr: "-1" },
  { role: "branch-point", expr: "1" },
  { role: "just-past", expr: "-0.5" },
  { role: "just-past", expr: "0.5" },
];

/** (−∞, 1]. `2` is just past 1. −0.5 is still on the cut. */
const ACOSH_CUT: readonly CutPoint[] = [
  { role: "on-cut", expr: "-4" },
  { role: "on-cut", expr: "-2" },
  { role: "on-cut", expr: "-10^300" },
  { role: "on-cut", expr: "-0.5" },
  { role: "on-cut", expr: "0" },
  { role: "on-cut", expr: "0.5" },
  { role: "branch-point", expr: "-1" },
  { role: "branch-point", expr: "1" },
  { role: "just-past", expr: "2" },
];

/** Imaginary rays i(−∞, −1] and i[1, ∞). ±0.5 i is just past ±i. */
const IMAG_OUTER: readonly CutPoint[] = [
  { role: "on-cut", expr: "-4*i" },
  { role: "on-cut", expr: "-2*i" },
  { role: "on-cut", expr: "2*i" },
  { role: "on-cut", expr: "4*i" },
  { role: "on-cut", expr: "i*2" },
  { role: "on-cut", expr: "i*(-2)" },
  { role: "on-cut", expr: "i*10^300" },
  { role: "branch-point", expr: "-i" },
  { role: "branch-point", expr: "i" },
  { role: "just-past", expr: "-0.5*i" },
  { role: "just-past", expr: "0.5*i" },
];

/**
 * Imaginary bases whose square, plus 1, lands on the negative axis.
 * The near-cut offset is the real part: hypot(d + 3i, 1) = sqrt((d+3i)²+1).
 */
const HYPOT_SUM: readonly CutPoint[] = [
  { role: "on-cut", expr: "3*i" },
  { role: "on-cut", expr: "10^150*i" },
];

/** Imaginary axis, the cut of hypot(z, 0) = sqrt(z²). */
const IMAG_AXIS: readonly CutPoint[] = [
  { role: "on-cut", expr: "-2*i" },
  { role: "on-cut", expr: "2*i" },
  { role: "branch-point", expr: "0" },
  { role: "just-past", expr: "-1" },
  { role: "just-past", expr: "1" },
];

const FUNCTIONS: readonly CutFn[] = [
  { name: "ln", points: NEGATIVE_RAY, wrap: (arg) => `ln(${arg})` },
  { name: "sqrt", points: NEGATIVE_RAY, wrap: (arg) => `sqrt(${arg})` },
  { name: "pow", points: NEGATIVE_RAY, wrap: (arg) => `((${arg})^i)` },
  { name: "pow-half", points: NEGATIVE_RAY, wrap: (arg) => `(${arg})^(1/2)` },
  { name: "pow-third", points: NEGATIVE_RAY, wrap: (arg) => `(${arg})^(1/3)` },
  { name: "log-value", points: NEGATIVE_RAY, wrap: (arg) => `log(2,${arg})` },
  { name: "log-base", points: NEGATIVE_RAY, wrap: (arg) => `log(${arg},2)` },
  { name: "asin", points: REAL_OUTER, wrap: (arg) => `asin(${arg})` },
  { name: "acos", points: REAL_OUTER, wrap: (arg) => `acos(${arg})` },
  { name: "atanh", points: REAL_OUTER, wrap: (arg) => `atanh(${arg})` },
  { name: "acosh", points: ACOSH_CUT, wrap: (arg) => `acosh(${arg})` },
  { name: "atan", points: IMAG_OUTER, forms: ["imag", "real", "lead"], wrap: (arg) => `atan(${arg})` },
  { name: "asinh", points: IMAG_OUTER, forms: ["imag", "real", "lead"], wrap: (arg) => `asinh(${arg})` },
  { name: "hypot", points: IMAG_AXIS, wrap: (arg) => `hypot(${arg},0)` },
  { name: "hypot-sum", points: HYPOT_SUM, forms: ["real", "lead"], wrap: (arg) => `hypot(${arg},1)` },
];

type Sample = {
  category: string;
  source: string;
};

function bump(sign: "+" | "-", n: number): string {
  return `((pi${sign}exp(-${n}))-pi)`;
}

/**
 * Reported wrong signs on main. Kept as these exact strings even if the
 * point table changes. `+1`, `-1`, and `+sin(10^(-300))*1` are also applied
 * to every other sample below.
 */
const SEEDS: readonly Sample[] = [
  { category: "seed", source: "atanh(2+i*((pi+exp(-2000))-pi))+1" },
  { category: "seed", source: "(ln(-4+i*((pi-exp(-2000))-pi))+sin(10^(-300)))*1" },
];

function pushSample(out: Sample[], seen: Set<string>, sample: Sample, allowExisting: boolean): void {
  if (seen.has(sample.source)) {
    if (allowExisting) return;
    throw new Error(`duplicate near-cut expression: ${sample.source}`);
  }
  seen.add(sample.source);
  out.push(sample);
}

/** Imaginary offset, the same bump on the real part, then the compositions that collapse a cut. */
function nearCutSamples(): Sample[] {
  const out: Sample[] = [];
  const seen = new Set<string>();
  for (const seed of SEEDS) pushSample(out, seen, seed, false);
  for (const fn of FUNCTIONS) {
    for (const point of fn.points) {
      for (const n of NS) {
        for (const sign of SIGNS) {
          const cancelled = bump(sign, n);
          const forms = fn.forms ?? (["imag", "real"] as const);
          for (const kind of forms) {
            const arg =
              kind === "imag"
                ? `${point.expr}+i*${cancelled}`
                : kind === "real"
                  ? `${point.expr}+${cancelled}`
                  : `${cancelled}+${point.expr}`;
            const source = fn.wrap(arg);
            const category = `${fn.name}:${point.role}:${kind}:${sign}:${n}`;
            pushSample(out, seen, { category, source }, false);
            // +1 and -1 drop atanh's correct bank. The sin shortcut, then *1, drops ln's.
            pushSample(out, seen, { category: `${category}:plus-one`, source: `${source}+1` }, true);
            pushSample(out, seen, { category: `${category}:minus-one`, source: `${source}-1` }, true);
            pushSample(
              out,
              seen,
              { category: `${category}:plus-sin`, source: `(${source}+sin(10^(-300)))*1` },
              true,
            );
          }
        }
      }
    }
  }
  for (const seed of SEEDS) {
    if (!seen.has(seed.source)) throw new Error(`seed missing: ${seed.source}`);
  }
  return out;
}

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
  /** A thrown error that is not the named deadline or the named node cap. */
  error?: boolean;
  balls?: BallJson[];
};

/** One screen report per source. Unverified and singular are refusals, not certificates. */
type ScreenReport = {
  source: string;
  unverified: boolean;
  singular: string | null;
  parts?: ExactParts;
  /** Named timeout or node cap. A refusal. */
  reason?: string;
  /** A thrown error that is not that named limit. */
  error?: boolean;
  throw?: string;
};

function parseJsonOut(argv: string[]): string {
  let jsonOut = "";
  for (let i = 0; i < argv.length; i += 1) {
    if (argv[i] === "--json" && argv[i + 1]) jsonOut = argv[++i] ?? "";
  }
  return jsonOut;
}

function decimalString(d: Decimal): string {
  if (d.isZero() && d.isNeg()) return "-0";
  return d.toString();
}

function compJson(c: BallCompOut): CompJson {
  return { v: decimalString(c.v), r: decimalString(c.r), exact: c.exact };
}

function screenReport(source: string, node: ReturnType<typeof compileExpression>): ScreenReport {
  try {
    const report = ballExactReport(node, {}, {
      maxNodes: MAX_NODES,
      deadline: performance.now() + FIXTURE_DEADLINE_MS,
    });
    return {
      source,
      unverified: report.unverified === true,
      singular: report.singular,
      ...(report.parts ? { parts: report.parts } : {}),
    };
  } catch (err) {
    const limit = namedLimitRefusal(err);
    if (limit) return { source, unverified: true, singular: null, reason: limit };
    const thrown = err instanceof Error ? err.message : String(err);
    console.error(`ERROR report ${source}: ${thrown}`);
    return { source, unverified: true, singular: null, throw: thrown, error: true };
  }
}

const jsonOut = parseJsonOut(process.argv.slice(2));
const cases = nearCutSamples();
if (process.argv.includes("--list")) {
  for (const item of cases) console.log(item.source);
  process.exit(0);
}
const rows: ContainmentRow[] = [];
const reports: ScreenReport[] = [];

let finite = 0;
let nonfinite = 0;
let refused = 0;
let structural = 0;
let errors = 0;

const t0 = performance.now();

for (const item of cases) {
  let node: ReturnType<typeof compileExpression>;
  try {
    node = compileExpression(item.source, {});
  } catch (err) {
    errors += 1;
    const reason = err instanceof Error ? err.message : String(err);
    console.error(`ERROR ${item.source}: ${reason}`);
    for (const P of PRECISIONS) {
      rows.push({ category: item.category, source: item.source, P, words: true, ok: false, reason });
    }
    reports.push({ source: item.source, unverified: true, singular: null, throw: reason, error: true });
    continue;
  }
  const refusal = structuralRefusal(node);
  if (refusal !== null) {
    structural += 1;
    for (const P of PRECISIONS) {
      rows.push({
        category: item.category,
        source: item.source,
        P,
        words: true,
        ok: false,
        reason: `structural:${refusal}`,
      });
    }
    const structuralReport = screenReport(item.source, node);
    if (structuralReport.error) errors += 1;
    reports.push(structuralReport);
    continue;
  }
  for (const P of PRECISIONS) {
    try {
      const enc = engineEnclose(node, {}, P, {
        words: true,
        maxNodes: MAX_NODES,
        deadline: performance.now() + ENCLOSE_DEADLINE_MS,
      });
      if (!enc.ok) {
        refused += 1;
        rows.push({ category: item.category, source: item.source, P, words: true, ok: false, reason: enc.reason });
        continue;
      }
      const allFinite =
        enc.balls.length > 0 &&
        enc.balls.every((b) => b.re.v.isFinite() && b.re.r.isFinite() && b.im.v.isFinite() && b.im.r.isFinite());
      if (!allFinite) {
        nonfinite += 1;
        rows.push({ category: item.category, source: item.source, P, words: true, ok: true, finite: false });
        continue;
      }
      finite += 1;
      rows.push({
        category: item.category,
        source: item.source,
        P,
        words: true,
        ok: true,
        finite: true,
        balls: enc.balls.map((b) => ({ re: compJson(b.re), im: compJson(b.im) })),
      });
    } catch (err) {
      const limit = namedLimitRefusal(err);
      if (limit) {
        refused += 1;
        rows.push({ category: item.category, source: item.source, P, words: true, ok: false, reason: limit });
        continue;
      }
      errors += 1;
      const reason = err instanceof Error ? err.message : String(err);
      console.error(`ERROR P=${P} ${item.source}: ${reason}`);
      rows.push({ category: item.category, source: item.source, P, words: true, ok: false, reason, error: true });
    }
  }
  const report = screenReport(item.source, node);
  if (report.error) errors += 1;
  reports.push(report);
}

const elapsedMs = Math.round(performance.now() - t0);
console.log(
  `near-cut expressions=${cases.length} rows=${rows.length} (${elapsedMs}ms): finite=${finite} nonfinite=${nonfinite} refused=${refused} structural=${structural} errors=${errors}`,
);

if (jsonOut) {
  writeFileSync(
    jsonOut,
    `${JSON.stringify({ count: cases.length, elapsedMs, finite, nonfinite, refused, structural, errors, rows, reports }, null, 2)}\n`,
    "utf8",
  );
}

process.exit(errors > 0 ? 1 : 0);
