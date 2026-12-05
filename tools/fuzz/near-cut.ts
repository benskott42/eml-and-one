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
 * Precisions are the exact-mode ladder 120, 240, 480. `words` stays on, which is
 * `engineEnclose`'s default. A finite ball is handed to the containment oracle.
 *
 * Usage:
 *   npx tsx tools/fuzz/near-cut.ts --json near-cut.json
 */
import { writeFileSync } from "node:fs";
import type Decimal from "decimal.js";
import { engineEnclose, type BallCompOut } from "../../lib/eml/ball-engine";
import { structuralRefusal } from "../../lib/eml/ball-report";
import { compileExpression } from "../../lib/eml/parse";

const PRECISIONS = [120, 240, 480] as const;
const NS = [50, 300, 2000] as const;
const SIGNS = ["+", "-"] as const;

type Role = "on-cut" | "branch-point" | "just-past";

type CutPoint = {
  role: Role;
  expr: string;
};

type CutFn = {
  name: string;
  points: readonly CutPoint[];
  wrap: (arg: string) => string;
};

/** (−∞, 0]. `1` is just past the branch point, off the cut. */
const NEGATIVE_RAY: readonly CutPoint[] = [
  { role: "on-cut", expr: "-4" },
  { role: "on-cut", expr: "-2" },
  { role: "on-cut", expr: "-1" },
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
  { role: "branch-point", expr: "-1" },
  { role: "branch-point", expr: "1" },
  { role: "just-past", expr: "-0.5" },
  { role: "just-past", expr: "0.5" },
];

/** (−∞, 1]. `2` is just past 1. −0.5 is still on the cut. */
const ACOSH_CUT: readonly CutPoint[] = [
  { role: "on-cut", expr: "-4" },
  { role: "on-cut", expr: "-2" },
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
  { role: "branch-point", expr: "-i" },
  { role: "branch-point", expr: "i" },
  { role: "just-past", expr: "-0.5*i" },
  { role: "just-past", expr: "0.5*i" },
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
  { name: "log-value", points: NEGATIVE_RAY, wrap: (arg) => `log(2,${arg})` },
  { name: "log-base", points: NEGATIVE_RAY, wrap: (arg) => `log(${arg},2)` },
  { name: "asin", points: REAL_OUTER, wrap: (arg) => `asin(${arg})` },
  { name: "acos", points: REAL_OUTER, wrap: (arg) => `acos(${arg})` },
  { name: "atanh", points: REAL_OUTER, wrap: (arg) => `atanh(${arg})` },
  { name: "acosh", points: ACOSH_CUT, wrap: (arg) => `acosh(${arg})` },
  { name: "atan", points: IMAG_OUTER, wrap: (arg) => `atan(${arg})` },
  { name: "asinh", points: IMAG_OUTER, wrap: (arg) => `asinh(${arg})` },
  { name: "hypot", points: IMAG_AXIS, wrap: (arg) => `hypot(${arg},0)` },
];

type Sample = {
  category: string;
  source: string;
};

function bump(sign: "+" | "-", n: number): string {
  return `((pi${sign}exp(-${n}))-pi)`;
}

/** Imaginary offset, then the same bump on the real part. */
function nearCutSamples(): Sample[] {
  const out: Sample[] = [];
  const seen = new Set<string>();
  for (const fn of FUNCTIONS) {
    for (const point of fn.points) {
      for (const n of NS) {
        for (const sign of SIGNS) {
          const cancelled = bump(sign, n);
          const args = [
            { kind: "imag", arg: `${point.expr}+i*${cancelled}` },
            { kind: "real", arg: `${point.expr}+${cancelled}` },
          ];
          for (const { kind, arg } of args) {
            const source = fn.wrap(arg);
            if (seen.has(source)) throw new Error(`duplicate near-cut expression: ${source}`);
            seen.add(source);
            out.push({ category: `${fn.name}:${point.role}:${kind}:${sign}:${n}`, source });
          }
        }
      }
    }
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
  balls?: BallJson[];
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

const jsonOut = parseJsonOut(process.argv.slice(2));
const cases = nearCutSamples();
const rows: ContainmentRow[] = [];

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
    continue;
  }
  for (const P of PRECISIONS) {
    try {
      const enc = engineEnclose(node, {}, P, {
        words: true,
        maxNodes: 80_000,
        deadline: performance.now() + 20_000,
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
      errors += 1;
      const reason = err instanceof Error ? err.message : String(err);
      console.error(`ERROR P=${P} ${item.source}: ${reason}`);
      rows.push({ category: item.category, source: item.source, P, words: true, ok: false, reason });
    }
  }
}

const elapsedMs = Math.round(performance.now() - t0);
console.log(
  `near-cut expressions=${cases.length} rows=${rows.length} (${elapsedMs}ms): finite=${finite} nonfinite=${nonfinite} refused=${refused} structural=${structural} errors=${errors}`,
);

if (jsonOut) {
  writeFileSync(
    jsonOut,
    `${JSON.stringify({ count: cases.length, elapsedMs, finite, nonfinite, refused, structural, errors, rows }, null, 2)}\n`,
    "utf8",
  );
}

process.exit(errors > 0 ? 1 : 0);
