import Decimal from "decimal.js";
import {
  DECIMAL_SCALE_MAX,
  GAUSSIAN_DIGITS_MAX,
  exactDecimalOf,
  exactRationalOf,
  gaussianArith,
  type Gaussian,
  type Rational,
} from "./facts";
import type { Node } from "./node";

/**
 * Exact Gaussian value of a pure arithmetic circuit (Out 6).
 * Arithmetic is gaussianArith in facts.ts. This file only decides which nodes
 * have a value, rounds one part outward to P digits, and checks containment.
 */

export type { Gaussian, Rational };

const LANE_OPS = new Set(["add", "sub", "mul", "div", "neg", "inv", "sq", "mulTwo", "twoMul", "divTwo"]);

export function isLaneOp(op: string): boolean {
  return LANE_OPS.has(op);
}

const ZERO = BigInt(0);
const ONE = BigInt(1);
const TWO = BigInt(2);
const TEN = BigInt(10);
const powDecimal = Decimal.clone({ precision: 40, rounding: Decimal.ROUND_UP });
const wideByPrecision = new Map<number, Decimal.Constructor>();

function wideDecimal(precision: number): Decimal.Constructor {
  let ctor = wideByPrecision.get(precision);
  if (!ctor) {
    ctor = Decimal.clone({ precision: precision + 30, rounding: Decimal.ROUND_HALF_EVEN });
    wideByPrecision.set(precision, ctor);
  }
  return ctor;
}

function digits(v: bigint): number {
  const a = v < ZERO ? -v : v;
  return a === ZERO ? 1 : a.toString().length;
}

export function fitsGaussianDigits(q: Rational): boolean {
  return digits(q.n) <= GAUSSIAN_DIGITS_MAX && digits(q.d) <= GAUSSIAN_DIGITS_MAX;
}

const Q0: Rational = { n: ZERO, d: ONE };

export function realGaussian(n: bigint): Gaussian | null {
  if (digits(n) > GAUSSIAN_DIGITS_MAX) return null;
  return { re: { n, d: ONE }, im: Q0 };
}

export function partIsZero(q: Rational): boolean {
  return q.n === ZERO;
}

export function gaussianBothZero(g: Gaussian): boolean {
  return g.re.n === ZERO && g.im.n === ZERO;
}

/** A rational or terminating decimal recorded on a node, as a real Gaussian. */
export function realLeafGaussian(node: Node): Gaussian | null {
  const rat = exactRationalOf(node);
  if (rat && fitsGaussianDigits(rat)) return { re: rat, im: Q0 };
  const dec = exactDecimalOf(node);
  if (!dec || dec.s > DECIMAL_SCALE_MAX) return null;
  const q = { n: dec.n, d: TEN ** BigInt(dec.s) };
  return fitsGaussianDigits(q) ? { re: q, im: Q0 } : null;
}

/** One lane operation. Null on division by 0 or past the 1200 / 4800 digit caps. */
export function laneCombine(op: string, x: Gaussian, y?: Gaussian): Gaussian | null {
  const one = realGaussian(ONE);
  const two = realGaussian(TWO);
  if (!one || !two) return null;
  if (op === "neg") return gaussianArith("sub", { re: Q0, im: Q0 }, x);
  if (op === "sq") return gaussianArith("mul", x, x);
  if (op === "inv") return gaussianArith("div", one, x);
  if (op === "mulTwo" || op === "twoMul") return gaussianArith("mul", x, two);
  if (op === "divTwo") return gaussianArith("div", x, two);
  if (!y) return null;
  if (op === "add" || op === "sub" || op === "mul" || op === "div") return gaussianArith(op, x, y);
  return null;
}

const pow10Cache = new Map<number, bigint>();
function pow10(k: number): bigint {
  if (k <= 0) return ONE;
  if (k > 8192) return TEN ** BigInt(k);
  let p = pow10Cache.get(k);
  if (p === undefined) {
    p = TEN ** BigInt(k);
    if (pow10Cache.size > 4096) pow10Cache.clear();
    pow10Cache.set(k, p);
  }
  return p;
}

/**
 * Outward P-digit enclosure of one rational part.
 * Half-even to P significant digits. A terminating decimal that fits is exact
 * (radius 0). Otherwise the radius is one unit in the last place, 10^(e−P+1),
 * which contains the rounding error.
 */
export function roundGaussianPart(q: Rational, precision: number): { v: Decimal; r: Decimal; exact: boolean } {
  const P = Math.max(precision, 1);
  if (q.n === ZERO) return { v: new Decimal(0), r: new Decimal(0), exact: true };
  const Wide = wideDecimal(P);
  const wide = new Wide(q.n.toString()).div(new Wide(q.d.toString()));
  const v = wide.toSignificantDigits(P, Decimal.ROUND_HALF_EVEN);
  const vr = decRational(v);
  const exact = vr.n * q.d === q.n * vr.d;
  if (exact) return { v, r: new Wide(0), exact: true };
  return { v, r: new powDecimal(10).pow(v.e - P + 1), exact: false };
}

function decRational(v: Decimal): Rational {
  if (!v.isFinite() || v.isZero()) return Q0;
  const d = (v as unknown as { d: number[] }).d;
  let s = String(d[0]);
  for (let i = 1; i < d.length; i += 1) s += String(10_000_000 + d[i]!).slice(1);
  let end = s.length;
  while (end > 1 && s.charCodeAt(end - 1) === 48) end -= 1;
  const trimmed = end === s.length ? s : s.slice(0, end);
  const k = v.e - trimmed.length + 1;
  const mag = BigInt(trimmed);
  const n = v.s < 0 ? -mag : mag;
  if (k >= 0) return { n: n * pow10(k), d: ONE };
  return { n, d: pow10(-k) };
}

function absDiff(a: Rational, b: Rational): Rational {
  const n = a.n * b.d - b.n * a.d;
  return { n: n < ZERO ? -n : n, d: a.d * b.d };
}

function addRat(a: Rational, b: Rational): Rational {
  return { n: a.n * b.d + b.n * a.d, d: a.d * b.d };
}

/** |center − exact| ≤ radius + slack, in exact rationals. */
export function partContains(center: Decimal, radius: Decimal, exact: Rational, slack: Decimal): boolean {
  if (!center.isFinite() || !radius.isFinite() || !slack.isFinite()) return false;
  const diff = absDiff(decRational(center), exact);
  const allow = addRat(decRational(radius), decRational(slack));
  return diff.n * allow.d <= allow.n * diff.d;
}

/** exact · (1 + num/den), for the containment tripwire's mutant. */
export function perturbRational(q: Rational, num: bigint, den: bigint): Rational {
  return { n: q.n * (den + num), d: q.d * den };
}
