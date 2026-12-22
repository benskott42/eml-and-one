/**
 * Certified asymptotic tails past decimal.js's ±9e15 exponent range, and
 * cancellation rewrites whose equivalent form the ball engine already certifies.
 *
 * exp(−x) = 10^(−x / ln 10). The quotient is formed at enough digits that its
 * fractional part fixes thirteen significant digits of the mantissa, and both
 * ends of the argument interval print the same text. 1 − tanh, sech and sech²
 * are that exponential times a factor that differs from the leading term by
 * less than 10^(−20) once |x| is past the Decimal range, so the printed digits
 * are those of the leading term.
 *
 * A nonzero tail is never reported as 0: the display is the scientific value,
 * and `wide` carries a mantissa-and-exponent string the oracle can read.
 */
import Decimal from "decimal.js";
import { divWordOf, engineEnclose, type BallValue } from "./ball-engine";
import type { ExactParts } from "./exact-parts";
import { factsOf, meaningsOf, provenInteger, subOperandsOf, sumOperandsOf } from "./facts";
import { tAdd, tArctan, tDiv, tLn, tNeg } from "./library";
import { ONE, type EvalBudget, type Node } from "./node";
import type { ExactReport } from "./report";

const DECIMAL_MIN_E = 9e15;
/** Below this |x|, exp(−|x|) still fits in a Decimal, so the ordinary walk decides. */
const EXP_UNDERFLOW_X = new Decimal("2.071e16");
/** 2|x| / ln 10 past 9e15: 1 − tanh underflows the same way. */
const TANH_UNDERFLOW_X = new Decimal("1.036e16");

type Interval = { lo: Decimal; hi: Decimal };
type Sci = { text: string; mantLo: Decimal; mantHi: Decimal; exp: bigint };

function ctor(precision: number, rounding: Decimal.Rounding): Decimal.Constructor {
  return Decimal.clone({ precision, rounding, minE: -9e15, maxE: 9e15 });
}

function isOne(n: Node): boolean {
  return n.type === "one" || provenInteger(n) === BigInt(1);
}

function tanhArg(n: Node): Node | null {
  for (const m of meaningsOf(n)) if (m.fn === "tanh" && m.arg !== n) return m.arg;
  return null;
}

function digitsOf(x: Decimal): number {
  if (!x.isFinite() || x.isZero()) return 1;
  return Math.max(1, x.abs().e + 1);
}

/** Real enclosure of `arg`, or null when the imaginary part is not a proved 0. */
function realInterval(arg: Node, env: Record<string, BallValue>, budget: EvalBudget, precision: number): Interval | null {
  const exact = provenInteger(arg);
  if (exact !== undefined) {
    const D = ctor(Math.max(40, exact.toString().replace("-", "").length + 8), Decimal.ROUND_HALF_UP);
    const v = new D(exact.toString());
    return { lo: v, hi: v };
  }
  const dec = factsOf(arg).decimal;
  if (dec && Number.isInteger(dec.s) && dec.s >= 0 && dec.s <= 1000) {
    const D = ctor(Math.max(40, dec.n.toString().replace("-", "").length + dec.s + 8), Decimal.ROUND_HALF_UP);
    const v = new D(dec.n.toString()).div(new D(10).pow(dec.s));
    return { lo: v, hi: v };
  }
  try {
    const enc = engineEnclose(arg, env, precision, {
      maxNodes: budget.maxNodes,
      deadline: budget.deadline,
      words: true,
    });
    if (!enc.ok || enc.balls.length === 0) return null;
    const Up = ctor(precision + 8, Decimal.ROUND_CEIL);
    const Dn = ctor(precision + 8, Decimal.ROUND_FLOOR);
    let lo: Decimal | null = null;
    let hi: Decimal | null = null;
    for (const b of enc.balls) {
      // A proved imaginary 0 may be −0. That is still real.
      if (!b.im.exact || !b.im.v.isZero()) return null;
      if (!b.re.v.isFinite() || !b.re.r.isFinite()) return null;
      const bLo = new Dn(b.re.v).sub(new Up(b.re.r));
      const bHi = new Up(b.re.v).add(new Up(b.re.r));
      if (!bLo.isFinite() || !bHi.isFinite() || bHi.lt(bLo)) return null;
      if (!lo || bLo.lt(lo)) lo = bLo;
      if (!hi || bHi.gt(hi)) hi = bHi;
    }
    if (!lo || !hi) return null;
    return { lo, hi };
  } catch {
    return null;
  }
}

function encloseArg(arg: Node, env: Record<string, BallValue>, budget: EvalBudget): Interval | null {
  const first = realInterval(arg, env, budget, 480);
  if (!first) return null;
  if (first.lo.eq(first.hi)) return first;
  const span = first.hi.sub(first.lo);
  const scale = Decimal.max(first.lo.abs(), first.hi.abs(), 1);
  if (span.div(scale).lt("1e-30")) return first;
  return realInterval(arg, env, budget, 960) ?? first;
}

function ln10Interval(precision: number): Interval {
  const Up = ctor(precision, Decimal.ROUND_CEIL);
  const Dn = ctor(precision, Decimal.ROUND_FLOOR);
  return { lo: new Dn(10).ln(), hi: new Up(10).ln() };
}

function formatMantissa(mant: Decimal, exp: bigint, neg: boolean): string | null {
  if (!mant.isFinite() || !mant.gt(0)) return null;
  const H = ctor(40, Decimal.ROUND_HALF_UP);
  let m = new H(mant);
  let e = exp;
  let guard = 0;
  while (m.gte(10) && guard++ < 8) {
    m = m.div(10);
    e += BigInt(1);
  }
  while (m.lt(1) && guard++ < 16) {
    m = m.mul(10);
    e -= BigInt(1);
  }
  const shown = m.toExponential(12, Decimal.ROUND_HALF_UP);
  const parsed = /^(\d)(?:\.(\d+))?e([+-]?\d+)$/.exec(shown);
  if (!parsed) return null;
  const raw = `${parsed[1]}${parsed[2] ?? ""}`.replace(/0+$/, "");
  if (!raw) return null;
  const body = raw.length === 1 ? raw : `${raw[0]}.${raw.slice(1)}`;
  const outExp = e + BigInt(parsed[3] ?? "0");
  const sign = neg ? "−" : "";
  if (outExp === BigInt(0)) return sign + body;
  const expText = outExp < BigInt(0) ? `−${(-outExp).toString()}` : outExp.toString();
  return `${sign}${body}×10^${expText}`;
}

/**
 * Enclosure of 10^(−y) for y in [yLo, yHi], yLo > 0. Null when the two ends
 * would not share one thirteen-significant-digit text.
 */
function pow10Neg(yLo: Decimal, yHi: Decimal, precision: number): Sci | null {
  if (!yLo.isFinite() || !yHi.isFinite() || !yLo.gt(0) || yHi.lt(yLo)) return null;
  const pack = (y: Decimal, side: "lo" | "hi"): { mant: Decimal; exp: bigint } | null => {
    const Dn = ctor(precision, Decimal.ROUND_FLOOR);
    const Up = ctor(precision, Decimal.ROUND_CEIL);
    const nDec = new Dn(y).floor();
    if (!nDec.isFinite() || nDec.isNeg()) return null;
    const n = BigInt(nDec.toFixed(0));
    // Lower y gives the larger 10^(−y). Use directed rounding on the fraction.
    const frac = side === "hi" ? new Dn(y).sub(nDec) : new Up(y).sub(nDec);
    if (frac.isNeg() || frac.gte(1)) {
      // A floor that landed on the next integer: treat as frac 0 of n, or 1 of n−1.
      if (frac.gte(1) && side === "lo") return { mant: new Dn(1), exp: -n };
      if (frac.isNeg()) return null;
    }
    if (frac.isZero()) return { mant: new Decimal(1), exp: -n };
    // Scientific mantissa 10^(1−frac) ∈ (1, 10).
    const mant = side === "hi" ? new Up(10).pow(new Up(1).sub(frac)) : new Dn(10).pow(new Dn(1).sub(frac));
    if (!mant.isFinite() || !mant.gt(0)) return null;
    return { mant, exp: -(n + BigInt(1)) };
  };
  // Larger y gives the smaller value.
  const hi = pack(yLo, "hi");
  const lo = pack(yHi, "lo");
  if (!hi || !lo) return null;
  const textHi = formatMantissa(hi.mant, hi.exp, false);
  const textLo = formatMantissa(lo.mant, lo.exp, false);
  if (!textHi || textHi !== textLo) return null;
  return { text: textHi, mantLo: lo.mant, mantHi: hi.mant, exp: hi.exp };
}

function wideString(text: string): { re: string; im: string } {
  const neg = text.startsWith("−");
  const body = neg ? text.slice(1) : text;
  const m = /^(\d+(?:\.\d+)?)×10\^(−?)(\d+)$/.exec(body);
  if (!m) return { re: neg ? `-${body}` : body, im: "0" };
  return { re: `${neg ? "-" : ""}${m[1]}e${m[2] ? "-" : ""}${m[3]}`, im: "0" };
}

function certifiedReal(text: string): ExactReport {
  const parts: ExactParts = {
    re: { kind: "digits", text },
    im: { kind: "exact", text: "0" },
  };
  return {
    // Placeholder only. The claim is `text` / `wide`, never this 0.
    value: { re: new Decimal(0), im: new Decimal(0) },
    singular: null,
    touchedLn0: false,
    engine: "ball",
    text,
    digits: 13,
    parts,
    wide: wideString(text),
    beyondFloat: true,
  };
}

function scaleSci(base: Sci, factor: Decimal, neg: boolean): string | null {
  const Up = ctor(40, Decimal.ROUND_CEIL);
  const Dn = ctor(40, Decimal.ROUND_FLOOR);
  const textHi = formatMantissa(new Up(base.mantHi).mul(factor), base.exp, neg);
  const textLo = formatMantissa(new Dn(base.mantLo).mul(factor), base.exp, neg);
  if (textHi && textHi === textLo) return textHi;
  return null;
}

/** q = exp(−u) is below 10^(−20), so 1/(1+q) cannot move thirteen printed digits. */
function correctionNegligible(uLo: Decimal, precision: number): boolean {
  const ln = ln10Interval(precision);
  const yLo = new (ctor(precision, Decimal.ROUND_FLOOR))(uLo).div(ln.hi);
  return yLo.gte(20);
}

function expNegTail(x: Interval, precision: number): Sci | null {
  if (!x.lo.gt(0) || x.hi.lt(x.lo)) return null;
  if (x.lo.lt(EXP_UNDERFLOW_X)) return null;
  const need = Math.max(precision, digitsOf(x.hi) + 40);
  if (need > 1200) return null;
  const ln = ln10Interval(need);
  const Dn = ctor(need, Decimal.ROUND_FLOOR);
  const Up = ctor(need, Decimal.ROUND_CEIL);
  const yLo = new Dn(x.lo).div(ln.hi);
  const yHi = new Up(x.hi).div(ln.lo);
  if (!yLo.gt(DECIMAL_MIN_E)) return null;
  return pow10Neg(yLo, yHi, need);
}

function absInterval(x: Interval): Interval | null {
  if (x.lo.gt(0)) return x;
  if (x.hi.lt(0)) return { lo: x.hi.neg(), hi: x.lo.neg() };
  return null;
}

function matchExp(root: Node): Node | null {
  for (const m of meaningsOf(root)) {
    if (m.fn === "exp" && m.arg !== root) return m.arg;
  }
  const noted = factsOf(root).builtFrom?.expArg;
  return noted && noted !== root ? noted : null;
}

function matchTanhPair(root: Node): { t: Node; kind: "one-minus" | "minus-one" | "one-plus" } | null {
  const sub = subOperandsOf(root);
  if (sub) {
    if (isOne(sub.left)) {
      const t = tanhArg(sub.right);
      if (t) return { t, kind: "one-minus" };
    }
    if (isOne(sub.right)) {
      const t = tanhArg(sub.left);
      if (t) return { t, kind: "minus-one" };
    }
  }
  const sum = sumOperandsOf(root);
  if (sum) {
    const other = isOne(sum.left) ? sum.right : isOne(sum.right) ? sum.left : null;
    const t = other ? tanhArg(other) : null;
    if (t) return { t, kind: "one-plus" };
  }
  return null;
}

function matchSech(root: Node): { t: Node; power: 1 | 2 } | null {
  for (const m of meaningsOf(root)) {
    if (m.fn !== "pow" || !m.y || m.arg === root) continue;
    const exp = provenInteger(m.y);
    if (exp !== BigInt(-1) && exp !== BigInt(-2)) continue;
    const base = meaningsOf(m.arg).find((b) => b.fn === "cosh" && b.arg !== m.arg);
    if (base) return { t: base.arg, power: exp === BigInt(-2) ? 2 : 1 };
  }
  const div = divWordOf(root);
  if (div && isOne(div.x)) {
    const arg = meaningsOf(div.y).find((m) => m.fn === "cosh" && m.arg !== div.y)?.arg;
    if (arg) return { t: arg, power: 1 };
  }
  return null;
}

/**
 * Certified report for a root whose value is an exponential tail past Decimal's
 * exponent range. Null when this rule does not apply, so the ordinary walk runs.
 */
export function tailCertificate(root: Node, env: Record<string, BallValue>, budget: EvalBudget): ExactReport | null {
  const expArg = matchExp(root);
  if (expArg) {
    const iv = encloseArg(expArg, env, budget);
    if (!iv || !iv.hi.lt(0)) return null;
    const mag = absInterval(iv);
    if (!mag) return null;
    const got = expNegTail(mag, 80);
    return got ? certifiedReal(got.text) : null;
  }

  const pair = matchTanhPair(root);
  if (pair) {
    const iv = encloseArg(pair.t, env, budget);
    if (!iv) return null;
    const mag = absInterval(iv);
    if (!mag || mag.lo.lte(TANH_UNDERFLOW_X)) return null;
    const positive =
      (pair.kind === "one-minus" && iv.lo.gt(0)) || (pair.kind === "one-plus" && iv.hi.lt(0));
    const negative = pair.kind === "minus-one" && iv.lo.gt(0);
    if (!positive && !negative) return null;
    const twoMag: Interval = { lo: mag.lo.mul(2), hi: mag.hi.mul(2) };
    if (!correctionNegligible(twoMag.lo, digitsOf(twoMag.hi) + 40)) return null;
    const got = expNegTail(twoMag, 80);
    if (!got) return null;
    const text = scaleSci(got, new Decimal(2), negative);
    if (!text || text === "0" || text === "−0") return null;
    return certifiedReal(text);
  }

  const sech = matchSech(root);
  if (sech) {
    const iv = encloseArg(sech.t, env, budget);
    if (!iv) return null;
    const mag = absInterval(iv);
    if (!mag || mag.lo.lt(EXP_UNDERFLOW_X)) return null;
    const u: Interval = sech.power === 2 ? { lo: mag.lo.mul(2), hi: mag.hi.mul(2) } : mag;
    if (!correctionNegligible(sech.power === 2 ? mag.lo.mul(2) : mag.lo.mul(2), digitsOf(u.hi) + 40)) return null;
    const got = expNegTail(u, 80);
    if (!got) return null;
    const text = scaleSci(got, sech.power === 2 ? new Decimal(4) : new Decimal(2), false);
    if (!text || text === "0") return null;
    return certifiedReal(text);
  }

  return null;
}

function isHalfPi(n: Node): boolean {
  const ang = factsOf(n).angle;
  return !!ang && ang.unit === "real" && ang.q.n === BigInt(1) && ang.q.d === BigInt(2);
}

function atanArg(n: Node): Node | null {
  for (const m of meaningsOf(n)) if (m.fn === "atan" && m.arg !== n) return m.arg;
  return null;
}

function lnArg(n: Node): Node | null {
  for (const m of meaningsOf(n)) if (m.fn === "ln" && m.arg !== n) return m.arg;
  return null;
}

function sqrtArg(n: Node): Node | null {
  for (const m of meaningsOf(n)) if (m.fn === "sqrt" && m.arg !== n) return m.arg;
  return null;
}

function neg(n: Node): Node {
  return tNeg(n);
}

/**
 * An equivalent circuit for a cancellation the ordinary walk refused or only
 * bounded. The caller evaluates the rewrite; this function does not.
 *
 * π/2 − atan(x) = atan(1/x) for real x > 0.
 * ln(x+1) − ln(x) = ln(1 + 1/x) for real x > 0.
 * √(x+1) − √x = 1 / (√(x+1) + √x) for real x ≥ 0.
 */
function provedPositiveReal(x: Node, env: Record<string, BallValue>, budget: EvalBudget): boolean {
  const n = provenInteger(x);
  if (n !== undefined) return n > BigInt(0);
  const iv = encloseArg(x, env, budget);
  return !!iv && iv.lo.gt(0);
}

export function cancellationRewrite(root: Node, env: Record<string, BallValue>, budget: EvalBudget): Node | null {
  const sub = subOperandsOf(root);
  if (!sub) return null;

  if (isHalfPi(sub.left)) {
    const x = atanArg(sub.right);
    if (x && provedPositiveReal(x, env, budget)) return tArctan(tDiv(ONE, x));
  }
  if (isHalfPi(sub.right)) {
    const x = atanArg(sub.left);
    if (x && provedPositiveReal(x, env, budget)) return neg(tArctan(tDiv(ONE, x)));
  }

  const lnL = lnArg(sub.left);
  const lnR = lnArg(sub.right);
  if (lnL && lnR) {
    const plus = factsOf(lnL).builtFrom?.onePlus;
    if (plus && plus === lnR && provedPositiveReal(lnR, env, budget)) return tLn(tAdd(ONE, tDiv(ONE, lnR)));
    const plusR = factsOf(lnR).builtFrom?.onePlus;
    if (plusR && plusR === lnL && provedPositiveReal(lnL, env, budget)) return neg(tLn(tAdd(ONE, tDiv(ONE, lnL))));
  }

  const sqL = sqrtArg(sub.left);
  const sqR = sqrtArg(sub.right);
  if (sqL && sqR) {
    const plus = factsOf(sqL).builtFrom?.onePlus;
    if (plus && plus === sqR && provedPositiveReal(sqR, env, budget)) return tDiv(ONE, tAdd(sub.left, sub.right));
    const plusR = factsOf(sqR).builtFrom?.onePlus;
    if (plusR && plusR === sqL && provedPositiveReal(sqL, env, budget)) return neg(tDiv(ONE, tAdd(sub.left, sub.right)));
  }

  return null;
}