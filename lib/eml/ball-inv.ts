import Decimal from "decimal.js";
import type { InvFn } from "./facts";
import { installFastMul } from "./fast-mul";

/**
 * Direct enclosures of acos, asin, acosh, atanh, and of atan on its cut.
 * The library marks each lowering as f(arg) (facts.ts noteInvMeaning). This
 * file encloses f on the argument's rectangle. The cuts and the branch-point
 * disc are the ones in the stage-2 notes: mpmath's side, Hölder h(R) =
 * 2·asin(√(R/2)), and the Lipschitz constant |f′| ≤ (d₊ d₋)^(−1/2) or
 * (d₊ d₋)^(−1) for atanh. A part that is an exact rational multiple of π
 * carries q. asin, acos, and atanh on a real cut follow C99 Annex G: Im +0 is the
 * bank reached from above, and Im −0 is the bank reached from below.
 * acosh still refuses an input with Im exactly −0 on a cut.
 *
 * Point values off a cut are computed at P+24 digits, and atan raises that
 * precision again. Those products go through the bigint multiplier: the
 * schoolbook loop does not finish inside the wide-read budget. The charged centre
 * error is 10^(8−P)·(1+|f|), which covers a correctly rounded evaluation
 * whose condition stays below about 10^4. Near a cut or a branch point the
 * Lipschitz or Hölder rule is used instead, so that charge is not the bound.
 */

export type InvQ = { n: bigint; d: bigint };
export type InvPart = { v: string; r: string; exact: boolean; q?: InvQ; negZero?: boolean };
export type InvBall = { re: InvPart; im: InvPart };
export type InvAnswer = { kind: "balls"; balls: InvBall[] } | { kind: "refuse" } | { kind: "fallback" };

const DU = Decimal.clone({ precision: 30, rounding: Decimal.ROUND_UP, minE: -9e15, maxE: 9e15 });
const DD = Decimal.clone({ precision: 30, rounding: Decimal.ROUND_DOWN, minE: -9e15, maxE: 9e15 });
/** Toward −∞ and toward +∞, for interval ends that may be negative (DD and DU round toward and away from zero). */
const DF = Decimal.clone({ precision: 30, rounding: Decimal.ROUND_FLOOR, minE: -9e15, maxE: 9e15 });
const DC = Decimal.clone({ precision: 30, rounding: Decimal.ROUND_CEIL, minE: -9e15, maxE: 9e15 });

const QONE: InvQ = { n: BigInt(1), d: BigInt(1) };
const QNEG: InvQ = { n: BigInt(-1), d: BigInt(1) };
const QHALF: InvQ = { n: BigInt(1), d: BigInt(2) };
const QNEGHALF: InvQ = { n: BigInt(-1), d: BigInt(2) };

type C = { re: Decimal; im: Decimal };

function upAbs(v: Decimal): Decimal {
  return new DU(v).abs();
}

function exactZero(v: Decimal, r: Decimal, exact: boolean): boolean {
  return exact && r.isZero() && v.isZero();
}

function partZero(neg: boolean): InvPart {
  return { v: neg ? "-0" : "0", r: "0", exact: true, ...(neg ? { negZero: true } : {}) };
}

function partQ(q: InvQ): InvPart {
  const neg = q.n < BigInt(0);
  return { v: neg ? "-1" : "1", r: "0", exact: true, q };
}

function partBall(v: Decimal, r: Decimal): InvPart {
  return { v: v.toString(), r: r.toString(), exact: false };
}

function ball(re: InvPart, im: InvPart): InvBall {
  return { re, im };
}

function downAbsDiff(a: Decimal, b: Decimal): Decimal {
  const p = Math.max(30, a.sd() + 2);
  const W = p === 30 ? DD : Decimal.clone({ precision: p, rounding: Decimal.ROUND_DOWN, minE: -9e15, maxE: 9e15 });
  return new DD(new W(a).sub(b)).abs();
}

function upAbsDiff(a: Decimal, b: Decimal): Decimal {
  const p = Math.max(30, a.sd() + 2);
  const W = p === 30 ? DU : Decimal.clone({ precision: p, rounding: Decimal.ROUND_UP, minE: -9e15, maxE: 9e15 });
  return new DU(new W(a).sub(b)).abs();
}

/** Lower bound of the distance from the rectangle to the point target+0i. */
function distDown(x0: Decimal, y0: Decimal, rx: Decimal, ry: Decimal, target: Decimal): Decimal {
  const dx = Decimal.max(new DD(0), downAbsDiff(x0, target).sub(new DU(rx)));
  const dy = Decimal.max(new DD(0), new DD(y0).abs().sub(new DU(ry)));
  return new DD(dx).mul(dx).add(new DD(dy).mul(dy)).sqrt();
}

/** Upper bound of the distance from the rectangle to target+0i. */
function distUp(x0: Decimal, y0: Decimal, rx: Decimal, ry: Decimal, target: Decimal): Decimal {
  const dx = upAbsDiff(x0, target).add(new DU(rx));
  const dy = new DU(upAbs(y0)).add(new DU(ry));
  return dx.mul(dx).add(dy.mul(dy)).sqrt();
}

function deltaUp(rx: Decimal, ry: Decimal): Decimal {
  return new DU(rx).mul(rx).add(new DU(ry).mul(ry)).sqrt();
}

function touches(x0: Decimal, y0: Decimal, rx: Decimal, ry: Decimal, target: Decimal): boolean {
  return downAbsDiff(x0, target).lte(new DU(rx)) && new DD(y0).abs().lte(new DU(ry));
}

/** h(R) = 2·asin(√(R/2)), rounded up. R is already an upper bound, and 0 ≤ R ≤ 2. */
function hoelder(R: Decimal): Decimal {
  const W = Decimal.clone({ precision: 40, rounding: Decimal.ROUND_UP, minE: -9e15, maxE: 9e15 });
  const x = new W(R).div(2).sqrt();
  if (x.gte(1)) return new W(1).asin().mul(2);
  return x.asin().mul(2);
}

function charge(P: number, re: Decimal, im: Decimal): Decimal {
  const mag = new DU(1).add(upAbs(re)).add(upAbs(im));
  return new DU(10).pow(8 - P).mul(mag);
}

function acoshReal(W: Decimal.Constructor, x: Decimal): Decimal {
  const ax = x.abs();
  const s1 = ax.sub(1).sqrt();
  const s2 = ax.add(1).sqrt();
  return ax.add(s1.mul(s2)).ln();
}

function acosReal(W: Decimal.Constructor, x: Decimal): Decimal {
  return x.acos();
}

const clog = (re: Decimal, im: Decimal, W: Decimal.Constructor): C => {
  const rr = new W(re);
  const ii = new W(im);
  const mag = W.hypot(rr, ii);
  let arg = W.atan2(ii, rr);
  if (ii.isZero() && rr.isNeg()) arg = W.acos(-1).neg();
  return { re: mag.ln(), im: arg };
};

const cmul = (a: C, b: C, W: Decimal.Constructor): C => ({
  re: new W(a.re).mul(b.re).sub(new W(a.im).mul(b.im)),
  im: new W(a.re).mul(b.im).add(new W(a.im).mul(b.re)),
});

/**
 * Algebraic complex square root avoiding polar cos(±π/2) rounding dust when
 * re < 0 and 0 < |im| < 10^(-W), matching clog's lower-bank convention on (-∞, 0].
 */
const csqrt = (re: Decimal, im: Decimal, W: Decimal.Constructor): C => {
  const x = new W(re);
  const y = new W(im);
  if (y.isZero()) {
    return !x.isNeg() ? { re: x.sqrt(), im: new W(0) } : { re: new W(0), im: x.neg().sqrt().neg() };
  }
  const r = W.hypot(x, y);
  if (!x.isNeg()) {
    const u = r.add(x).div(2).sqrt();
    return { re: u, im: y.div(u.mul(2)) };
  }
  const vMag = r.sub(x).div(2).sqrt();
  const v = y.isNeg() ? vMag.neg() : vMag;
  return { re: y.div(v.mul(2)), im: v };
};

function asinPoint(re: Decimal, im: Decimal, P: number): { v: C; e: Decimal } | null {
  const W = installFastMul(Decimal.clone({ precision: P + 24, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 }));
  const go = (rr: Decimal, ii: Decimal): C => {
    if (ii.gt(0)) {
      const n = go(rr.neg(), ii.neg());
      return { re: n.re.neg(), im: n.im.neg() };
    }
    const ic: C = { re: ii.neg(), im: rr };
    const s1 = csqrt(new W(1).sub(rr), ii.neg(), W);
    const s2 = csqrt(new W(1).add(rr), ii, W);
    const prod = cmul(s1, s2, W);
    const sum: C = { re: new W(ic.re).add(prod.re), im: new W(ic.im).add(prod.im) };
    const l = clog(sum.re, sum.im, W);
    return { re: l.im, im: l.re.neg() };
  };
  try {
    const v = go(new W(re), new W(im));
    if (!v.re.isFinite() || !v.im.isFinite()) return null;
    return { v, e: charge(P, v.re, v.im) };
  } catch {
    return null;
  }
}

function disc(v: C, rho: Decimal, reExact: InvPart | null, imExact: InvPart | null): InvBall {
  return ball(reExact ?? partBall(v.re, rho), imExact ?? partBall(v.im, rho));
}

const piCache = new Map<number, Decimal>();
function piAt(P: number): Decimal {
  let hit = piCache.get(P);
  if (!hit) {
    const B = Decimal.clone({ precision: P, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
    hit = B.acos(-1);
    piCache.set(P, hit);
  }
  return hit;
}

/**
 * Enclosure of f on one rectangle. `refuse` is an Im −0 on an atanh or acosh cut. `fallback`
 * means the circuit walk should decide (the rectangle is outside these rules).
 */
export function encloseInv(
  fn: InvFn,
  x0: Decimal,
  y0: Decimal,
  rx: Decimal,
  ry: Decimal,
  reExact: boolean,
  imExact: boolean,
  P: number,
  piB?: Decimal,
): InvAnswer {
  if (!x0.isFinite() || !y0.isFinite() || !rx.isFinite() || !ry.isFinite()) return { kind: "fallback" };
  const im0 = exactZero(y0, ry, imExact);
  const re0 = exactZero(x0, rx, reExact);
  const imNeg0 = im0 && y0.isNeg();
  const onReal = im0;
  const realExactPoint = reExact && rx.isZero() && onReal && x0.isFinite();

  if (realExactPoint && (x0.isZero() || x0.eq(1) || x0.eq(-1))) {
    const negIn = x0.isNeg();
    if (fn === "atanh" && !x0.isZero()) return { kind: "refuse" };
    if (fn === "acosh" && (x0.isZero() || x0.eq(-1)) && imNeg0) return { kind: "refuse" };
    if (fn === "atan") return { kind: "fallback" };
    if (x0.isZero()) {
      if (fn === "asin" || fn === "atanh") return { kind: "balls", balls: [ball(partZero(negIn), partZero(imNeg0))] };
      // Im +0, not the note's ∓0. An exact −0 imag makes cos skip the axis rule and the
      // gate walk fails, so −1+cos(acos(−0)) would not certify. The value is the same.
      if (fn === "acos") return { kind: "balls", balls: [ball(partQ(QHALF), partZero(false))] };
      return { kind: "balls", balls: [ball(partZero(false), partQ(QHALF))] };
    }
    if (x0.eq(1)) {
      // Annex G: asin keeps the argument's imag sign; acos takes the opposite.
      if (fn === "asin") return { kind: "balls", balls: [ball(partQ(QHALF), partZero(imNeg0))] };
      if (fn === "acos") return { kind: "balls", balls: [ball(partZero(false), partZero(!imNeg0))] };
      if (fn === "acosh") return { kind: "balls", balls: [ball(partZero(false), partZero(false))] };
    }
    if (x0.eq(-1)) {
      if (fn === "asin") return { kind: "balls", balls: [ball(partQ(QNEGHALF), partZero(imNeg0))] };
      if (fn === "acos") return { kind: "balls", balls: [ball(partQ(QONE), partZero(!imNeg0))] };
      if (fn === "acosh") return { kind: "balls", balls: [ball(partZero(false), partQ(QONE))] };
    }
  }

  if (fn === "atan") {
    if (!re0) return { kind: "fallback" };
    if (x0.isNeg()) return { kind: "refuse" };
    // Outward-rounded endpoints: DF (toward −∞) for yLo, DC (toward +∞) for yHi.
    const yLo = new DF(y0).sub(new DU(ry));
    const yHi = new DC(y0).add(new DU(ry));
    const above = yLo.gt(1);
    const below = yHi.lt(-1);
    if (!above && !below) return { kind: "fallback" };
    const sgn = above ? 1 : -1;
    const gap = above ? new DF(yLo).sub(1) : new DF(yHi.neg()).sub(1);
    if (!gap.gt(0)) return { kind: "fallback" };
    const y = new (installFastMul(Decimal.clone({ precision: P + 24, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 })))(y0);
    const ratio = y.add(1).div(y.sub(1));
    const halfLn = ratio.ln().div(2);
    const slope = new DU(1).div(new DD(gap).mul(new DD(gap).add(2)));
    const e = charge(P, halfLn, new DU(0)).add(new DU(ry).mul(slope));
    return { kind: "balls", balls: [ball(partQ(sgn > 0 ? QHALF : QNEGHALF), partBall(halfLn, e))] };
  }

  const hitPos = touches(x0, y0, rx, ry, new Decimal(1));
  const hitNeg = touches(x0, y0, rx, ry, new Decimal(-1));
  if (hitPos && hitNeg) return { kind: "fallback" };
  if ((hitPos || hitNeg) && (fn === "atanh")) return { kind: "refuse" };
  if (hitPos || hitNeg) {
    const target = hitPos ? new Decimal(1) : new Decimal(-1);
    const R = distUp(x0, y0, rx, ry, target);
    if (R.gt(2)) return { kind: "fallback" };
    const h = hoelder(R);
    const zero = new Decimal(0);
    const tenU = new DU(10).pow(2 - P);
    // Compute π and ±π/2 on B (precision P), not default 20-digit Decimal, and charge
    // the P-digit center rounding error to the radius.
    const piBall = (c: Decimal): InvPart => partBall(c, new DU(h).add(upAbs(c).mul(tenU)));
    if (fn === "acos") {
      if (hitPos) return { kind: "balls", balls: [ball(partBall(zero, h), partBall(zero, h))] };
      const pi = piB ?? piAt(P);
      return { kind: "balls", balls: [ball(piBall(pi), partBall(zero, h))] };
    }
    if (fn === "asin") {
      const pi = piB ?? piAt(P);
      const half = pi.div(2);
      return { kind: "balls", balls: [ball(piBall(hitPos ? half : half.neg()), partBall(zero, h))] };
    }
    if (fn === "acosh") {
      if (hitPos) return { kind: "balls", balls: [ball(partBall(zero, h), partBall(zero, h))] };
      if (imNeg0) return { kind: "refuse" };
      const imPos = y0.gt(ry);
      const imNeg = y0.isNeg() && y0.abs().gt(ry);
      const pi = piB ?? piAt(P);
      const one = (neg: boolean): InvBall => ball(partBall(zero, h), piBall(neg ? pi.neg() : pi));
      if (imNeg) return { kind: "balls", balls: [one(true)] };
      if (imPos || im0) return { kind: "balls", balls: [one(false)] };
      return { kind: "balls", balls: [one(false), one(true)] };
    }
  }

  const cut = meetsCut(fn, x0, y0, rx, ry);
  // asin, acos, and atanh certify both imag signs of a real on the cut (Annex G).
  // acosh still refuses Im exactly −0.
  if (cut && imNeg0 && fn === "acosh") return { kind: "refuse" };

  if (cut && onReal) {
    const side = cutValue(fn, x0, P, imNeg0);
    if (!side) return { kind: "fallback" };
    const dPos = distDown(x0, y0, rx, ry, new Decimal(1));
    const dNeg = distDown(x0, y0, rx, ry, new Decimal(-1));
    if (dPos.isZero() || dNeg.isZero()) return { kind: "fallback" };
    const M = lip(fn, dPos, dNeg);
    const rho = side.e.add(new DU(rx).mul(M));
    return { kind: "balls", balls: [applyExact(fn, x0, side.v, rho)] };
  }
  if (cut && !onReal && y0.abs().lte(ry)) {
    const up = cutValue(fn, x0, P);
    const down = cutValue(fn, x0, P, true);
    if (!up || !down) return { kind: "fallback" };
    const dPos = distDown(x0, y0, rx, ry, new Decimal(1));
    const dNeg = distDown(x0, y0, rx, ry, new Decimal(-1));
    if (dPos.isZero() || dNeg.isZero()) return { kind: "fallback" };
    const M = lip(fn, dPos, dNeg);
    const dy = new DU(y0).abs().add(ry);
    const span = new DU(rx).mul(rx).add(dy.mul(dy)).sqrt();
    const rhoU = up.e.add(span.mul(M));
    const rhoD = down.e.add(span.mul(M));
    return { kind: "balls", balls: [disc(up.v, rhoU, null, null), disc(down.v, rhoD, null, null)] };
  }

  const dPos = distDown(x0, y0, rx, ry, new Decimal(1));
  const dNeg = distDown(x0, y0, rx, ry, new Decimal(-1));
  if (dPos.isZero() || dNeg.isZero() || cut) return { kind: "fallback" };
  const M = lip(fn, dPos, dNeg);
  const pt = fn === "acosh" ? acoshPoint(x0, y0, P) : fn === "atanh" ? atanhPoint(x0, y0, P) : fn === "acos" ? acosPoint(x0, y0, P) : asinPoint(x0, y0, P);
  if (!pt) return { kind: "fallback" };
  const rho = pt.e.add(deltaUp(rx, ry).mul(M));
  let rePart: InvPart | null = null;
  let imPart: InvPart | null = null;
  if (onReal) {
    if (fn === "asin" || fn === "atanh" || (fn === "acosh" && x0.gt(1))) imPart = partZero(imNeg0);
    if (fn === "acos") imPart = partZero(!imNeg0);
    if (fn === "acosh" && x0.gt(-1) && x0.lt(1)) rePart = partZero(false);
  }
  if (re0 && !cut) {
    if (fn === "asin" || fn === "atanh") rePart = partZero(x0.isNeg());
    if (fn === "acos") rePart = partQ(QHALF);
  }
  return { kind: "balls", balls: [disc(pt.v, rho, rePart, imPart)] };
}

function lip(fn: InvFn, dPos: Decimal, dNeg: Decimal): Decimal {
  const prod = new DD(dPos).mul(dNeg);
  if (fn === "atanh") return new DU(1).div(prod);
  return new DU(1).div(prod.sqrt());
}

function meetsCut(fn: InvFn, x0: Decimal, y0: Decimal, rx: Decimal, ry: Decimal): boolean {
  if (y0.abs().gt(ry)) return false;
  // Round the ends outward: toward −∞ for lo, toward +∞ for hi. DD rounds toward zero,
  // which moved lo of −1 − 10^(−100) up to −1, so asin missed the cut and certified a
  // real value with an exact 0 imaginary part (nightly fuzz: asin(−1 − e^(−300))).
  const lo = new DF(x0).sub(new DU(rx));
  const hi = new DC(x0).add(new DU(rx));
  if (fn === "asin" || fn === "acos" || fn === "atanh") return hi.gt(1) || lo.lt(-1);
  if (fn === "acosh") return lo.lt(1);
  return false;
}

type Side = { v: C; e: Decimal };

function cutValue(fn: InvFn, x0: Decimal, P: number, other = false): Side | null {
  const W = installFastMul(Decimal.clone({ precision: P + 24, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 }));
  const x = new W(x0);
  try {
    if (fn === "asin") {
      const mag = x.abs();
      const a = acoshReal(W, mag);
      const pos = x.gt(1);
      // Annex G G.6.2.2: asin(±x ± 0i) = ±π/2 ± i·arcosh(x). `other` is Im −0.
      const re = pos ? W.acos(0) : W.acos(0).neg();
      const im = other ? a.neg() : a;
      return { v: { re, im }, e: charge(P, re, im) };
    }
    if (fn === "acos") {
      const a = acoshReal(W, x.abs());
      const pos = x.gt(1);
      // Annex G: acos(±x ± 0i) = {0 or π} ∓ i·arcosh(x). `other` is Im −0.
      const re = pos ? new W(0) : W.acos(-1);
      const im = other ? a : a.neg();
      return { v: { re, im }, e: charge(P, re, im) };
    }
    if (fn === "acosh") {
      if (x.gt(-1) && x.lt(1)) {
        const a = acosReal(W, x);
        const im = other ? a.neg() : a;
        return { v: { re: new W(0), im }, e: charge(P, new W(0), im) };
      }
      if (x.lt(-1)) {
        const a = acoshReal(W, x.abs());
        const im = other ? W.acos(-1).neg() : W.acos(-1);
        return { v: { re: a, im }, e: charge(P, a, im) };
      }
      return null;
    }
    if (fn === "atanh") {
      const ratio = x.add(1).div(x.sub(1)).abs();
      const re = ratio.ln().div(2);
      // Annex G G.6.2.3: catanh(x ± 0i) = atanh(1/x) ± iπ/2 for |x| > 1.
      const im = other ? W.acos(0).neg() : W.acos(0);
      return { v: { re, im }, e: charge(P, re, im) };
    }
  } catch {
    return null;
  }
  return null;
}

function applyExact(fn: InvFn, x0: Decimal, v: C, rho: Decimal): InvBall {
  if (fn === "asin" && x0.gt(1)) return ball(partQ(QHALF), partBall(v.im, rho));
  if (fn === "asin" && x0.lt(-1)) return ball(partQ(QNEGHALF), partBall(v.im, rho));
  if (fn === "acos" && x0.gt(1)) return ball(partZero(false), partBall(v.im, rho));
  if (fn === "acos" && x0.lt(-1)) return ball(partQ(QONE), partBall(v.im, rho));
  if (fn === "acosh" && x0.gt(-1) && x0.lt(1)) return ball(partZero(false), partBall(v.im, rho));
  if (fn === "acosh" && x0.lt(-1)) return ball(partBall(v.re, rho), partQ(v.im.isNeg() ? QNEG : QONE));
  if (fn === "atanh" && (x0.gt(1) || x0.lt(-1))) return ball(partBall(v.re, rho), partQ(v.im.isNeg() ? QNEGHALF : QHALF));
  return disc(v, rho, null, null);
}

function acosPoint(re: Decimal, im: Decimal, P: number): { v: C; e: Decimal } | null {
  const a = asinPoint(re, im, P);
  if (!a) return null;
  const W = installFastMul(Decimal.clone({ precision: P + 24, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 }));
  const half = W.acos(0);
  return { v: { re: half.sub(a.v.re), im: a.v.im.neg() }, e: a.e.add(charge(P, half, new W(0))) };
}

function acoshPoint(re: Decimal, im: Decimal, P: number): { v: C; e: Decimal } | null {
  const W = installFastMul(Decimal.clone({ precision: P + 24, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 }));
  try {
    const c: C = { re: new W(re), im: new W(im) };
    const s1 = csqrt(c.re.add(1), c.im, W);
    const s2 = csqrt(c.re.sub(1), c.im, W);
    const prod = cmul(s1, s2, W);
    const sum: C = { re: c.re.add(prod.re), im: c.im.add(prod.im) };
    const l = clog(sum.re, sum.im, W);
    if (!l.re.isFinite() || !l.im.isFinite()) return null;
    return { v: l, e: charge(P, l.re, l.im) };
  } catch {
    return null;
  }
}

function atanhPoint(re: Decimal, im: Decimal, P: number): { v: C; e: Decimal } | null {
  const W = installFastMul(Decimal.clone({ precision: P + 24, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 }));
  try {
    const p = clog(new W(1).add(re), im, W);
    const m = clog(new W(1).sub(re), im.neg(), W);
    const reO = p.re.sub(m.re).div(2);
    const imO = p.im.sub(m.im).div(2);
    if (!reO.isFinite() || !imO.isFinite()) return null;
    return { v: { re: reO, im: imO }, e: charge(P, reO, imO) };
  } catch {
    return null;
  }
}
