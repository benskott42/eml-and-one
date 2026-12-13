import Decimal from "decimal.js";

/**
 * Taylor enclosure of t = v·ln(1+u) for |u| ≤ ρ < 1.
 *
 * ln(1+u) = Σ_{j=1..m} (−1)^{j+1} u^j / j + R_m,
 * |R_m| ≤ ρ^{m+1} / ((m+1)(1−ρ)),
 * because the tail is bounded by a geometric series:
 * |R_m| ≤ Σ_{j≥m+1} ρ^j / (m+1) = ρ^{m+1} / ((m+1)(1−ρ)).
 * The same bound holds for complex u inside the disk. The partial sum is
 * computed as a disk (outward rounding on every operation), then multiplied
 * by the disk of v, so the result contains v·ln(1+z) for every z in u's disk.
 *
 * The smallest m with |v|·|R_m| ≤ 10^{−(P+2)} is used. Past that, exp(t) at
 * precision P cannot move a displayed digit. u = 0 is not this rule (1^v = 1).
 */

export type LogDisk = { re: Decimal; im: Decimal; reR: Decimal; imR: Decimal };

export type Log1pT =
  | { kind: "skip" }
  | { kind: "refuse" }
  | { kind: "t"; re: Decimal; im: Decimal; reR: Decimal; imR: Decimal; real: boolean };

const POW_CAP = 12_000;
const TERM_CAP = 40;

function ctor(precision: number, rounding: Decimal.Rounding): Decimal.Constructor {
  return Decimal.clone({ precision, rounding, minE: -9e15, maxE: 9e15 });
}

/** |z| ≤ |re| + |im| + rad, rounded away from zero. */
function rhoOf(re: Decimal, im: Decimal, rad: Decimal, Up: Decimal.Constructor): Decimal {
  return new Up(re).abs().add(new Up(im).abs()).add(new Up(rad));
}

type RDisk = { c: Decimal; r: Decimal };
type CDisk = { re: Decimal; im: Decimal; r: Decimal };

function bump(mag: Decimal, pw: number, Up: Decimal.Constructor): Decimal {
  return new Up(mag).abs().add(1).mul(new Up(10).pow(-(pw - 1)));
}

function rMul(a: RDisk, b: RDisk, H: Decimal.Constructor, Up: Decimal.Constructor, pw: number): RDisk {
  const c = new H(a.c).mul(b.c);
  const r = new Up(a.c).abs().mul(b.r).add(new Up(b.c).abs().mul(a.r)).add(new Up(a.r).mul(b.r)).add(bump(c, pw, Up));
  return { c, r };
}

function rAdd(a: RDisk, b: RDisk, H: Decimal.Constructor, Up: Decimal.Constructor, pw: number): RDisk {
  const c = new H(a.c).add(b.c);
  return { c, r: new Up(a.r).add(b.r).add(bump(c, pw, Up)) };
}

function rScale(a: RDisk, num: number, den: number, H: Decimal.Constructor, Up: Decimal.Constructor, pw: number): RDisk {
  const c = new H(a.c).mul(num).div(den);
  const r = new Up(a.r).mul(new Up(Math.abs(num))).div(den).add(bump(c, pw, Up));
  return { c, r };
}

function cMul(a: CDisk, b: CDisk, H: Decimal.Constructor, Up: Decimal.Constructor, pw: number): CDisk {
  const re = new H(a.re).mul(b.re).sub(new H(a.im).mul(b.im));
  const im = new H(a.re).mul(b.im).add(new H(a.im).mul(b.re));
  const aAbs = new Up(a.re).abs().add(new Up(a.im).abs());
  const bAbs = new Up(b.re).abs().add(new Up(b.im).abs());
  const r = aAbs.mul(b.r).add(bAbs.mul(a.r)).add(new Up(a.r).mul(b.r)).add(bump(re, pw, Up)).add(bump(im, pw, Up));
  return { re, im, r };
}

function cAdd(a: CDisk, b: CDisk, H: Decimal.Constructor, Up: Decimal.Constructor, pw: number): CDisk {
  const re = new H(a.re).add(b.re);
  const im = new H(a.im).add(b.im);
  return { re, im, r: new Up(a.r).add(b.r).add(bump(re, pw, Up)).add(bump(im, pw, Up)) };
}

function cScale(a: CDisk, num: number, den: number, H: Decimal.Constructor, Up: Decimal.Constructor, pw: number): CDisk {
  const re = new H(a.re).mul(num).div(den);
  const im = new H(a.im).mul(num).div(den);
  const r = new Up(a.r).mul(new Up(Math.abs(num))).div(den).add(bump(re, pw, Up)).add(bump(im, pw, Up));
  return { re, im, r };
}

function truncUpper(rho: Decimal, m: number, Up: Decimal.Constructor): Decimal | null {
  let p = new Up(1);
  const base = new Up(rho);
  for (let i = 0; i < m + 1; i += 1) p = p.mul(base);
  const denom = new Up(m + 1).mul(new Up(1).sub(base));
  if (!denom.gt(0) || !p.isFinite()) return null;
  const bound = p.div(denom);
  if (!bound.isFinite() || (rho.gt(0) && !bound.gt(0))) return null;
  return bound;
}

/**
 * Enclosure of t = v·ln(1+u) at the caller's precision P, or a reason to leave
 * the power on its ordinary gates. `refuse` means those gates would lose u and
 * this series cannot replace them.
 */
export function log1pPowT(u: LogDisk, v: LogDisk, P: number): Log1pT {
  if (![u.re, u.im, u.reR, u.imR, v.re, v.im, v.reR, v.imR].every((x) => x.isFinite())) return { kind: "skip" };
  const Up0 = ctor(Math.max(P, 40) + 8, Decimal.ROUND_CEIL);
  const uRad = new Up0(u.reR).mul(u.reR).add(new Up0(u.imR).mul(u.imR)).sqrt();
  const vRad = new Up0(v.reR).mul(v.reR).add(new Up0(v.imR).mul(v.imR)).sqrt();
  const rho = rhoOf(u.re, u.im, uRad, Up0);
  const vAbs = rhoOf(v.re, v.im, vRad, Up0);
  if (!rho.isFinite() || !vAbs.isFinite() || !vAbs.gt(0)) return { kind: "skip" };
  if (!rho.gt(0) || !rho.lt(1)) return { kind: "skip" };
  const invisible = rho.lte(new Up0(10).pow(1 - P));
  const hugeV = vAbs.log(10).gte(P - 20);
  if (!invisible && !hugeV) return { kind: "skip" };
  const tol = new Up0(10).pow(-(P + 2));
  let m = 0;
  let tail: Decimal | null = null;
  for (let k = 1; k <= TERM_CAP; k += 1) {
    const bound = truncUpper(rho, k, Up0);
    if (!bound) return invisible ? { kind: "refuse" } : { kind: "skip" };
    if (vAbs.mul(bound).lte(tol)) {
      m = k;
      tail = bound;
      break;
    }
  }
  if (!tail || m === 0) return invisible ? { kind: "refuse" } : { kind: "skip" };
  const logV = Math.max(0, Math.ceil(vAbs.log(10).toNumber()));
  const logT = Math.max(0, Math.ceil(vAbs.mul(rho).add(1).log(10).toNumber()));
  const pw = P + logV + logT + 16;
  if (!Number.isFinite(pw) || pw > POW_CAP) return invisible ? { kind: "refuse" } : { kind: "skip" };
  const H = ctor(pw, Decimal.ROUND_HALF_UP);
  const Up = ctor(pw, Decimal.ROUND_CEIL);
  const real = u.im.isZero() && u.imR.isZero() && !u.im.isNeg() && v.im.isZero() && v.imR.isZero() && !v.im.isNeg();
  const slop = (center: Decimal): Decimal => new Up(10).pow(1 - P).mul(new Up(center).abs().add(1));
  if (real) {
    let term: RDisk = { c: new H(u.re), r: new Up(uRad) };
    let sum = term;
    for (let j = 2; j <= m; j += 1) {
      term = rScale(rMul(term, { c: new H(u.re), r: new Up(uRad) }, H, Up, pw), -(j - 1), j, H, Up, pw);
      sum = rAdd(sum, term, H, Up, pw);
    }
    sum = { c: sum.c, r: new Up(sum.r).add(tail) };
    const t = rMul(sum, { c: new H(v.re), r: new Up(vRad) }, H, Up, pw);
    if (!t.c.isFinite() || !t.r.isFinite() || !t.r.gte(0)) return { kind: "refuse" };
    return { kind: "t", re: t.c, im: new H(0), reR: new Up(t.r).add(slop(t.c)), imR: new H(0), real: true };
  }
  let term: CDisk = { re: new H(u.re), im: new H(u.im), r: new Up(uRad) };
  let sum = term;
  const uDisk: CDisk = { re: new H(u.re), im: new H(u.im), r: new Up(uRad) };
  for (let j = 2; j <= m; j += 1) {
    term = cScale(cMul(term, uDisk, H, Up, pw), -(j - 1), j, H, Up, pw);
    sum = cAdd(sum, term, H, Up, pw);
  }
  sum = { re: sum.re, im: sum.im, r: new Up(sum.r).add(tail) };
  const t = cMul(sum, { re: new H(v.re), im: new H(v.im), r: new Up(vRad) }, H, Up, pw);
  if (![t.re, t.im, t.r].every((x) => x.isFinite()) || !t.r.gte(0)) return { kind: "refuse" };
  const rad = new Up(t.r).add(slop(t.re)).add(slop(t.im));
  return { kind: "t", re: t.re, im: t.im, reR: rad, imR: rad, real: false };
}
