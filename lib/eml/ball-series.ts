import Decimal from "decimal.js";

/**
 * Rigorous Taylor enclosures for the series shortcuts whose truncation the
 * builder does not bound (docs/design/ball-engine.md §3, "Series (B1/B2)"):
 *
 *   POLY   sin x, the odd powers through x⁷           (library.ts oddSeries, SERIES_POLY)
 *   WIDE   tan x, tanh x, arctan x, through x²⁵       (oddSeries, SERIES_WIDE)
 *   cos−1  cos x − 1 and 1 − cos x, the even powers   (cosMinusOne)
 *   arcsin the factored Horner polynomial             (arcsinSeries, |z| < 10^(−4), complex)
 *
 * The circuit's polynomial is not read. The ball evaluates the function itself
 * on the argument's whole rectangle: its own Taylor polynomial p_N at the
 * center z0, with as many terms as the precision needs, plus a remainder ball.
 *
 * Write f(z) = Σ_{n≥m} c_n zⁿ (m = 1 for the odd functions, m = 2 for cos − 1).
 *
 * Coefficient bound, |c_n| ≤ 1 for every n:
 *   sin       c_{2k+1} = (−1)^k/(2k+1)!.
 *   cos − 1   c_{2k}   = (−1)^k/(2k)!, k ≥ 1.
 *   arctan    c_{2k+1} = (−1)^k/(2k+1).
 *   arcsin    c_{2k+1} = C(2k,k)/(4^k (2k+1)), and C(2k,k) ≤ 4^k.
 *   tan       c_{2k+1} = T_k = t_{2k+1}/(2k+1)! with t the tangent numbers, and
 *             T_k = 2(2^{2k+2} − 1) ζ(2k+2)/π^{2k+2} (from |B_{2n}| = 2(2n)! ζ(2n)/(2π)^{2n}).
 *             T_0 = 1; for k ≥ 1, T_k ≤ 2·ζ(4)·2^{2k+2}/π^{2k+2} ≤ 2·1.0824·(2/π)^4 < 0.36.
 *   tanh      c_{2k+1} = (−1)^k T_k.
 * Each series converges to the principal function on |z| < 1 (tan, tanh: |z| < π/2),
 * so on the disc |z| ≤ ρ ≤ 1/2 it is the function, and the shortcut is only taken there.
 *
 * Let the rectangle be [x0 ± rx] + i[y0 ± ry], ρ0 = |x0| + |y0| ≥ |z0|, δ = rx + ry ≥ |z − z0|,
 * ρ = ρ0 + δ ≥ |z| for every z in it (|z| ≤ |Re z| + |Im z|). Require ρ ≤ 1/2. Then for every z there:
 *
 *   (T) truncation  |f(z0) − p_N(z0)| ≤ Σ_{n>N} ρ0ⁿ ≤ ρ^{N+1}/(1 − ρ).
 *   (D) propagation |f(z) − f(z0)| ≤ δ · sup_{|w|≤ρ} |f′(w)| ≤ δ Σ_{n≥m} n ρ^{n−1}
 *                   = δ ρ^{m−1} (m/(1−ρ) + ρ/(1−ρ)²) ≤ δ ρ^{m−1} (m + 1)/(1 − ρ)²,
 *                   since the segment from z0 to z stays in the convex rectangle, inside |w| ≤ ρ.
 *   (R) rounding    p_N(z0) is summed at W = P + 20 digits, unit u = 10^{1−W}. A complex
 *                   product has relative error at most 4u, so zⁿ after n − 1 products has at most
 *                   5nu (nu ≤ 10^{−10}); the coefficient's quotient, its product and each of the
 *                   at most N additions add u·|term| and u·|partial sum|. With
 *                   M = Σ_{n≥m} ρⁿ ≤ ρ^m/(1 − ρ) bounding every |term| and partial sum, the error
 *                   is at most (10N + 20)·u·M.
 *   (B) the center rounded to P digits moves by at most one ulp, |v|·10^{1−P}, per part.
 *
 * f(z) lies within E = T + D + R of p_N(z0), a complex error, so E widens both parts.
 * On the real line (y0 = ry = 0) every f here is real, so the imaginary part is exactly 0
 * and E widens only the real part. On the imaginary line (x0 = rx = 0) the odd functions
 * are purely imaginary, f(iy) = i·Σ c_n (−1)^{(n−1)/2} yⁿ, and cos − 1 is real.
 * All bound arithmetic runs on positive numbers with ROUND_UP (upper bounds) and
 * ROUND_DOWN for the one lower bound, 1 − ρ, so every bound rounds outward.
 *
 * Tails (exclusive residuals, library.ts seriesMinusLead) use the same disc and a
 * proved remainder, and they stop one term further: T ≤ 10^{−(P+8)} |c_{m+2}| (ρ0/2)^{m+2},
 * so a part that vanishes at order m (Re cosh((1+i)x) − 1) still forces the next term.
 * Working precision is W = min(6000, P + 20 + 2⌈−log10 ρ0⌉). An exact short Gaussian
 * decimal center is powered in BigInt, so a cancelled part is not rounding noise.
 * A power that would underflow the exponent floor is never rounded to 0: the radius
 * becomes |centre|·10^{−(P+8)}, or the enclosure is refused.
 */
export type SeriesFn =
  | "sin"
  | "sinh"
  | "tan"
  | "tanh"
  | "arctan"
  | "atanh"
  | "arcsin"
  | "asinh"
  | "cosm1"
  | "negcosm1"
  | "coshm1"
  | "negcoshm1"
  | "expm1"
  | "sqrtm1"
  | "sin3"
  | "sinh3"
  | "tan3"
  | "tanh3"
  | "atan3"
  | "atanh3"
  | "asin3"
  | "asinh3";

export type ResidualSeriesFn = "expm2" | "sqrtm2";
export type AnySeriesFn = SeriesFn | ResidualSeriesFn;

export type SeriesPart = { v: Decimal; r: Decimal };
export type SeriesBall = {
  re: SeriesPart;
  im: SeriesPart;
  /** The imaginary part is exactly 0 on the whole rectangle (a real argument, or cos − 1 of an imaginary one). */
  imZero: boolean;
  /** The real part is exactly 0 on the whole rectangle (an odd function of an imaginary argument). */
  reZero: boolean;
};

const MIN_E = -9e15;
const DU = Decimal.clone({ precision: 30, rounding: Decimal.ROUND_UP, minE: MIN_E, maxE: 9e15 });
const DD = Decimal.clone({ precision: 30, rounding: Decimal.ROUND_DOWN, minE: MIN_E, maxE: 9e15 });
const up = (w: Decimal.Value): Decimal => new DU(w).abs().add(0);
const MAX_TERMS = 4000;
/** tan(1) rounded up. |tan| on |w| = 1 is at most this, and every Taylor coefficient is smaller. */
const TAN_T1 = "1.5574077246549023";
/** wⁿ by repeated products in w's clone: each product rounds in that clone's direction, so ROUND_UP stays an upper bound. */
function powDir(w: Decimal, n: number): Decimal {
  let out = w.mul(1);
  for (let i = 1; i < n; i += 1) out = out.mul(w);
  return n === 0 ? w.div(w) : out;
}

type Ratio = { n: bigint; d: bigint };
const B0 = BigInt(0);
const B1 = BigInt(1);
const B10 = BigInt(10);

const factorials: bigint[] = [B1];
function factorial(n: number): bigint {
  while (factorials.length <= n) factorials.push((factorials[factorials.length - 1] as bigint) * BigInt(factorials.length));
  return factorials[n] as bigint;
}

/** Tangent numbers t_1, t_3, t_5, … (1, 2, 16, 272, 7936, …), Brent and Zimmermann's in-place recurrence. */
let tangent: bigint[] = [];
function tangentNumber(k: number): bigint {
  // tangent[k − 1] = t_{2k−1}.
  if (tangent.length < k) {
    const n = Math.max(k, 2 * tangent.length, 32);
    const T: bigint[] = new Array(n + 1).fill(B0);
    T[1] = B1;
    for (let i = 2; i <= n; i += 1) T[i] = BigInt(i - 1) * (T[i - 1] as bigint);
    for (let i = 2; i <= n; i += 1) {
      for (let j = i; j <= n; j += 1) T[j] = BigInt(j - i) * (T[j - 1] as bigint) + BigInt(j - i + 2) * (T[j] as bigint);
    }
    tangent = T.slice(1);
  }
  return tangent[k - 1] as bigint;
}

function binom2k(k: number): bigint {
  return factorial(2 * k) / (factorial(k) * factorial(k));
}

/** The exact coefficient of zⁿ, or null when it is 0 (the wrong parity, or below a residual's first term). */
export function seriesCoefficient(fn: AnySeriesFn, n: number): Ratio | null {
  if (fn === "sin3" || fn === "sinh3" || fn === "tan3" || fn === "tanh3" || fn === "atan3" || fn === "atanh3" || fn === "asin3" || fn === "asinh3") {
    if (n < 3) return null;
    const base = fn === "sin3" ? "sin" : fn === "sinh3" ? "sinh" : fn === "tan3" ? "tan" : fn === "tanh3" ? "tanh" : fn === "atan3" ? "arctan" : fn === "atanh3" ? "atanh" : fn === "asinh3" ? "asinh" : "arcsin";
    return seriesCoefficient(base, n);
  }
  if (fn === "cosm1" || fn === "negcosm1" || fn === "coshm1" || fn === "negcoshm1") {
    if (n < 2 || n % 2 !== 0) return null;
    const k = n / 2;
    const cosNeg = (k % 2 === 1) !== (fn === "negcosm1");
    const neg = fn === "coshm1" ? false : fn === "negcoshm1" ? true : cosNeg;
    return { n: neg ? -B1 : B1, d: factorial(n) };
  }
  if (fn === "expm1" || fn === "expm2") {
    if (n < (fn === "expm2" ? 2 : 1)) return null;
    return { n: B1, d: factorial(n) };
  }
  if (fn === "sqrtm1" || fn === "sqrtm2") {
    if (n < (fn === "sqrtm2" ? 2 : 1)) return null;
    // binom(1/2, n) = (−1)^{n−1} (2n−2)! / (2^{2n−1} (n−1)! n!).
    const sign = (n - 1) % 2 === 0 ? B1 : -B1;
    return { n: sign * factorial(2 * n - 2), d: (B1 << BigInt(2 * n - 1)) * factorial(n - 1) * factorial(n) };
  }
  if (n < 1 || n % 2 !== 1) return null;
  const k = (n - 1) / 2;
  const alt = k % 2 === 1;
  switch (fn) {
    case "sin":
      return { n: alt ? -B1 : B1, d: factorial(n) };
    case "sinh":
      return { n: B1, d: factorial(n) };
    case "arctan":
      return { n: alt ? -B1 : B1, d: BigInt(n) };
    case "atanh":
      return { n: B1, d: BigInt(n) };
    case "arcsin":
      return { n: binom2k(k), d: BigInt(4) ** BigInt(k) * BigInt(n) };
    case "asinh":
      return { n: alt ? -binom2k(k) : binom2k(k), d: BigInt(4) ** BigInt(k) * BigInt(n) };
    case "tan":
    case "tanh": {
      const t = tangentNumber(k + 1);
      return { n: fn === "tanh" && alt ? -t : t, d: factorial(n) };
    }
    default:
      return null;
  }
}

function lowestDegree(fn: AnySeriesFn): number {
  if (fn === "cosm1" || fn === "negcosm1" || fn === "coshm1" || fn === "negcoshm1" || fn === "expm2" || fn === "sqrtm2") return 2;
  if (fn === "sin3" || fn === "sinh3" || fn === "tan3" || fn === "tanh3" || fn === "atan3" || fn === "atanh3" || fn === "asin3" || fn === "asinh3") return 3;
  return 1;
}

/** Real argument ⇒ imag part exact 0. Pure imag: even ⇒ real, odd ⇒ imag, exp/sqrt ⇒ both parts. */
function parityOf(fn: AnySeriesFn): "even" | "odd" | "full" {
  if (fn === "expm1" || fn === "expm2" || fn === "sqrtm1" || fn === "sqrtm2") return "full";
  return lowestDegree(fn) === 2 ? "even" : "odd";
}

function stepOf(fn: AnySeriesFn): number {
  return fn === "expm1" || fn === "expm2" || fn === "sqrtm1" || fn === "sqrtm2" ? 1 : 2;
}

type Family = "exp" | "cos" | "sin" | "atan" | "asin" | "sqrt" | "tan";
function familyOf(fn: AnySeriesFn): Family {
  switch (fn) {
    case "expm1":
    case "expm2":
      return "exp";
    case "sqrtm1":
    case "sqrtm2":
      return "sqrt";
    case "cosm1":
    case "negcosm1":
    case "coshm1":
    case "negcoshm1":
      return "cos";
    case "sin":
    case "sinh":
    case "sin3":
    case "sinh3":
      return "sin";
    case "arctan":
    case "atanh":
    case "atan3":
    case "atanh3":
      return "atan";
    case "arcsin":
    case "asin3":
    case "asinh":
    case "asinh3":
      return "asin";
    case "tan":
    case "tanh":
    case "tan3":
    case "tanh3":
      return "tan";
  }
}

/** ρⁿ rounded up, or "under" when a positive power falls through the exponent floor. */
function powUp(base: Decimal, n: number): Decimal | "under" {
  if (n === 0) return new DU(1);
  if (base.isZero()) return new DU(0);
  if (!base.isFinite() || !Number.isFinite(base.e)) return "under";
  const exp = base.e * n;
  if (!Number.isFinite(exp) || exp < MIN_E) return "under";
  const out = powDir(new DU(base), n);
  if (!out.isFinite() || (out.isZero() && !base.isZero())) return "under";
  return out;
}

function absCoeff(fn: AnySeriesFn, n: number): Decimal | null {
  const c = seriesCoefficient(fn, n);
  if (!c || c.n === B0) return null;
  const mag = c.n < B0 ? -c.n : c.n;
  const v = new DD(mag.toString()).div(c.d.toString());
  return v.isFinite() && !v.isZero() ? v : null;
}

/** Proved remainder after degree N on |z| ≤ ρ ≤ 1/2. "under" when that bound itself underflows. */
function provedTail(fn: AnySeriesFn, N: number, rho: Decimal): Decimal | "under" {
  const fam = familyOf(fn);
  const rhoU = new DU(rho);
  const finish = (t: Decimal): Decimal | "under" => (t.isFinite() && !t.isZero() ? t : "under");
  if (fam === "exp") {
    const pow = powUp(rhoU, N + 1);
    if (pow === "under") return "under";
    const gap = new DD(1).sub(new DD(rho).div(N + 2));
    if (!gap.gt(0)) return "under";
    return finish(new DU(pow).div(factorial(N + 1).toString()).div(gap));
  }
  if (fam === "sqrt") {
    const c = seriesCoefficient("sqrtm1", N + 1);
    if (!c) return "under";
    const pow = powUp(rhoU, N + 1);
    if (pow === "under") return "under";
    const gap = new DD(1).sub(new DD(rho));
    if (!gap.gt(0)) return "under";
    const mag = new DU((c.n < B0 ? -c.n : c.n).toString()).div(c.d.toString());
    return finish(mag.mul(pow).div(gap));
  }
  const oneMinusRho2 = new DD(1).sub(new DD(rho).mul(rho));
  if (!oneMinusRho2.gt(0)) return "under";
  if (fam === "atan" || fam === "asin" || fam === "tan") {
    const pow = powUp(rhoU, N + 2);
    if (pow === "under") return "under";
    if (fam === "asin") return finish(new DU(pow).div(oneMinusRho2));
    if (fam === "tan") return finish(new DU(TAN_T1).mul(pow).div(oneMinusRho2));
    return finish(new DU(pow).div(N + 2).div(oneMinusRho2));
  }
  const pow = powUp(rhoU, N + 2);
  if (pow === "under") return "under";
  const gap = new DD(1).sub(new DD(rho).mul(rho).div((N + 3) * (N + 4)));
  if (!gap.gt(0)) return "under";
  return finish(new DU(pow).div(factorial(N + 2).toString()).div(gap));
}

type C10 = { re: bigint; im: bigint; e: number };

function shortExact(d: Decimal): { m: bigint; e: number } | null {
  if (!d.isFinite()) return null;
  if (d.isZero()) return { m: B0, e: 0 };
  const chunks = d.d;
  if (!chunks || chunks.length === 0 || chunks.length > 8) return null;
  let digits = "";
  for (let i = 0; i < chunks.length; i += 1) {
    const s = String(chunks[i]);
    digits += i === 0 ? s : s.padStart(7, "0");
  }
  digits = digits.replace(/0+$/, "");
  if (digits.length === 0 || digits.length > 48) return null;
  const e = d.e - digits.length + 1;
  if (!Number.isSafeInteger(e)) return null;
  return { m: BigInt((d.s < 0 ? "-" : "") + digits), e };
}

function norm10(c: C10): C10 | "over" {
  let { re, im, e } = c;
  if (re === B0 && im === B0) return { re: B0, im: B0, e: 0 };
  while (re % B10 === B0 && im % B10 === B0) {
    re /= B10;
    im /= B10;
    if (!Number.isSafeInteger(e + 1)) return "over";
    e += 1;
  }
  return { re, im, e };
}

function align10(re: { m: bigint; e: number }, im: { m: bigint; e: number }): C10 | "over" {
  if (re.m === B0 && im.m === B0) return { re: B0, im: B0, e: 0 };
  const e = re.m === B0 ? im.e : im.m === B0 ? re.e : Math.min(re.e, im.e);
  const shift = (m: bigint, from: number): bigint | "over" => {
    if (m === B0) return B0;
    const k = from - e;
    if (k < 0 || k > 8000 || !Number.isSafeInteger(k)) return "over";
    return m * B10 ** BigInt(k);
  };
  const reM = shift(re.m, re.e);
  const imM = shift(im.m, im.e);
  if (reM === "over" || imM === "over") return "over";
  return norm10({ re: reM, im: imM, e });
}

function mul10(a: C10, b: C10): C10 | "over" {
  if (!Number.isSafeInteger(a.e + b.e)) return "over";
  return norm10({ re: a.re * b.re - a.im * b.im, im: a.re * b.im + a.im * b.re, e: a.e + b.e });
}

function msd10(c: C10): number {
  const one = (m: bigint) => (m === B0 ? MIN_E : c.e + m.toString().replace("-", "").length - 1);
  return Math.max(one(c.re), one(c.im));
}

/** (mant · num / den) · 10^e at `extra` guard digits. "under" when the term falls through the exponent floor. */
function termDec(mant: bigint, e: number, num: bigint, den: bigint, Wc: Decimal.Constructor, extra: number): Decimal | "under" {
  if (mant === B0 || num === B0) return new Wc(0);
  let signed = mant * num;
  let d = den;
  if (d < B0) {
    signed = -signed;
    d = -d;
  }
  const neg = signed < B0;
  const mag0 = neg ? -signed : signed;
  const est = e + mag0.toString().length - d.toString().length;
  if (est < MIN_E) return "under";
  const mag = mag0 * B10 ** BigInt(extra);
  const q = mag / d;
  if (q === B0) return "under";
  const digits = q.toString();
  const exp = e - extra;
  const msd = exp + digits.length - 1;
  if (msd < MIN_E) return "under";
  const body = digits.length > 1 ? `${digits[0]}.${digits.slice(1)}` : digits[0];
  const out = new Wc(`${neg ? "-" : ""}${body}e${msd}`);
  if (!out.isFinite() || out.isZero()) return "under";
  return out;
}

/**
 * f on the rectangle [re.v ± re.r] + i[im.v ± im.r], as a ball at P digits. Null when the
 * rectangle reaches past |z| = 1/2 or the terms do not converge within MAX_TERMS.
 */
export function seriesEnclose(fn: AnySeriesFn, re: SeriesPart, im: SeriesPart, P: number): SeriesBall | null {
  if (!re.v.isFinite() || !im.v.isFinite() || !re.r.isFinite() || !im.r.isFinite()) return null;
  const xIn = new DU(re.v);
  const yIn = new DU(im.v);
  const realLine = im.v.isZero() && im.r.isZero();
  const imagLine = re.v.isZero() && re.r.isZero();
  const parity = parityOf(fn);
  const m = lowestDegree(fn);
  const step = stepOf(fn);
  const delta = up(re.r).add(up(im.r));
  const rho0 = up(xIn).add(up(yIn));
  const rho = rho0.add(delta);
  if (rho.gt("0.5")) return null;
  if (rho0.isZero() && delta.isZero()) {
    const z = { v: new DU(0), r: new DU(0) };
    return { re: z, im: z, imZero: true, reZero: true };
  }
  const oneMinusRho = new DD(1).sub(new DD(rho));
  if (!oneMinusRho.gt(0)) return null;
  const inv1mr = new DU(1).div(oneMinusRho);
  const L = rho0.isZero() ? 0 : Math.max(0, -rho0.e);
  const W = Math.min(6000, P + 20 + 2 * L);
  const Wc = Decimal.clone({ precision: W, rounding: Decimal.ROUND_HALF_UP, minE: MIN_E, maxE: 9e15 });
  const Bc = Decimal.clone({ precision: P, rounding: Decimal.ROUND_HALF_UP, minE: MIN_E, maxE: 9e15 });

  // On the imaginary axis (x0 = rx = 0), a full series with real coefficients splits into an
  // even real part (starting at degree 2) and an odd imaginary part (starting at degree 1 or 3),
  // so propagation and rounding stay decoupled across parts instead of letting Im(z)'s radius
  // swamp Re f(iy) = O(y²).
  const splitImag = imagLine && parity === "full";
  const mRe = splitImag ? 2 : m;
  const mIm = splitImag ? (m % 2 === 1 ? m : m + 1) : m;
  const propOf = (deg: number): Decimal | null => {
    if (delta.isZero()) return new DU(0);
    const rhoM1 = deg === 1 ? new DU(1) : powUp(new DU(rho), deg - 1);
    if (rhoM1 === "under") return null;
    const out = delta.mul(rhoM1).mul(deg + 1).mul(inv1mr).mul(inv1mr);
    return out.isFinite() && !out.isZero() ? out : null;
  };
  const propRe = propOf(mRe);
  const propIm = splitImag ? propOf(mIm) : propRe;
  if (!propRe || !propIm) return null;

  let N = m;
  let tail: Decimal | "under" = new DU(0);
  if (!rho.isZero()) {
    const marginCoeff = absCoeff(fn, m + 2);
    const halfPow = rho0.isZero() ? new DD(0) : powUp(new DD(rho0).div(2), m + 2);
    const floor =
      marginCoeff && halfPow !== "under" ? new DD(marginCoeff).mul(halfPow).mul(new DD(`1e${-(P + 8)}`)) : new DD(0);
    tail = provedTail(fn, N, rho);
    const alive = (t: Decimal | "under"): t is Decimal => t !== "under" && t.gt(floor);
    while (alive(tail)) {
      N += step;
      if (N > MAX_TERMS) return null;
      tail = provedTail(fn, N, rho);
    }
  }

  const x0 = new Wc(re.v);
  const y0 = new Wc(im.v);
  let sumRe = new Wc(0);
  let sumIm = new Wc(0);
  let exactPath = false;
  let included = N;

  const cmul = (aRe: Decimal, aIm: Decimal, bRe: Decimal, bIm: Decimal): { re: Decimal; im: Decimal } | "under" => {
    const aExp = Math.max(aRe.isZero() ? Number.NEGATIVE_INFINITY : aRe.e, aIm.isZero() ? Number.NEGATIVE_INFINITY : aIm.e);
    const bExp = Math.max(bRe.isZero() ? Number.NEGATIVE_INFINITY : bRe.e, bIm.isZero() ? Number.NEGATIVE_INFINITY : bIm.e);
    if (Number.isFinite(aExp) && Number.isFinite(bExp) && aExp + bExp < MIN_E) return "under";
    const pr = aRe.mul(bRe).sub(aIm.mul(bIm));
    const pi = aRe.mul(bIm).add(aIm.mul(bRe));
    if (Number.isFinite(aExp) && Number.isFinite(bExp) && pr.isZero() && pi.isZero()) return "under";
    if (!pr.isFinite() || !pi.isFinite()) return "under";
    return { re: pr, im: pi };
  };

  const exactSum = (): { re: Decimal; im: Decimal; last: number } | "fallback" | "fail" => {
    if (N > 60) return "fallback";
    const reE = shortExact(x0);
    const imE = shortExact(y0);
    if (!reE || !imE) return "fallback";
    const z0 = align10(reE, imE);
    if (z0 === "over") return "fallback";
    if (z0.re === B0 && z0.im === B0) return { re: new Wc(0), im: new Wc(0), last: N };
    let p: C10 = z0;
    for (let i = 1; i < m; i += 1) {
      const next = mul10(p, z0);
      if (next === "over") return "fallback";
      p = next;
    }
    if (msd10(p) < MIN_E) return "fail";
    let accRe = new Wc(0);
    let accIm = new Wc(0);
    let last = m - step;
    for (let n = m; n <= N; n += step) {
      if (msd10(p) < MIN_E) break;
      const c = seriesCoefficient(fn, n);
      if (c) {
        // Guard digits match the conversion radius below (min(W, 240)): a shorter
        // division truncates the cubic of sin(0.004) by ~10^(−41), under that radius.
        const extra = Math.max(Math.min(W, 240), Math.min(240, c.d.toString().length + 8));
        const reT = termDec(p.re, p.e, c.n, c.d, Wc, extra);
        const imT = termDec(p.im, p.e, c.n, c.d, Wc, extra);
        if (n === m && reT === "under" && imT === "under") return "fail";
        if (reT === "under" || imT === "under") break;
        accRe = accRe.add(reT);
        accIm = accIm.add(imT);
        last = n;
      }
      if (n + step > N) break;
      let next: C10 | "over" = p;
      for (let s = 0; s < step; s += 1) {
        next = next === "over" ? "over" : mul10(next, z0);
      }
      if (next === "over") return "fallback";
      p = next;
    }
    return { re: accRe, im: accIm, last };
  };

  if (!rho0.isZero()) {
    const exact = exactSum();
    if (exact === "fail") return null;
    if (exact !== "fallback") {
      sumRe = exact.re;
      sumIm = exact.im;
      included = exact.last;
      exactPath = true;
      if (included < N) tail = provedTail(fn, included, rho);
    } else {
      const z2 = cmul(x0, y0, x0, y0);
      let pRe: Decimal;
      let pIm: Decimal;
      if (m === 1) {
        pRe = x0;
        pIm = y0;
      } else if (z2 === "under") return null;
      else if (m === 2) {
        pRe = z2.re;
        pIm = z2.im;
      } else {
        const z3 = cmul(z2.re, z2.im, x0, y0);
        if (z3 === "under") return null;
        pRe = z3.re;
        pIm = z3.im;
      }
      const stepBy = step === 1 ? { re: x0, im: y0 } : z2;
      if (stepBy === "under") return null;
      for (let n = m; n <= N; n += step) {
        const c = seriesCoefficient(fn, n);
        if (c) {
          const cw = new Wc(c.n.toString()).div(c.d.toString());
          if (!cw.isFinite()) return null;
          const tRe = pRe.mul(cw);
          const tIm = pIm.mul(cw);
          if ((n === m && tRe.isZero() && tIm.isZero() && (!pRe.isZero() || !pIm.isZero())) || !tRe.isFinite() || !tIm.isFinite()) return null;
          sumRe = sumRe.add(tRe);
          sumIm = sumIm.add(tIm);
        }
        if (n + step > N) break;
        const nxt = cmul(pRe, pIm, stepBy.re, stepBy.im);
        if (nxt === "under") {
          included = n;
          tail = provedTail(fn, n, rho);
          break;
        }
        pRe = nxt.re;
        pIm = nxt.im;
      }
    }
  }

  let trunc = new DU(0);
  if (tail === "under") {
    const mag = up(sumRe).add(up(sumIm));
    if (mag.isZero()) return null;
    const rel = mag.mul(new DU(`1e${-(P + 8)}`));
    if (!rel.isFinite() || rel.isZero()) return null;
    trunc = rel;
  } else if (!rho.isZero()) trunc = tail;

  const roundOf = (deg: number): Decimal | null => {
    if (exactPath || rho0.isZero()) return new DU(0);
    const leadPow = powUp(new DU(rho), deg);
    if (leadPow === "under") return null;
    const M = leadPow.mul(inv1mr);
    const out = new DU(10 * N + 20).mul(new DU(`1e${1 - W}`)).mul(M);
    return out.isFinite() ? out : null;
  };
  const roundRe = roundOf(mRe);
  const roundIm = splitImag ? roundOf(mIm) : roundRe;
  if (!roundRe || !roundIm) return null;
  const ERe = trunc.add(roundRe).add(propRe);
  const EIm = splitImag ? trunc.add(roundIm).add(propIm) : ERe;
  if (!ERe.isFinite() || !EIm.isFinite()) return null;
  const imZero = realLine || (imagLine && parity === "even");
  const reZero = imagLine && parity === "odd";
  const part = (s: Decimal, zero: boolean, E: Decimal): SeriesPart | null => {
    if (zero) return { v: new Bc(0), r: new DU(0) };
    const v = new Bc(s).add(0);
    if (!v.isFinite()) return null;
    let r = up(v).mul(new DU(`1e${1 - P}`)).add(E);
    if (exactPath) r = r.add(up(s).mul(new DU(`1e${1 - Math.min(W, 240)}`)).mul(8));
    if (!r.isFinite() || r.isZero()) return null;
    return { v, r };
  };
  const reP = part(sumRe, reZero, ERe);
  const imP = part(sumIm, imZero, EIm);
  if (!reP || !imP) return null;
  return { re: reP, im: imP, imZero, reZero };
}
