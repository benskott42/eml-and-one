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
 */
export type SeriesFn = "sin" | "sinh" | "tan" | "tanh" | "arctan" | "atanh" | "arcsin" | "cosm1" | "negcosm1";

export type SeriesPart = { v: Decimal; r: Decimal };
export type SeriesBall = {
  re: SeriesPart;
  im: SeriesPart;
  /** The imaginary part is exactly 0 on the whole rectangle (a real argument, or cos − 1 of an imaginary one). */
  imZero: boolean;
  /** The real part is exactly 0 on the whole rectangle (an odd function of an imaginary argument). */
  reZero: boolean;
};

const DU = Decimal.clone({ precision: 30, rounding: Decimal.ROUND_UP, minE: -9e15, maxE: 9e15 });
const DD = Decimal.clone({ precision: 30, rounding: Decimal.ROUND_DOWN, minE: -9e15, maxE: 9e15 });
const up = (w: Decimal.Value): Decimal => new DU(w).abs().add(0);
const MAX_TERMS = 4000;
/** wⁿ by repeated products in w's clone: each product rounds in that clone's direction, so ROUND_UP stays an upper bound. */
function powDir(w: Decimal, n: number): Decimal {
  let out = w.mul(1);
  for (let i = 1; i < n; i += 1) out = out.mul(w);
  return n === 0 ? w.div(w) : out;
}

type Ratio = { n: bigint; d: bigint };
const B0 = BigInt(0);
const B1 = BigInt(1);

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

/** The exact coefficient of zⁿ, or null when it is 0 (the wrong parity). */
export function seriesCoefficient(fn: SeriesFn, n: number): Ratio | null {
  if (fn === "cosm1" || fn === "negcosm1") {
    if (n < 2 || n % 2 !== 0) return null;
    const k = n / 2;
    const neg = (k % 2 === 1) !== (fn === "negcosm1");
    return { n: neg ? -B1 : B1, d: factorial(n) };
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
    case "tan":
    case "tanh": {
      const t = tangentNumber(k + 1);
      return { n: fn === "tanh" && alt ? -t : t, d: factorial(n) };
    }
  }
}

function lowestDegree(fn: SeriesFn): number {
  return fn === "cosm1" || fn === "negcosm1" ? 2 : 1;
}

/**
 * f on the rectangle [re.v ± re.r] + i[im.v ± im.r], as a ball at P digits. Null when the
 * rectangle reaches past |z| = 1/2 or the terms do not converge within MAX_TERMS.
 */
export function seriesEnclose(fn: SeriesFn, re: SeriesPart, im: SeriesPart, P: number): SeriesBall | null {
  const W = P + 20;
  const Wc = Decimal.clone({ precision: W, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
  const Bc = Decimal.clone({ precision: P, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
  if (!re.v.isFinite() || !im.v.isFinite() || !re.r.isFinite() || !im.r.isFinite()) return null;
  const x0 = new Wc(re.v);
  const y0 = new Wc(im.v);
  const realLine = y0.isZero() && im.r.isZero();
  const imagLine = x0.isZero() && re.r.isZero();
  const even = lowestDegree(fn) === 2;
  const m = lowestDegree(fn);
  const delta = up(re.r).add(up(im.r));
  const rho0 = up(x0).add(up(y0));
  const rho = rho0.add(delta);
  if (rho.gt("0.5")) return null;
  const oneMinusRho = new DD(1).sub(new DD(rho));
  if (!oneMinusRho.gt(0)) return null;
  const inv1mr = new DU(1).div(oneMinusRho);

  // (D) propagation.
  const rhoM1 = m === 1 ? new DU(1) : powDir(new DU(rho), m - 1);
  const prop = delta.mul(rhoM1).mul(m + 1).mul(inv1mr).mul(inv1mr);

  let sumRe = new Wc(0);
  let sumIm = new Wc(0);
  let N = m;
  let trunc = new DU(0);
  let roundErr = new DU(0);
  if (!rho0.isZero()) {
    // Stop once (T) is below 10^(−(P+8)) of the smallest the lead term can be, |c_m|(ρ0/2)^m, or of (D).
    const lead = powDir(new DD(rho0).div(2), m).div(even ? 2 : 1);
    const floor = Decimal.max(lead, new DD(prop)).mul(new DD(`1e${-(P + 8)}`));
    let tailPow = powDir(new DU(rho), m + 1); // ρ^{N+1}
    const step = 2;
    while (tailPow.mul(inv1mr).gt(floor)) {
      N += step;
      tailPow = tailPow.mul(rho).mul(rho);
      if (N > MAX_TERMS) return null;
    }
    trunc = tailPow.mul(inv1mr);
    // p_N(z0), term by term.
    const z2re = x0.mul(x0).sub(y0.mul(y0));
    const z2im = x0.mul(y0).mul(2);
    let pRe = even ? z2re : x0;
    let pIm = even ? z2im : y0;
    for (let n = m; n <= N; n += step) {
      const c = seriesCoefficient(fn, n);
      if (c) {
        const cw = new Wc(c.n.toString()).div(c.d.toString());
        sumRe = sumRe.add(pRe.mul(cw));
        sumIm = sumIm.add(pIm.mul(cw));
      }
      const nRe = pRe.mul(z2re).sub(pIm.mul(z2im));
      const nIm = pRe.mul(z2im).add(pIm.mul(z2re));
      pRe = nRe;
      pIm = nIm;
    }
    // (R) rounding.
    const M = powDir(new DU(rho), m).mul(inv1mr);
    roundErr = new DU(10 * N + 20).mul(new DU(`1e${1 - W}`)).mul(M);
  }
  const E = trunc.add(roundErr).add(prop);
  const imZero = realLine || (imagLine && even);
  const reZero = imagLine && !even;
  const part = (s: Decimal, zero: boolean): SeriesPart => {
    if (zero) return { v: new Bc(0), r: new DU(0) };
    const v = new Bc(s).add(0);
    // (B) one ulp at P digits, plus E.
    return { v, r: up(v).mul(new DU(`1e${1 - P}`)).add(E) };
  };
  return { re: part(sumRe, reZero), im: part(sumIm, imZero), imZero, reZero };
}
