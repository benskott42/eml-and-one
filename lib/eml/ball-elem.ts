import Decimal from "decimal.js";

/**
 * Elementary functions for the ball engine's centers, in binary fixed point on
 * bigint (docs/design/ball-engine.md §5, speed). decimal.js's exp and atan cost
 * most of a ball walk at 120–500 digits; these are the same functions at a
 * fraction of the cost.
 *
 * Only the centers come from here. The engine's radii charge each center a
 * rounding allowance (exp: 8 ulps of its magnitude, ln: one ulp plus 10^(2−P),
 * cos/sin: 10^(2−P), atan2: 4·10^(2−P)), and every function below is accurate
 * to far less: the result, before its final rounding to the caller's
 * constructor, is within 2^(−T) relative (exp) or absolute (ln, cos, sin, atan2,
 * with ln also relative past 1) of the true value, where T is the constructor's
 * precision plus 4 digits, in bits. The bound for each function is derived in
 * its comment, and check 182 compares every function with decimal.js at a wider
 * precision. Arguments outside the ranges handled here return null, and the
 * caller uses decimal.js as before.
 *
 * Fixed point: a bigint X stands for X / 2^W. Each truncating operation (a
 * product shifted right, a quotient) is off by less than one unit 2^(−W).
 */

const LOG2_10 = 3.321928094887362;
const B0 = BigInt(0);
const B1 = BigInt(1);
const B2 = BigInt(2);

const bigAbs = (x: bigint): bigint => (x < B0 ? -x : x);

const pow10Cache = new Map<number, bigint>();
function pow10(n: number): bigint {
  let p = pow10Cache.get(n);
  if (p === undefined) {
    p = BigInt(10) ** BigInt(n);
    if (pow10Cache.size > 4096) pow10Cache.clear();
    pow10Cache.set(n, p);
  }
  return p;
}

/** The coefficient and power of ten of a finite Decimal: |x| = c · 10^k. */
function coeffOf(x: Decimal): { c: bigint; k: number } {
  const d = (x as unknown as { d: number[] }).d;
  let s = String(d[0]);
  for (let i = 1; i < d.length; i += 1) s += String(10_000_000 + (d[i] as number)).slice(1);
  return { c: BigInt(s), k: x.e - s.length + 1 };
}

/** x · 2^W · 10^shift, truncated toward 0 (error under one unit). */
function toFixed(x: Decimal, W: number, shift = 0): bigint {
  if (x.isZero()) return B0;
  // When |x| * 10^shift * 2^W < 1, the truncated integer is 0; skip allocating huge pow10(-k).
  if (x.e + shift < -(Math.ceil(W / LOG2_10) + 2)) return B0;
  const { c, k: k0 } = coeffOf(x);
  const k = k0 + shift;
  let m = k >= 0 ? (c * pow10(k)) << BigInt(W) : (c << BigInt(W)) / pow10(-k);
  if (x.isNeg()) m = -m;
  return m;
}

/** X / 2^W as a Decimal of constructor C, times 10^tenExp, rounded once to C's precision. */
function fromFixed(X: bigint, W: number, C: Decimal.Constructor, tenExp = 0): Decimal {
  if (X === B0) return new C(0);
  const neg = X < B0;
  const a = neg ? -X : X;
  // a / 2^W has about (bits − W)·log10 2 integer digits; keep precision + 4 significant digits.
  const intDigits = Math.floor((bitLength(a) - W) / LOG2_10);
  const D = C.precision + 4 - intDigits;
  const N = D >= 0 ? (a * pow10(D)) >> BigInt(W) : (a >> BigInt(W)) / pow10(-D);
  // One rounding: the digits of N are already within one unit of a, a unit far below C's last place.
  return new C(`${neg ? "-" : ""}${N.toString()}e${tenExp - D}`).toSignificantDigits(C.precision);
}

/** Working bits for constructor precision p: T = p + 4 digits, plus `guard` bits. */
function bitsFor(p: number, guard: number): number {
  return Math.ceil((p + 4) * LOG2_10) + guard;
}

function bitLength(n: bigint): number {
  if (n === B0) return 0;
  const h = n.toString(16);
  const top = parseInt(h[0]!, 16);
  return (h.length - 1) * 4 + (32 - Math.clz32(top));
}

/** floor(sqrt(n)) for n ≥ 0. */
export function isqrt(n: bigint): bigint {
  if (n < B2) return n;
  const bits = bitLength(n);
  if (bits <= 1200) {
    // A start above sqrt(n), from the top bits: n < (top + 1)·2^shift, so
    // sqrt(n) < sqrt(top + 1)·2^(shift/2); the float sqrt is padded well past its rounding.
    // Newton from above decreases to floor(sqrt(n)).
    let shift = Math.max(0, bits - 100);
    if (shift % 2) shift += 1;
    const top = Number(n >> BigInt(shift)) + 1;
    let x = (BigInt(Math.ceil(Math.sqrt(top) * (1 + 1e-12))) + B1) << BigInt(shift / 2);
    for (;;) {
      const y = (x + n / x) >> B1;
      if (y >= x) return x;
      x = y;
    }
  }
  // Iterative precision-doubling Newton from ~50 bits to full width: avoids full-width
  // divisions on the early steps while keeping the exact floor(sqrt(n)) result.
  const halfBits = (bits + 1) >> 1;
  const shifts: number[] = [];
  let target = halfBits;
  while (target > 48) {
    const prev = (target >> 1) + 3;
    shifts.push(target - prev);
    target = prev;
  }
  const totalShift = halfBits - target;
  const initShift = 2 * totalShift;
  const topN = n >> BigInt(initShift);
  const topBits = bits - initShift;
  let s0 = Math.max(0, topBits - 50);
  if (s0 % 2) s0 += 1;
  const topVal = Number(topN >> BigInt(s0)) + 1;
  let x = (BigInt(Math.ceil(Math.sqrt(topVal) * (1 + 1e-12))) + B1) << BigInt(s0 / 2);
  for (;;) {
    const y = (x + topN / x) >> B1;
    if (y >= x) break;
    x = y;
  }
  let remShift = totalShift;
  for (let i = shifts.length - 1; i >= 0; i -= 1) {
    const step = shifts[i]!;
    remShift -= step;
    x = (x + B1) << BigInt(step);
    const sub = remShift === 0 ? n : n >> BigInt(2 * remShift);
    x = (x + sub / x) >> B1;
  }
  while (x * x > n) x -= B1;
  return x;
}

/**
 * Exact hypot(x, y) = sqrt(x² + y²) rounded to B's precision with ROUND_HALF_UP,
 * bit-identical to B.hypot(x, y) without decimal.js's O(P²) decimal long-division sqrt.
 */
export function fastHypot(x: Decimal, y: Decimal, B: Decimal.Constructor): Decimal {
  if (!x.isFinite() || !y.isFinite()) return B.hypot(x, y);
  if (y.isZero()) return new B(x).abs();
  if (x.isZero()) return new B(y).abs();
  if (B.rounding !== Decimal.ROUND_HALF_UP) return B.hypot(x, y);
  const ax = x.abs();
  const ay = y.abs();
  const swap = ay.e > ax.e || (ay.e === ax.e && ay.gt(ax));
  const a = swap ? ay : ax;
  const b = swap ? ax : ay;
  const P = B.precision;
  if (Math.abs(a.e) > 1e14) return B.hypot(x, y);
  // When b²/(2a) < 10^(−5) ulp of a and a already fits in P digits, sqrt(a² + b²) rounds to a.
  if (2 * (b.e - a.e) < -(P + 6) && a.sd() <= P) return new B(a);
  if (a.sd() > P + 20 || b.sd() > P + 20) return B.hypot(x, y);
  const ca = coeffOf(a);
  const cb = coeffOf(b);
  const k = Math.min(ca.k, cb.k);
  if (ca.k - k > 2 * P + 20 || cb.k - k > 2 * P + 20) return B.hypot(x, y);
  const A = ca.k === k ? ca.c : ca.c * pow10(ca.k - k);
  const Bi = cb.k === k ? cb.c : cb.c * pow10(cb.k - k);
  const N = A * A + Bi * Bi;
  let e = a.e;
  const expShift = a.e + 1 - k;
  if (N >= pow10(2 * expShift)) e = a.e + 1;
  const s = P - 1 - (e - k);
  // floor(2·sqrt(N)·10^s) = isqrt(floor(4·N·10^(2s))); odd iff fractional part ≥ 1/2 (ROUND_HALF_UP).
  const q2 = s >= 0 ? isqrt((N * pow10(2 * s)) << B2) : isqrt((N << B2) / pow10(-2 * s));
  const rounded = (q2 + B1) >> B1;
  return new B(`${rounded.toString()}e${e - P + 1}`);
}

// ---- constants, cached per working width (rounded up to 64 bits) ----

const constCache = new Map<number, { ln2: bigint; ln10: bigint; pi: bigint }>();

/**
 * 2·atanh(1/n)·2^W: Σ 2/((2i+1)·n^(2i+1)). Each power is one floor division of the
 * previous (≤ 1 unit), each term one more: the sum is within 2·(terms + 1) units.
 */
function atanhInv(n: number, W: number): bigint {
  const N = BigInt(n);
  const N2 = N * N;
  let p = (B1 << BigInt(W)) / N;
  let sum = B0;
  for (let i = 1; p !== B0; i += 2) {
    sum += p / BigInt(i);
    p /= N2;
  }
  return sum * B2;
}

/** atan(1/n)·2^W: Σ (−1)^i/((2i+1)·n^(2i+1)), within 2·(terms + 1) units. */
function atanInv(n: number, W: number): bigint {
  const N = BigInt(n);
  const N2 = N * N;
  let p = (B1 << BigInt(W)) / N;
  let sum = B0;
  let sign = true;
  for (let i = 1; p !== B0; i += 2) {
    sum += sign ? p / BigInt(i) : -(p / BigInt(i));
    sign = !sign;
    p /= N2;
  }
  return sum;
}

/**
 * ln 2, ln 10 and π at W bits, each within 2 units. They are computed at W + 32 bits,
 * where the series' errors (under 2^12 units for any width used here, times the small
 * multipliers 3 and 16) stay below 2^20 units, then shifted down (one more unit).
 */
function constants(Wneed: number): { ln2: bigint; ln10: bigint; pi: bigint; W: number } {
  const W = Math.ceil(Wneed / 64) * 64;
  let c = constCache.get(W);
  if (!c) {
    const G = W + 32;
    const ln2G = atanhInv(3, G);
    const ln10G = ln2G * BigInt(3) + atanhInv(9, G);
    const piG = atanInv(5, G) * BigInt(16) - atanInv(239, G) * BigInt(4);
    const sh = BigInt(32);
    c = { ln2: ln2G >> sh, ln10: ln10G >> sh, pi: piG >> sh };
    if (constCache.size > 64) constCache.clear();
    constCache.set(W, c);
  }
  return { ...c, W };
}

/** A constant at exactly W bits from one cached at Wc ≥ W bits (one more unit). */
const narrow = (v: bigint, Wc: number, W: number): bigint => (Wc === W ? v : v >> BigInt(Wc - W));

// ---- exp ----

/** Largest |x| handled here; past it decimal.js decides overflow and underflow as before. */
const EXP_MAX_ARG = 1e12;

/**
 * e^x as a Decimal of constructor C, within 2^(−T) relative before the final rounding,
 * or null outside |x| ≤ 10^12.
 *
 * x = k·ln 10 + r with k = round(x / ln 10), so e^x = 10^k · e^r and |r| ≤ 1.16. Then
 * e^r = (e^(r/2^s))^(2^s), s = 16, with e^t by its Taylor series. Error, in units of
 * 2^(−W), W = T + bits(|k|) + 40:
 *   - r: x within 1 unit, k·ln 10 within 2|k| + 1 units, so δr ≤ 2|k| + 3. It enters
 *     e^r as a relative error of about δr·2^(−W) ≤ 2^(bits(k) + 2 − W).
 *   - t = r / 2^s: 1 unit. Taylor: each term one product and one division (2 units),
 *     at most 80 terms, and the tail below 1 unit: under 200 units, relative to
 *     e^t ≥ 1/2, so 400 units relative.
 *   - Each squaring doubles the relative error and adds 1 unit / y ≤ 4 units relative
 *     (y ≥ e^(−1.17) > 1/4). After s squarings: 2^s·(400 + 4) units relative.
 * The sum is under 2^(s + 9) + 2^(bits(k) + 2) ≤ 2^(bits(k) + 26) units, i.e. 2^(−T − 14).
 */
const SMALL_BIG: bigint[] = Array.from({ length: 320 }, (_, i) => BigInt(i));
const D_1_25 = new Decimal("1.25");
const D_0_75 = new Decimal("0.75");

export function fastExp(x: Decimal, C: Decimal.Constructor): Decimal | null {
  if (!x.isFinite()) return null;
  if (x.isZero() || x.e < -(C.precision + 10)) return new C(1);
  if (x.e > 12 || (x.e === 12 && x.abs().gt(EXP_MAX_ARG))) return null;
  const smallArg = x.e < 0; // |x| < 1 < ln(10)/2, so k = 0
  const kGuess = smallArg ? 0 : Math.round(x.toNumber() / Math.LN10);
  const kBits = smallArg ? 1 : Math.ceil(Math.log2(Math.abs(kGuess) + 2));
  const targetHalvings = C.precision <= 520 ? 20 : 28;
  const W = bitsFor(C.precision, kBits + targetHalvings + 28);
  const sh = BigInt(W);
  let r: bigint;
  let k = 0;
  if (smallArg) {
    r = toFixed(x, W);
  } else {
    const consts = constants(W);
    const ln10 = narrow(consts.ln10, consts.W, W);
    const X = toFixed(x, W);
    // k = round(X / ln10) from the fixed values (any integer k near x/ln10 is valid).
    const kBig = (X * B2 + (X < B0 ? -ln10 : ln10)) / (ln10 * B2);
    r = X - kBig * ln10;
    k = Number(kBig);
    if (!Number.isSafeInteger(k)) return null;
  }
  const rAbsBits = r === B0 ? 0 : bitLength(bigAbs(r));
  const alreadySmall = Math.max(0, W - rAbsBits);
  const halvings = Math.max(0, targetHalvings - alreadySmall);
  const one = B1 << sh;
  const t = halvings > 0 ? r >> BigInt(halvings) : r;
  const negT = t < B0;
  const tAbs = negT ? -t : t;
  let term = one;
  let sum = one;
  let drop = 0;
  let tCur = tAbs;
  let curSh = sh;
  for (let n = 1; n < 300; n += 1) {
    term = (term * tCur) >> curSh;
    term /= SMALL_BIG[n]!;
    if (term === B0) break;
    sum += negT && (n & 1) === 1 ? -term : term;
    if ((n & 3) === 0 && W > 300) {
      const tb = bitLength(term);
      const wantDrop = W - tb - 32;
      if (wantDrop > drop + 64 && wantDrop < W - 64) {
        drop = wantDrop;
        tCur = tAbs >> BigInt(drop);
        curSh = BigInt(W - drop);
      }
    }
  }
  for (let j = 0; j < halvings; j += 1) sum = (sum * sum) >> sh;
  return fromFixed(sum, W, C, k);
}

// ---- ln ----

/**
 * ln h for finite h > 0, as a Decimal of constructor C, within 2^(−T)·max(1, |ln h|)
 * before the final rounding, or null for h ≤ 0 or non-finite.
 *
 * h = m·10^e with m in [1, 10), m = 2^j·y with y in [0.75, 1.5) (or y = h directly when
 * h is already in (0.75, 1.25)), and ln h = e·ln 10 + j·ln 2 + 2^q · 2·atanh((u − 1)/(u + 1))
 * with u = y^(1/2^q) and q chosen so |u − 1| < 2^(−targetRoots).
 * Error, in units of 2^(−W), W = T + bits(|e|) + targetRoots + 24:
 *   - e·ln 10 + j·ln 2: 2|e| + 6 units.
 *   - y: 1 unit; q roots contribute at most 2^(q + 1) units.
 *   - the quotient and odd series, scaled by 2^(q + 1): under 2^(q + 10) units.
 * The sum is under 2^(targetRoots + 11) + 2^(bits(e) + 2) units, i.e. 2^(−T − 12) absolute.
 */
export function fastLn(h: Decimal, C: Decimal.Constructor): Decimal | null {
  if (!h.isFinite() || h.lte(0)) return null;
  const nearOne = (h.e === 0 && h.lt(D_1_25)) || (h.e === -1 && h.gt(D_0_75));
  const e = nearOne ? 0 : h.e;
  const eBits = e === 0 ? 1 : Math.ceil(Math.log2(Math.abs(e) + 2));
  const targetRoots = C.precision <= 140 ? 8 : 10;
  const W = bitsFor(C.precision, eBits + targetRoots + 24);
  const sh = BigInt(W);
  const one = B1 << sh;
  let m = toFixed(h, W, -e); // in [1, 10) · 2^W (or (0.75, 1.25) · 2^W when nearOne)
  let j = 0;
  if (!nearOne) {
    while (m >= one << B1) {
      m >>= B1;
      j += 1;
    }
    if (m >= one + (one >> B1)) {
      m >>= B1;
      j += 1;
    }
  }
  let y = m;
  const diffBits = y === one ? 0 : bitLength(bigAbs(y - one));
  const alreadySmall = Math.max(0, W - diffBits);
  const roots = Math.max(0, targetRoots - alreadySmall);
  for (let i = 0; i < roots; i += 1) y = isqrt(y << sh);
  const negU = y < one;
  const u = ((negU ? one - y : y - one) << sh) / (y + one);
  const u2 = (u * u) >> sh;
  let p = u;
  let sum = B0;
  for (let n = 1; p !== B0 && n < 4000; n += 2) {
    sum += p / (n < 320 ? SMALL_BIG[n]! : BigInt(n));
    p = (p * u2) >> sh;
  }
  if (negU) sum = -sum;
  let total = (sum * B2) << BigInt(roots);
  if (e !== 0 || j !== 0) {
    const consts = constants(W);
    if (e !== 0) total += BigInt(e) * narrow(consts.ln10, consts.W, W);
    if (j !== 0) total += BigInt(j) * narrow(consts.ln2, consts.W, W);
  }
  return fromFixed(total, W, C);
}

// ---- cos and sin ----

const TRIG_HALVINGS = 10;
/** Largest angle exponent handled here (|θ| < 10^(TRIG_MAX_E + 1)); past it decimal.js as before. */
const TRIG_MAX_E = 600;

/**
 * cos t and sin t at W bits for |t| ≤ π/4 + 1 unit, each within 2^(2s + 10) units.
 * Taylor at t / 2^s (each term 2 units, about 60 terms, both series under 2^8 units),
 * then s double-angle steps: errors e' ≤ 2(|c| + |s|)·e + 3 ≤ 3e + 3, so after s steps
 * under 3^s·(2^8 + 3) < 2^(1.6s + 9) units.
 */
function cosSinFixed(t: bigint, W: number): { c: bigint; s: bigint } {
  const sh = BigInt(W);
  const one = B1 << sh;
  const h = t >> BigInt(TRIG_HALVINGS);
  const h2 = (h * h) >> sh;
  let c = one;
  let s = h;
  let ct = one;
  let st = h;
  for (let n = 1; n < 400 && (ct !== B0 || st !== B0); n += 1) {
    ct = -((ct * h2) >> sh) / BigInt((2 * n - 1) * (2 * n));
    st = -((st * h2) >> sh) / BigInt(2 * n * (2 * n + 1));
    c += ct;
    s += st;
  }
  for (let j = 0; j < TRIG_HALVINGS; j += 1) {
    const c2 = (c * c - s * s) >> sh;
    const s2 = (c * s * B2) >> sh;
    c = c2;
    s = s2;
  }
  return { c, s };
}

/** The angle's quadrant reduction at W bits: θ = q·π/2 + r, |r| ≤ π/4 + 1 unit. */
function reduceAngle(T: bigint, halfPi: bigint): { r: bigint; q: number } {
  const qBig = (T * B2 + (T < B0 ? -halfPi : halfPi)) / (halfPi * B2);
  const r = T - qBig * halfPi;
  const q = Number(((qBig % BigInt(4)) + BigInt(4)) % BigInt(4));
  return { r, q };
}

/**
 * cos θ and sin θ as Decimals of constructor C, each within 2^(−T) absolute before the
 * final rounding, or null when θ is 0 or |θ| ≥ 10^601.
 *
 * θ = q·π/2 + r at W = T + bits(θ) + 2·10 + 32 bits: π/2 within 2 units, times |q| ≤
 * 2^bits(θ), so r is within 2^(bits(θ) + 2) units; with cosSinFixed's 2^(2s + 10) the
 * total is under 2^(bits(θ) + 31) units, i.e. 2^(−T − 1) absolute even before W's
 * extra bits are counted. The quadrant swaps and negates exactly.
 */
export function fastCosSin(theta: Decimal, C: Decimal.Constructor): { c: Decimal; s: Decimal } | null {
  if (!theta.isFinite() || theta.isZero() || theta.e > TRIG_MAX_E) return null;
  if (theta.e < -(C.precision + 10)) return { c: new C(1), s: new C(theta) };
  const thetaBits = Math.max(1, Math.ceil((theta.e + 1) * LOG2_10) + 1);
  const W = bitsFor(C.precision, thetaBits + 2 * TRIG_HALVINGS + 32);
  const consts = constants(W);
  const halfPi = narrow(consts.pi, consts.W, W) >> B1;
  const T = toFixed(theta, W);
  const { r, q } = reduceAngle(T, halfPi);
  const { c, s } = cosSinFixed(r, W);
  const [cq, sq] = q === 0 ? [c, s] : q === 1 ? [-s, c] : q === 2 ? [-c, -s] : [s, -c];
  return { c: fromFixed(cq, W, C), s: fromFixed(sq, W, C) };
}

// ---- atan2 ----

const S20 = Decimal.clone({ precision: 20, rounding: Decimal.ROUND_HALF_EVEN, minE: -9e15, maxE: 9e15 });

/** The double d exactly, at W bits (d is m·2^ex with an integer m below 2^53). */
function doubleToFixed(d: number, W: number): bigint {
  if (d === 0) return B0;
  const buf = new DataView(new ArrayBuffer(8));
  buf.setFloat64(0, d);
  const hi = buf.getUint32(0);
  const lo = buf.getUint32(4);
  const expBits = (hi >>> 20) & 0x7ff;
  let mant = (BigInt(hi & 0xfffff) << BigInt(32)) | BigInt(lo);
  let ex: number;
  if (expBits === 0) ex = -1074;
  else {
    mant |= B1 << BigInt(52);
    ex = expBits - 1075;
  }
  const shift = W + ex;
  let v = shift >= 0 ? mant << BigInt(shift) : mant >> BigInt(-shift);
  if (d < 0) v = -v;
  return v;
}

/**
 * atan2(y, x) as a Decimal of constructor C, within 2^(−T) absolute before the final
 * rounding, or null when a part is 0 or not finite, or the float seed is unusable.
 *
 * Both parts are scaled by the same power of ten so the larger is in [1, 10) (the angle
 * does not change). θ₀ = Math.atan2 of their doubles, exactly at W bits, and
 * tan(θ − θ₀) = (Y cos θ₀ − X sin θ₀)/(X cos θ₀ + Y sin θ₀) exactly, since
 * Y = |z| sin θ and X = |z| cos θ. With |θ − θ₀| under 2^(−30) (checked), θ − θ₀ is the
 * principal atan of that quotient, by its odd series. Error, in units, W = T + 48:
 *   - X, Y: 1 unit each; cos θ₀, sin θ₀: 2^(2s + 10 + 2) units (as fastCosSin, θ₀ < 4).
 *   - numerator and denominator: under 2·10·(2^32 + 1) + 4 units, |X|,|Y| < 10; the
 *     denominator is |z|·cos(θ − θ₀) ≥ 0.99, so the quotient is within 2^37 units.
 *   - the series: each term 3 units, a handful of terms.
 * θ is within 2^38 units, i.e. 2^(−T − 10) absolute. A result whose sign does not match
 * y's (a seed on the wrong side of the cut) returns null.
 */
export function fastAtan2(y: Decimal, x: Decimal, C: Decimal.Constructor): Decimal | null {
  if (!y.isFinite() || !x.isFinite() || y.isZero() || x.isZero()) return null;
  const top = Math.max(y.e, x.e);
  // A part far below the other (under 10^(−280) of it) seeds as a zero of its own sign:
  // the seed is then 0, ±π/2 or ±π, and the correction below is that tiny ratio.
  const seedOf = (v: Decimal): number => (v.e - top < -280 ? (v.isNeg() ? -0 : 0) : new S20(v).times(`1e${-top}`).toNumber());
  const ys = seedOf(y);
  const xs = seedOf(x);
  if (!Number.isFinite(ys) || !Number.isFinite(xs)) return null;
  // y negligible beside a positive x: atan(y/x) = (y/x)·(1 − (y/x)²/3 + …), and
  // |y/x| < 10^(y.e − x.e + 1), so y/x is within a relative (y/x)² < 10^(−precision − 10).
  if (!x.isNeg() && 2 * (y.e - x.e + 1) < -(C.precision + 10)) return new C(y).div(new C(x));
  const seed = Math.atan2(ys, xs);
  const W = bitsFor(C.precision, 48);
  const consts = constants(W + 4 + 2 * TRIG_HALVINGS);
  const sh = BigInt(W);
  const Y = toFixed(y, W, -top);
  const X = toFixed(x, W, -top);
  const th0 = doubleToFixed(seed, W);
  // cos θ₀, sin θ₀ at W bits: reduce by π/2 as fastCosSin does (θ₀ within [−π, π]).
  const halfPi = narrow(consts.pi, consts.W, W) >> B1;
  const { r, q } = reduceAngle(th0, halfPi);
  const cs = cosSinFixed(r, W);
  const [c, s] = q === 0 ? [cs.c, cs.s] : q === 1 ? [-cs.s, cs.c] : q === 2 ? [-cs.c, -cs.s] : [cs.s, -cs.c];
  const num = (Y * c - X * s) >> sh;
  const den = (X * c + Y * s) >> sh;
  if (den <= B0) return null;
  const t = (num << sh) / den;
  // |t| < 2^(−30): the seed is good to far better than that unless something degenerated.
  if (bigAbs(t) > B1 << BigInt(W - 30)) return null;
  const t2 = (t * t) >> sh;
  let p = t;
  let sum = B0;
  let sign = true;
  for (let n = 1; p !== B0 && n < 400; n += 2) {
    sum += sign ? p / BigInt(n) : -(p / BigInt(n));
    sign = !sign;
    p = (p * t2) >> sh;
  }
  const theta = th0 + sum;
  if (theta === B0 || theta < B0 !== y.isNeg()) return null;
  return fromFixed(theta, W, C);
}

// ---- memo ----

/**
 * Results by constructor, function and argument. The functions above and decimal.js's
 * are deterministic in (argument, constructor precision and rounding), and Decimals are
 * immutable, so a repeat returns the same value the computation would. The key keeps
 * the sign (−0) and every digit.
 */
const MEMO_LIMIT = 16384;
const memoByCtor = new WeakMap<Decimal.Constructor, Map<string, unknown>>();
const refByCtor = new WeakMap<Decimal.Constructor, Map<string, WeakMap<Decimal, unknown>>>();

function argKey(x: Decimal): string {
  const raw = x as unknown as { s: number; e: number; d: number[] | null };
  if (!raw.d) return raw.s ? (raw.s < 0 ? "-Inf" : "+Inf") : "NaN";
  return `${raw.s < 0 ? "-" : "+"}${raw.e}:${raw.d.join(",")}`;
}

export function memoElem1<T>(C: Decimal.Constructor, tag: string, arg: Decimal, compute: () => T): T {
  let byTag = refByCtor.get(C);
  if (!byTag) {
    byTag = new Map();
    refByCtor.set(C, byTag);
  }
  let refs = byTag.get(tag);
  if (!refs) {
    refs = new WeakMap();
    byTag.set(tag, refs);
  }
  const refHit = refs.get(arg);
  if (refHit !== undefined) return refHit as T;
  let m = memoByCtor.get(C);
  if (!m) {
    m = new Map();
    memoByCtor.set(C, m);
  }
  const key = `${tag}|${argKey(arg)}@${(arg.constructor as Decimal.Constructor).precision}`;
  if (m.has(key)) {
    const hit = m.get(key) as T;
    refs.set(arg, hit);
    return hit;
  }
  const v = compute();
  if (m.size >= MEMO_LIMIT) m.clear();
  m.set(key, v);
  refs.set(arg, v);
  return v;
}

export function memoElem<T>(C: Decimal.Constructor, tag: string, args: Decimal[], compute: () => T): T {
  let m = memoByCtor.get(C);
  if (!m) {
    m = new Map();
    memoByCtor.set(C, m);
  }
  let key = tag;
  for (let i = 0; i < args.length; i += 1) {
    const a = args[i]!;
    key += "|" + argKey(a) + "@" + (a.constructor as Decimal.Constructor).precision;
  }
  if (m.has(key)) return m.get(key) as T;
  const v = compute();
  if (m.size >= MEMO_LIMIT) m.clear();
  m.set(key, v);
  return v;
}
