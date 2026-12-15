/**
 * Proofs that one part of a circuit's value is exactly 0, for a printed part the ball
 * could only bound (4i + 0.5i printed "(0 to 475 digits) + 4.5i").
 *
 * This reads no digits near 0. Each node's real and imaginary part is written as a
 * polynomial with rational coefficients over atoms, each atom one definite real number:
 * a part nothing more is known about, e^a, cos b, sin b, or 1/m. A part is proved 0
 * only when its polynomial has no terms, so e·(−1) + 1·e cancels and e − 2.718… does not.
 * The statements used are about what the circuit stands for: an exact point the walk
 * already holds, a Lean-proved operation word (ball-engine.ts OP_WORDS), a built sum or
 * difference, exp of a node (with e^{i·kθ} = (e^{iθ})^k for small integer k), principal
 * sqrt off (−∞, 0] (with sqrt(conj z) = conj(sqrt z)), ln on |z| = 1 (including unit
 * quotients whose divisor excludes 0), and a library meaning f(arg) with the identity of
 * f on the real or imaginary axis. A quotient part that is a rational multiple of a
 * non-rational modulus is that rational when the divisor's ball excludes 0, which is what
 * makes 2/(e^{iθ}+1) have real part 1. A rule that needs a sign or a size reads it from a
 * ball that keeps away from the boundary.
 *
 * The answer never changes a ball, so no gate reads a zero from here.
 */

/** n/d with d > 0. */
export type Rat = { n: bigint; d: bigint };
/** Monomial (atom numbers, sorted, joined by ".") to its nonzero coefficient. Empty is 0. */
export type Poly = ReadonlyMap<string, Rat>;
/** null: nothing is said about the part. */
export type Known = { re: Poly | null; im: Poly | null };

/** What a ball proves about one part of a node, over every candidate. */
export type PartBound = {
  /** The exact point every candidate holds, or null. */
  exact: Rat | null;
  /** 1 above 0, −1 below 0, 0 when the ball does not decide. */
  sign: -1 | 0 | 1;
  /** False when the ball keeps away from 0, so no fact may say this part is 0. */
  mayBeZero: boolean;
  /** |part| ≤ 1, |part| < 1, and |part| > 1, each on the whole ball. All false when it straddles 1. */
  leOne: boolean;
  ltOne: boolean;
  gtOne: boolean;
};
/** `imOnly`: a series shortcut, where only a 0 imaginary part may be claimed. */
export type NodeBound = { re: PartBound; im: PartBound; imOnly?: boolean };

export type Source =
  | { op: "add" | "sub" | "mul" | "div"; a: number; b: number }
  | { op: "neg" | "sq" | "double" | "half" | "inv" | "sqrt" | "abs"; a: number }
  | { op: "pow"; a: number; b: number }
  | { op: "exp" | "ln" | "sin" | "cos" | "tan" | "sinh" | "cosh" | "tanh" | "asin" | "acos" | "atan" | "asinh" | "acosh" | "atanh"; a: number };

const B0 = BigInt(0);
const B1 = BigInt(1);
const B2 = BigInt(2);
/** A coefficient past this many bits, or a polynomial past this many terms, is not carried. */
const BITS = 8000;
const TERMS = 48;
const DEGREE = 16;

function gcd(a: bigint, b: bigint): bigint {
  let x = a < B0 ? -a : a;
  let y = b < B0 ? -b : b;
  while (y !== B0) [x, y] = [y, x % y];
  return x;
}
function rat(n: bigint, d: bigint): Rat | null {
  if (d === B0) return null;
  if (d < B0) [n, d] = [-n, -d];
  const g = gcd(n, d) || B1;
  n /= g;
  d /= g;
  return n.toString(2).length > BITS || d.toString(2).length > BITS ? null : { n, d };
}

const ZERO: Poly = new Map();
const constant = (r: Rat): Poly => (r.n === B0 ? ZERO : new Map([["", r]]));
const ONE = constant({ n: B1, d: B1 });
const isZero = (p: Poly | null): boolean => p !== null && p.size === 0;
/** The rational a polynomial is, or null when it has an atom. */
function value(p: Poly | null): Rat | null {
  if (!p || p.size > 1) return null;
  if (p.size === 0) return { n: B0, d: B1 };
  return p.get("") ?? null;
}

/**
 * The rational c with p − c·m reducing to the empty polynomial, or null.
 * c is p[μ] / m[μ] for one monomial μ of m. m is already non-rational.
 * Multiplication and addition apply the sin² reduction.
 */
function rationalMultiple(p: Poly, m: Poly): Rat | null {
  if (m.size === 0 || value(m)) return null;
  let mu = "";
  let mc: Rat | null = null;
  for (const [mon, coeff] of m) {
    mu = mon;
    mc = coeff;
    break;
  }
  if (!mc || mc.n === B0) return null;
  const pc = p.get(mu);
  if (!pc) return null;
  const c = rat(pc.n * mc.d, pc.d * mc.n);
  if (!c) return null;
  const diff = add(p, neg(mul(constant(c), m)));
  return diff && isZero(diff) ? c : null;
}

function add(a: Poly | null, b: Poly | null): Poly | null {
  if (!a || !b) return null;
  const out = new Map(a);
  for (const [m, c] of b) {
    const had = out.get(m);
    const sum = had ? rat(had.n * c.d + c.n * had.d, had.d * c.d) : c;
    if (!sum) return null;
    if (sum.n === B0) out.delete(m);
    else out.set(m, sum);
  }
  return out.size > TERMS ? null : out;
}
const neg = (a: Poly | null): Poly | null => (a ? new Map([...a].map(([m, c]) => [m, { n: -c.n, d: c.d }])) : null);

/**
 * sin b and cos b of one real b: atom id of sin → atom id of cos. sin² = 1 − cos² holds for
 * every real b, so a monomial with two sines of one angle is rewritten, and a polynomial
 * that reduces to no terms is 0. Set up afresh by each knownParts call.
 */
let pythagoras = new Map<string, string>();

/** coefficient × the atoms (sorted ids) added into `out`, with sin² reduced. False when too large. */
function addMonomial(out: Map<string, Rat>, atoms: string[], c: Rat, depth = 0): boolean {
  if (atoms.length > DEGREE || depth > DEGREE) return false;
  atoms.sort();
  for (let k = 1; k < atoms.length; k += 1) {
    const cos = pythagoras.get(atoms[k] as string);
    if (cos !== undefined && atoms[k - 1] === atoms[k]) {
      const rest = [...atoms.slice(0, k - 1), ...atoms.slice(k + 1)];
      return addMonomial(out, rest, c, depth + 1) && addMonomial(out, [...rest, cos, cos], { n: -c.n, d: c.d }, depth + 1);
    }
  }
  const m = atoms.join(".");
  const had = out.get(m);
  const sum = had ? rat(had.n * c.d + c.n * had.d, had.d * c.d) : c;
  if (!sum) return false;
  if (sum.n === B0) out.delete(m);
  else out.set(m, sum);
  return out.size <= TERMS;
}

/** 0 times a finite part is 0, whatever the other part is. */
function mul(a: Poly | null, b: Poly | null): Poly | null {
  if (isZero(a) || isZero(b)) return ZERO;
  if (!a || !b || a.size * b.size > 4 * TERMS) return null;
  const out = new Map<string, Rat>();
  for (const [ma, ca] of a) {
    for (const [mb, cb] of b) {
      const c = rat(ca.n * cb.n, ca.d * cb.d);
      if (!c || !addMonomial(out, [...(ma ? ma.split(".") : []), ...(mb ? mb.split(".") : [])], c)) return null;
    }
  }
  return out;
}

const real = (re: Poly | null): Known => ({ re, im: ZERO });
const imag = (im: Poly | null): Known => ({ re: ZERO, im });
const NOTHING: Known = { re: null, im: null };

const product = (x: Known, y: Known): Known => ({
  re: add(mul(x.re, y.re), neg(mul(x.im, y.im))),
  im: add(mul(x.re, y.im), mul(x.im, y.re)),
});

/** The atoms of one proof, by what each one is. */
class Atoms {
  private readonly ids = new Map<string, number>();
  /** Base angles by normalized polynomial direction: `im = k · scale · dir` uses `(cos + i·sin)^k`. */
  private readonly angles = new Map<string, Array<{ scale: Rat; cos: Poly; sin: Poly }>>();
  /** Nonzero quotient denominators `m = |y|²` keyed by their `inv` atom id, only when `y` excludes 0. */
  private readonly invDenoms = new Map<string, Poly>();
  atom(name: string): Poly {
    let id = this.ids.get(name);
    if (id === undefined) {
      id = this.ids.size;
      this.ids.set(name, id);
    }
    return new Map([[String(id), { n: B1, d: B1 }]]);
  }
  /** A polynomial as text, and whether it was negated to put a positive coefficient first. */
  private canon(p: Poly): { text: string; negated: boolean } {
    const keys = [...p.keys()].sort();
    const negated = (p.get(keys[0] as string) as Rat).n < B0;
    return { text: keys.map((m) => `${m}:${negated ? -(p.get(m) as Rat).n : (p.get(m) as Rat).n}/${(p.get(m) as Rat).d}`).join(";"), negated };
  }
  /** Split a nonzero polynomial `p` into `scale · dir` where `dir` has leading coefficient +1. */
  private direction(p: Poly): { dir: string; scale: Rat } | null {
    const keys = [...p.keys()].sort();
    const lead = p.get(keys[0] as string) as Rat;
    const parts: string[] = [];
    for (const m of keys) {
      const c = p.get(m) as Rat;
      const q = rat(c.n * lead.d, c.d * lead.n);
      if (!q) return null;
      parts.push(`${m}:${q.n}/${q.d}`);
    }
    return { dir: parts.join(";"), scale: lead };
  }
  /**
   * x / y for a finite quotient: a part of x·conj(y) that is 0 stays 0 over |y|².
   * A non-rational modulus that divides a part exactly, p = c·|y|² with c rational,
   * is that constant. The identity needs y ≠ 0, so it is used only when `divisor`'s
   * ball excludes 0 (one part's sign is settled). A finite ball that still contains 0
   * keeps the opaque reciprocal.
   */
  quotient(x: Known, y: Known, divisor?: NodeBound | null): Known {
    const num = product(x, { re: y.re, im: neg(y.im) });
    const m = add(mul(y.re, y.re), mul(y.im, y.im));
    const r = value(m);
    const excludesZero = !!divisor && (divisor.re.sign !== 0 || divisor.im.sign !== 0);
    let inverse: Poly | null = null;
    if (m && m.size > 0) {
      if (r) {
        inverse = constant({ n: r.d, d: r.n });
      } else {
        const mc = this.canon(m);
        inverse = this.atom(`inv ${mc.negated ? "-" : ""}${mc.text}`);
        if (excludesZero) this.invDenoms.set([...inverse.keys()][0] as string, m);
      }
    }
    const over = (p: Poly | null): Poly | null => {
      if (isZero(p)) return ZERO;
      if (!p || !m || m.size === 0) return null;
      if (!r && excludesZero) {
        const scale = rationalMultiple(p, m);
        if (scale) return constant(scale);
      }
      return mul(p, inverse);
    };
    return { re: over(num.re), im: over(num.im) };
  }
  /** e^(a + bi) = e^a·cos b + i·e^a·sin b, with cos even, sin odd, and e^(i·kθ) = (e^(iθ))^k for small integer k. */
  exp(x: Known): Known {
    const e = !x.re ? null : x.re.size === 0 ? ONE : this.atom(`exp ${[this.canon(x.re)].map((c) => (c.negated ? "-" : "") + c.text).join("")}`);
    if (!x.im) return NOTHING;
    if (x.im.size === 0) return real(e);
    const dir = this.direction(x.im);
    if (dir) {
      const entries = this.angles.get(dir.dir);
      if (entries) {
        for (const base of entries) {
          const ratio = rat(dir.scale.n * base.scale.d, dir.scale.d * base.scale.n);
          if (!ratio || ratio.d !== B1) continue;
          const absK = ratio.n < B0 ? -ratio.n : ratio.n;
          if (absK === B1) {
            return { re: mul(e, base.cos), im: mul(e, ratio.n < B0 ? neg(base.sin) : base.sin) };
          }
          if (absK >= B2 && absK <= BigInt(6)) {
            let cis: Known = real(ONE);
            let step: Known = { re: base.cos, im: base.sin };
            for (let k = absK; k > B0; k >>= B1) {
              if (k & B1) cis = product(cis, step);
              if (k > B1) step = product(step, step);
            }
            if (cis.re && cis.im) {
              return { re: mul(e, cis.re), im: mul(e, ratio.n < B0 ? neg(cis.im) : cis.im) };
            }
          }
        }
      }
    }
    const b = this.canon(x.im);
    const sin = this.atom(`sin ${b.text}`);
    const cos = this.atom(`cos ${b.text}`);
    pythagoras.set([...sin.keys()][0] as string, [...cos.keys()][0] as string);
    if (dir) {
      let entries = this.angles.get(dir.dir);
      if (!entries) {
        entries = [];
        this.angles.set(dir.dir, entries);
      }
      if (entries.length < 16) {
        const posScale: Rat = { n: dir.scale.n < B0 ? -dir.scale.n : dir.scale.n, d: dir.scale.d };
        entries.push({ scale: posScale, cos, sin });
      }
    }
    return { re: mul(e, cos), im: mul(e, b.negated ? neg(sin) : sin) };
  }

  /**
   * Principal sqrt: real on (0, ∞), imaginary on (−∞, 0), and conjugate-symmetric
   * sqrt(a − bi) = conj(sqrt(a + bi)) everywhere off the cut (−∞, 0] (Re > 0 or Im ≠ 0).
   */
  sqrt(x: Known, b: NodeBound): Known {
    if (isZero(x.im)) {
      if (b.re.sign === 1) return real(null);
      if (b.re.sign === -1) return imag(null);
      return NOTHING;
    }
    if (!x.re || !x.im || (b.re.sign !== 1 && b.im.sign === 0)) return NOTHING;
    const aKey =
      x.re.size === 0
        ? "0"
        : (() => {
            const ac = this.canon(x.re);
            return `${ac.negated ? "-" : ""}${ac.text}`;
          })();
    const bc = this.canon(x.im);
    const re = this.atom(`sqrtRe ${aKey} | ${bc.text}`);
    const im = this.atom(`sqrtIm ${aKey} | ${bc.text}`);
    return { re, im: bc.negated ? neg(im) : im };
  }

  private maxInvExp(p: Poly, invId: string): number {
    let maxExp = 0;
    for (const mon of p.keys()) {
      if (!mon) continue;
      let exp = 0;
      for (const id of mon.split(".")) if (id === invId) exp += 1;
      if (exp > maxExp) maxExp = exp;
    }
    return maxExp;
  }

  private clearInv(p: Poly, invId: string, pows: Array<Poly | null>, maxExp: number): Poly | null {
    let out: Poly | null = ZERO;
    for (const [mon, coeff] of p) {
      const parts = mon ? mon.split(".") : [];
      let exp = 0;
      const rest: string[] = [];
      for (const id of parts) {
        if (id === invId) exp += 1;
        else rest.push(id);
      }
      const term: Poly = new Map([[rest.join("."), coeff]]);
      out = add(out, mul(term, pows[maxExp - exp] ?? null));
      if (!out) return null;
    }
    return out;
  }

  /** True when `p = 1` after clearing registered nonzero quotient denominators `m · inv(m) = 1`. */
  private equalsOne(p: Poly): boolean {
    if (this.invDenoms.size === 0) return false;
    let lhs: Poly | null = p;
    let rhs: Poly | null = ONE;
    const cleared = new Set<string>();
    for (let step = 0; step < 4; step += 1) {
      if (!lhs || !rhs) return false;
      let pick: string | null = null;
      for (const poly of [lhs, rhs]) {
        for (const mon of poly.keys()) {
          if (!mon) continue;
          for (const id of mon.split(".")) {
            if (this.invDenoms.has(id) && !cleared.has(id)) {
              pick = id;
              break;
            }
          }
          if (pick) break;
        }
        if (pick) break;
      }
      if (!pick) break;
      cleared.add(pick);
      const denom = this.invDenoms.get(pick) as Poly;
      const maxExp = Math.max(this.maxInvExp(lhs, pick), this.maxInvExp(rhs, pick));
      if (maxExp === 0 || maxExp > 4) return false;
      const pows: Array<Poly | null> = [ONE];
      for (let i = 1; i <= maxExp; i += 1) pows.push(mul(pows[i - 1] ?? null, denom));
      if (!pows[maxExp]) return false;
      lhs = this.clearInv(lhs, pick, pows, maxExp);
      rhs = this.clearInv(rhs, pick, pows, maxExp);
    }
    return isZero(add(lhs, neg(rhs)));
  }

  /** ln x: real on (0, ∞); purely imaginary (Re = ln 1 = 0) on |x| = 1, including unit quotients. */
  ln(x: Known, b: NodeBound): Known {
    if (isZero(x.im) && b.re.sign === 1) return real(null);
    const mod2 = add(mul(x.re, x.re), mul(x.im, x.im));
    if (!mod2) return NOTHING;
    const v = value(mod2);
    if (v && v.n === B1 && v.d === B1) return { re: ZERO, im: null };
    return this.equalsOne(mod2) ? { re: ZERO, im: null } : NOTHING;
  }

  power(x: Known, bx: NodeBound, y: Known): Known {
    if (!isZero(y.im)) return NOTHING;
    const nonzero = bx.re.sign !== 0 || bx.im.sign !== 0;
    const e = value(y.re);
    if (e && e.d === B1 && nonzero) {
      const size = e.n < B0 ? -e.n : e.n;
      // A small integer power is the product, which keeps 10^(−20) the rational it is.
      if (size <= BigInt(1000)) {
        let out: Known = real(ONE);
        let base = x;
        for (let k = size; k > B0; k >>= B1) {
          if (k & B1) out = product(out, base);
          if (k > B1) base = product(base, base);
        }
        const got = e.n < B0 ? this.quotient(real(ONE), out, bx) : out;
        if (got.re || got.im) return got;
      }
      if (isZero(x.im)) return real(null);
      if (isZero(x.re)) return size % B2 === B0 ? real(null) : imag(null);
      return NOTHING;
    }
    // x^y of a positive real x and a real y is real, whatever y's value.
    if (isZero(x.im) && bx.re.sign === 1) return real(null);
    // A negative real to a half-integer: |x|^y·e^(±iπy), on either bank, is imaginary.
    if (e && e.d === B2 && isZero(x.im) && bx.re.sign === -1) return imag(null);
    // ±i to a real y is exp(±iy·A) with A = arg i, a point on the unit circle.
    const side = value(x.im);
    if (y.re && isZero(x.re) && side && side.d === B1 && (side.n === B1 || side.n === -B1)) {
      const turn = mul(y.re, side.n === B1 ? this.atom("arg i") : neg(this.atom("arg i")));
      return this.exp({ re: ZERO, im: turn });
    }
    return NOTHING;
  }
}

function fn(op: Source["op"], x: Known, b: NodeBound): Known {
  const onReal = isZero(x.im);
  const onImag = isZero(x.re);
  switch (op) {
    case "abs":
      return real(null);
    case "sin":
    case "sinh":
    case "tan":
    case "tanh":
      return { re: onImag ? ZERO : null, im: onReal ? ZERO : null };
    case "cos":
    case "cosh":
      return onReal || onImag ? real(null) : NOTHING;
    case "asin":
      // asin(iy) = i·asinh y.
      return onReal && b.re.leOne ? real(null) : onImag ? imag(null) : NOTHING;
    case "acos":
      // acos x for x > 1 is ∓i·acosh x on the two banks. Below −1 its real part is π.
      return onReal && b.re.leOne ? real(null) : onReal && b.re.sign === 1 && b.re.gtOne ? imag(null) : NOTHING;
    case "atan":
      // atan(iy) = i·artanh y inside (−1, 1). Past ±i its real part is ±π/2.
      return onReal ? real(null) : onImag && b.im.ltOne ? imag(null) : NOTHING;
    case "asinh":
      return onReal ? real(null) : onImag && b.im.leOne ? imag(null) : NOTHING;
    case "acosh":
      // acosh x = ±i·acos x on [−1, 1], and real above 1. Below −1 its imaginary part is ±π.
      if (!onReal) return NOTHING;
      if (b.re.ltOne) return imag(null);
      return b.re.sign === 1 && b.re.gtOne ? real(null) : NOTHING;
    case "atanh":
      return onReal && b.re.ltOne ? real(null) : onImag ? imag(null) : NOTHING;
    default:
      return NOTHING;
  }
}

const MAX_VISITS = 4000;

/**
 * What is known about node `root`'s parts. `bound` is null for a node whose balls are
 * missing or not finite (nothing is claimed through it), and `sources` lists the true
 * statements about a node's value.
 */
export function knownParts<N>(root: N, bound: (n: N) => NodeBound | null, sources: (n: N) => { src: Source; args: N[] }[]): Known {
  const memo = new Map<N, Known>();
  pythagoras = new Map();
  const atoms = new Atoms();
  const ids = new Map<N, number>();
  let visits = 0;
  const walk = (n: N, depth: number): Known => {
    const hit = memo.get(n);
    if (hit) return hit;
    const b = bound(n);
    if (!b || depth > 300 || (visits += 1) > MAX_VISITS) return NOTHING;
    const exact = (r: Rat | null) => (r ? constant(r) : null);
    const out: Known = { re: exact(b.re.exact), im: exact(b.im.exact) };
    // A cycle through two facts proves nothing: while a node is open it is unknown.
    memo.set(n, NOTHING);
    for (const { src, args } of sources(n)) {
      if (value(out.re) && value(out.im)) break;
      const first = args[0] as N;
      const x = walk(first, depth + 1);
      const bx = bound(first);
      if (!bx) continue;
      const second = args[1];
      const y = second !== undefined ? walk(second, depth + 1) : NOTHING;
      if (second !== undefined && !bound(second)) continue;
      let got: Known;
      switch (src.op) {
        case "add":
          got = { re: add(x.re, y.re), im: add(x.im, y.im) };
          break;
        case "sub":
          got = { re: add(x.re, neg(y.re)), im: add(x.im, neg(y.im)) };
          break;
        case "mul":
          got = product(x, y);
          break;
        case "div":
          got = atoms.quotient(x, y, second !== undefined ? bound(second) : null);
          break;
        case "neg":
          got = { re: neg(x.re), im: neg(x.im) };
          break;
        case "sq":
          got = product(x, x);
          break;
        case "double":
          got = { re: add(x.re, x.re), im: add(x.im, x.im) };
          break;
        case "half":
          got = product(x, real(constant({ n: B1, d: B2 })));
          break;
        case "inv":
          got = atoms.quotient(real(ONE), x, bx);
          break;
        case "pow":
          got = atoms.power(x, bx, y);
          break;
        case "exp":
          got = atoms.exp(x);
          break;
        case "sqrt":
          got = atoms.sqrt(x, bx);
          break;
        case "ln":
          got = atoms.ln(x, bx);
          break;
        default:
          got = fn(src.op, x, bx);
      }
      // A 0 from any statement wins. A fact the ball contradicts is dropped, not believed.
      const take = (had: Poly | null, next: Poly | null, mayBeZero: boolean): Poly | null => {
        if (isZero(next)) return mayBeZero ? ZERO : had;
        return had ?? next;
      };
      if (b.imOnly) got = { re: null, im: isZero(got.im) ? ZERO : null };
      out.re = take(out.re, got.re, b.re.mayBeZero);
      out.im = take(out.im, got.im, b.im.mayBeZero);
    }
    // A part nothing was said about is still one definite number. Not at a series shortcut:
    // that node stands both for its gates and for its gates plus a tail.
    if (!b.imOnly) {
      let id = ids.get(n);
      if (id === undefined) {
        id = ids.size;
        ids.set(n, id);
      }
      out.re ??= atoms.atom(`re ${id}`);
      out.im ??= atoms.atom(`im ${id}`);
    }
    memo.set(n, out);
    return out;
  };
  return walk(root, 0);
}

const signPart = (sign: -1 | 0 | 1): PartBound => ({
  exact: null,
  sign,
  mayBeZero: sign === 0,
  leOne: false,
  ltOne: false,
  gtOne: false,
});

/**
 * Direct reading of Atoms.quotient for check 272.
 * `plain`: 2/(1+e^{iθ}) has real part 1 when the divisor ball excludes 0.
 * `scaled`: 2/(1+e^{iθ}·e^ε) does not, the extra exp atom stays in the modulus.
 * `contained`: the same unit-circle quotient with a ball that contains 0 does not cancel.
 */
export function quotientRealPartOne(): { plain: boolean; scaled: boolean; contained: boolean } {
  pythagoras = new Map();
  const atoms = new Atoms();
  const theta = atoms.atom("theta");
  const unit = atoms.exp({ re: ZERO, im: theta });
  const two = real(constant({ n: B2, d: B1 }));
  const y = { re: add(ONE, unit.re), im: unit.im };
  const offZero = { re: signPart(1), im: signPart(0) };
  const plainQ = atoms.quotient(two, y, offZero);
  const eps = atoms.atom("eps");
  const mag = atoms.exp({ re: eps, im: ZERO });
  const grown = product(real(mag.re), unit);
  const yScaled = { re: add(ONE, grown.re), im: grown.im };
  const scaledQ = atoms.quotient(two, yScaled, offZero);
  const containedQ = atoms.quotient(two, y, { re: signPart(0), im: signPart(0) });
  const one = (p: Poly | null) => {
    const v = value(p);
    return !!v && v.n === B1 && v.d === B1;
  };
  pythagoras = new Map();
  return { plain: one(plainQ.re), scaled: one(scaledQ.re), contained: one(containedQ.re) };
}

/**
 * Direct reading of the double-angle exp and conjugate-sqrt / unit-quotient ln rules for check 309.
 * `sinhImag`: Re(exp(iθ)·(1 − exp(−2iθ))) = 0; `sinhOff`: Re(exp(ε+iθ)·(1 − exp(−2ε−2iθ))) ≠ 0.
 * `coshImag`: Im(exp(iθ)·(1 + exp(−2iθ))) = 0; `coshOff`: Im(exp(ε+iθ)·(1 + exp(−2ε−2iθ))) ≠ 0.
 * `atanReal`: Re(ln(sqrt(1+ix)/sqrt(1−ix))) = 0 when Re > 0 and divisor excludes 0.
 * `atanOff`: Re(ln(sqrt(1+i(x+iε))/sqrt(1−i(x+iε)))) ≠ 0.
 * `sqrtOnCut`: sqrt(−1 + i·y) with a ball straddling (−∞, 0] does not conjugate-pair.
 * `divContainsZero`: ln(sqrt(1+ix)/sqrt(1−ix)) with a divisor ball containing 0 does not cancel.
 */
export function loadedZeroPartUnits(): {
  sinhImag: boolean;
  sinhOff: boolean;
  coshImag: boolean;
  coshOff: boolean;
  atanReal: boolean;
  atanOff: boolean;
  sqrtOnCut: boolean;
  divContainsZero: boolean;
} {
  pythagoras = new Map();
  const atoms = new Atoms();
  const theta = atoms.atom("theta");
  const eps = atoms.atom("eps");
  const two = constant({ n: B2, d: B1 });
  const e1 = atoms.exp({ re: ZERO, im: theta });
  const em2 = atoms.exp({ re: ZERO, im: neg(mul(two, theta)) });
  const sinhImag = isZero(product(e1, { re: add(ONE, neg(em2.re)), im: neg(em2.im) }).re);
  const coshImag = isZero(product(e1, { re: add(ONE, em2.re), im: em2.im }).im);

  const e1Off = atoms.exp({ re: eps, im: theta });
  const em2Off = atoms.exp({ re: neg(mul(two, eps)), im: neg(mul(two, theta)) });
  const sinhOff = isZero(product(e1Off, { re: add(ONE, neg(em2Off.re)), im: neg(em2Off.im) }).re);
  const coshOff = isZero(product(e1Off, { re: add(ONE, em2Off.re), im: em2Off.im }).im);

  const x = atoms.atom("x");
  const posRe = { re: signPart(1), im: signPart(0) };
  const unknownZero = { re: signPart(0), im: signPart(0) };
  const negReCut = { re: signPart(-1), im: signPart(0) };

  const sp = atoms.sqrt({ re: ONE, im: x }, posRe);
  const sm = atoms.sqrt({ re: ONE, im: neg(x) }, posRe);
  const qReal = atoms.quotient(sp, sm, posRe);
  const atanReal = isZero(atoms.ln(qReal, posRe).re);

  const spOff = atoms.sqrt({ re: add(ONE, neg(eps)), im: x }, posRe);
  const smOff = atoms.sqrt({ re: add(ONE, eps), im: neg(x) }, posRe);
  const qOff = atoms.quotient(spOff, smOff, posRe);
  const atanOff = isZero(atoms.ln(qOff, posRe).re);

  const cutP = atoms.sqrt({ re: neg(ONE), im: eps }, negReCut);
  const cutM = atoms.sqrt({ re: neg(ONE), im: neg(eps) }, negReCut);
  const sqrtOnCut = cutP.re !== null || cutM.re !== null;

  const atomsZero = new Atoms();
  const x2 = atomsZero.atom("x2");
  const sp2 = atomsZero.sqrt({ re: ONE, im: x2 }, posRe);
  const sm2 = atomsZero.sqrt({ re: ONE, im: neg(x2) }, posRe);
  const qZero = atomsZero.quotient(sp2, sm2, unknownZero);
  const divContainsZero = isZero(atomsZero.ln(qZero, posRe).re);

  pythagoras = new Map();
  return { sinhImag, sinhOff, coshImag, coshOff, atanReal, atanOff, sqrtOnCut, divContainsZero };
}
