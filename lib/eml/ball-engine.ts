import Decimal from "decimal.js";
import { fastAtan2, fastCosSin, fastExp, fastHypot, fastLn, memoElem, memoElem1 } from "./ball-elem";
import { installFastMul } from "./fast-mul";
import { log1pPowT, type LogDisk } from "./asymptotic";
import { seriesEnclose } from "./ball-series";
import { encloseInv, type InvPart } from "./ball-inv";
import { knownParts, type NodeBound, type PartBound, type Source } from "./zero-part";
import { besideSumOf, cutImagOf, DECIMAL_SCALE_MAX, decadeOf, exactDecimalOf, factsOf, subOperandsOf, sumOperandsOf, invMeaningsOf, isExactUnsure, isMarkedExactInt, isSeriesShortcut, isTwoScaled, isUnverified, meaningsOf, provenInteger, seriesErrorExp, seriesMeaningsOf, seriesShortcutText, type InvMeaning } from "./facts";
import { fitsGaussianDigits, gaussianBothZero, isLaneOp, laneCombine, partContains, partIsZero, perturbRational, realGaussian, realLeafGaussian, roundGaussianPart, type Gaussian, type Rational } from "./gaussian-lane";
import { guardSharedKey, keyCheckEnabled, KeyCheckTripwire, type KeyProbeBall } from "./key-check";
import { tMaxReal, tMinReal } from "./library";
import { E, EmlLimitError, ONE, V, evaluateReport, onCircuitIsolate, precisionNoteOf, type Node } from "./node";

/**
 * The ball engine's enclosure (docs/design/ball-engine.md). Forked from
 * exact-ball.ts, which today's engine still uses as a tie-breaker, with the
 * builder-fact shortcuts removed:
 *
 * - No builder fact is an exact point (design §2, `int` row). The only facts
 *   read are the ones that say what the circuit stands for: a marked exact
 *   integer (the gates or `int:` leaf under it are a lossy carrier), a
 *   remembered beside-sum (the gates hold only the huge operand), and a
 *   two-scaled lift (the gates are (a·10^k ± b·10^k)/10^k; the value is a ± b).
 *   Today's walk reads the integer and the beside-sum the same way.
 * - A circuit the builder replaced by something that is not its value is
 *   refused before any arithmetic: a series shortcut (no remainder ball yet,
 *   B1/B2), an unverified or exact-unsure node, a NaN placeholder, or a
 *   `beside:` leaf whose sum record did not survive the wire.
 * - exp(+∞ + iθ) has no 10^(−15) snap: a part is an exact 0 only on an exact
 *   axis angle, ±∞ only when its cos or sin interval excludes 0, else refused.
 * - atan2 is decimal.js's, at 12 guard digits; the float-seeded fast path is
 *   excluded (design §3, B6).
 * - cos and sin of a large angle reduce with π carried to the angle's
 *   exponent plus guard digits, so the reduction error stays below one ulp.
 *
 * Original notes on the enclosure follow.
 *
 * A rigorous enclosure of a circuit's value, used to confirm a result that a
 * size rule would refuse. Each component is a center (computed on B with
 * ROUND_HALF_UP at precision P) and a radius (computed on DU with ROUND_UP at
 * 20 digits, with lower bounds on DD with ROUND_DOWN) that bounds the distance
 * to the true value of the gates, read the way exact mode reads them:
 * exp(x) − ln(y), Arg = −π on the negative real axis, ln(±0) = −∞ with the
 * zero's signs, exp(−∞ + iθ) a signed 0, and exp(+∞ + iθ) on an axis when cos θ
 * or sin θ is under 10^(−15). Every rounding and each operand's own radius widen
 * it, so a term absorbed into a large value and cancelled later leaves a radius
 * as large as that value: (π + e^400) − e^400 − π is not confirmed at any
 * precision below about 400 digits.
 *
 * A component with `exact` is known exactly: its true value is the center,
 * signed zeros and ±∞ included. An imaginary part can also be an exact multiple
 * of π (`q`): ln of an exact negative real is −iπ, and exp of i·kπ/2 lies exactly
 * on an axis.
 *
 * Circuits build 0 from identities such as e − ln(exp(e)), and then take ln of
 * that 0, so rounding alone cannot follow them. A ball also carries a key: its
 * exact value as an integer combination of atoms (a leaf, exp of a key, ln of a
 * key). Keys that subtract to the empty combination are an exact 0. Two identities
 * hold under this cut: ln(exp(X)) = X when Im X lies in [−π, π), and
 * exp(ln(Y)) = Y when Y is finite and not 0.
 *
 * Where a ball meets the negative real axis, ln has two candidates (Arg near −π
 * and near +π), and exp(±∞ + iθ) one per sign the angle allows. Every candidate
 * is carried; candidates that exp brings back together are merged. The value is
 * confirmed only if every candidate confirms it.
 */
/** An exact rational, reduced, d > 0. */
type Q = { n: bigint; d: bigint };
const B0 = BigInt(0);
const B1 = BigInt(1);
const B2 = BigInt(2);
function gcd(a: bigint, b: bigint): bigint {
  let x = a < B0 ? -a : a;
  let y = b < B0 ? -b : b;
  while (y !== B0) [x, y] = [y, x % y];
  return x;
}
/** Exact integer square root, or null when `n` is not a square. */
function isqrtBig(n: bigint): bigint | null {
  if (n < B0) return null;
  if (n <= B1) return n;
  const bits = n.toString(2).length;
  let lo = B1;
  let hi = B1 << BigInt(Math.ceil(bits / 2) + 1);
  while (lo <= hi) {
    const mid = (lo + hi) >> B1;
    const pow = mid * mid;
    if (pow === n) return mid;
    if (pow < n) lo = mid + B1;
    else hi = mid - B1;
  }
  return null;
}
function qOf(n: bigint, d: bigint = B1): Q {
  if (d < B0) [n, d] = [-n, -d];
  const g = gcd(n, d) || B1;
  return { n: n / g, d: d / g };
}
const qSub = (a: Q, b: Q): Q => qOf(a.n * b.d - b.n * a.d, a.d * b.d);
const qMul = (a: Q, b: Q): Q => qOf(a.n * b.n, a.d * b.d);
const qNeg = (a: Q): Q => ({ n: -a.n, d: a.d });
const qEq = (a: Q, b: Q): boolean => a.n === b.n && a.d === b.d;
const Q0: Q = { n: B0, d: B1 };
const QHALF: Q = { n: B1, d: B2 };
const QONE: Q = { n: B1, d: B1 };
/** q mod 2 into [−1, 1): exp(iqπ) is periodic in 2, and the lower bank keeps −1. */
function qWrap(q: Q): Q {
  const twoD = B2 * q.d;
  let m = (q.n + q.d) % twoD;
  if (m < B0) m += twoD;
  return qOf(m - q.d, q.d);
}
const pow10BigCache = new Map<number, bigint>();
function pow10Big(k: number): bigint {
  if (k <= 0) return B1;
  if (k > 8192) return BigInt(10) ** BigInt(k);
  let p = pow10BigCache.get(k);
  if (p === undefined) {
    p = BigInt(10) ** BigInt(k);
    if (pow10BigCache.size > 4096) pow10BigCache.clear();
    pow10BigCache.set(k, p);
  }
  return p;
}
/** A terminating decimal as an exact rational. */
function qOfDecimal(v: Decimal): Q {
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
  if (k >= 0) return { n: n * pow10Big(k), d: B1 };
  return qOf(n, pow10Big(-k));
}
/** Largest numerator or denominator a π coefficient keeps (a coefficient past it stays a ball). */
const Q_LIMIT = BigInt("1000000000000000000000000");

type Comp = { v: Decimal; r: Decimal; exact: boolean; q?: Q; key?: number };
/** Annex G axis: a real has no imaginary part, an imaginary has no real part. Absent means complex. */
type Axis = "real" | "imag";
/**
 * `sure`: every exact-zero part has its Annex G sign. Leaves and G.5 results on sure
 * operands are; a gate walk's zero is not (the gates rebuild a zero as +0).
 */
type Ball = { re: Comp; im: Comp; key?: number; kind?: Axis; sure?: boolean; g?: Gaussian };

class BallFail extends Error {
  constructor(reason = "fail") {
    super(reason);
  }
}

export type BallCompOut = { v: Decimal; r: Decimal; exact: boolean };
export type BallOut = { re: BallCompOut; im: BallCompOut };
export type BallEncloseResult =
  /** `zero`: a part the ball only bounds is proved exactly 0 (zero-part.ts). */
  | { ok: true; balls: BallOut[]; ln0: boolean; cutIm?: boolean; zero?: { re?: true; im?: true }; signedDiff?: boolean }
  | { ok: false; reason: string; signedDiff?: boolean };

export type BallValue = { re: Decimal | number; im: Decimal | number };

const MAX_BRANCHES = 8;
/** Words of plain arithmetic, whose infinite operands only their limit rules decide. */
const ARITH_WORDS = new Set(["add", "sub", "mul", "div", "inv", "neg", "sq", "mulTwo", "twoMul", "divTwo"]);

/**
 * Words recognized by shape (design §6, "allowed output changes": structural
 * recognition of the i and π words restores them as exact points). Each word is
 * the one in lib/eml/best-known.json, and formal/lean/Eml/AppAsin.lean proves its
 * value under the lower-bank gate: `pushes_ipi` (iπ), `pushes_i` with `dirCI_eq_I` (i),
 * and `pushes_pi` with `dirCPi_eq` (π). Recognition compares the whole word, token
 * by token; a numerically close circuit is not this rule.
 */
const WORD_I = "111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE1E1E";
const WORD_PI = "1111111111E1EEEE11E1E1EEEE1EEE1EE111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE1E1EE1E";
const WORD_IPI = "111111E1EEEE11E1E1EEE";
/** `1/2-strict` (31 tokens, Lean `Eml.Records.evalRpn_half_strict`). */
const WORD_HALF = "111E111111EEE1EE11E1EEE1E1EEE1E";
const WORD_MAX = WORD_PI.length;

/**
 * The compiler's words for the arithmetic operations, with holes x and y: lib/eml/export.ts
 * APP_WORDS (and APP_SUB_WORD for x − y), which scripts/lean-bridge-check.ts pins token for
 * token to the Lean lists in formal/lean/Eml/AppOps.lean and AppSub.lean. Check 181 pins this
 * copy to export.ts. Lean proves, for finite operands a, b (the theorem names):
 *   add a + b (add_correct), sub a − b (appSub_correct), sq a² (sq_correct),
 *   sqrt the principal a^(1/2) (sqrt_correct),
 *   abs the real modulus |a| (the word is −(−√(a·a)); its gates are still the principal
 *   square root, and this direct reading is what keeps a complex abs from certifying ±a),
 *   mulTwo a·2, divTwo a/2, twoMul 2·a (mulTwo_correct, divTwo_correct, twoMul_correct),
 *   each exactly, so a part that is 0 is +0; and mul a·b, div a/b for b ≠ 0, neg −a,
 *   inv 1/a for a ≠ 0 up to the sign of a zero (mul_correct, div_correct, neg_correct,
 *   inv_correct). Lean's log is the upper bank, so √(−2) = i√2. The 7-token ln word is left to
 * its gates: they already carry the log keys the product rules read.
 */
export const OP_WORDS: Readonly<Record<string, string>> = {
  sub: "1111111111111EEE1EE11EE1EEEE1EE1111111yEE1EEyE1EE1EE1EEE1EE1E111E11EEEEEE1EE111111111111EEE1EE11EE1EEEE1EE1111111yEE1EEyE1EE1EE1EEE1EE1E111E11EEEEEE1EE1xE1EE111111111111EEE1EE11EE1EEEE1EE1111111yEE1EEyE1EE1EE1EEE1EE1E111E11EEEEEE1EE1yE1EE1E1EEE1EE1E",
  add: "1111111111111EEE1EE11EE1EEEE1EE1111111yEE1EEyE1EE1EE1EEE1EE1E111E11EEEEEE1EE111111111111EEE1EE11EE1EEEE1EE1111111yEE1EEyE1EE1EE1EEE1EE1E111E11EEEEEE1EE1xE1EE11111E1EEEE111111111111EEE1EE11EE1EEEE1EE1111111yEE1EEyE1EE1EE1EEE1EE1E111E11EEEEEE1EE1yE1EE1E1EE1EEE1EE1E",
  // Before mul: the abs word's root is the negation word, and that word is a product.
  abs: "111111111E1EEEE11EEEE1EE111111111E1EEEE11EEEE1EE111111111EEE1EE11EE1EEEE1EE1111111xEE1EExE1EE1EE1EEE1EE1E1EE1EE1EE1EE1E",
  mul: "1111xEE1EEyE1EE1E",
  div: "111yEE1EE1xE1EE1E",
  neg: "111111111E1EEEE11EEEE1EExE1EE1E",
  sq: "1111111111EEE1EE11EE1EEEE1EE11xE1EEE1EE1E1E",
  inv: "111xEE1EE11E1EE1E",
  sqrt: "111111111EEE1EE11EE1EEEE1EE111xE1EEE1EE1E1E",
  mulTwo: "1111xEE1EE111111EEE1EE11EE1EEE1EE1E",
  divTwo: "111111111EEE1EE11EE1EEEE1EE1xE1EE1E",
  twoMul: "1111111111EEE1EE11EE1EEEE1EExE1EE1E",
};

/**
 * Structural ids: two subtrees get the same id exactly when they are the same tree (the id of
 * an eml node is interned from its children's ids). No hashing, so no collisions. A word's
 * hole-free subtrees carry their id, and matching compares ids instead of walking them.
 */
const sidTable = new Map<string, number>();
const sidOf = new WeakMap<Node, number>();
function internSid(a: number, b: number): number {
  const k = `${a},${b}`;
  let id = sidTable.get(k);
  if (id === undefined) {
    id = sidTable.size + 2;
    sidTable.set(k, id);
  }
  return id;
}
function lookupSid(a: number, b: number): number {
  return sidTable.get(`${a},${b}`) ?? 0;
}
/** The structural id of a pure subtree (only `one` leaves), or 0 when it holds another leaf or does not appear in any pattern. */
function nodeSid(n: Node): number {
  const known = sidOf.get(n);
  if (known !== undefined) return known;
  const stack: Node[] = [n];
  while (stack.length) {
    const m = stack[stack.length - 1] as Node;
    if (sidOf.has(m)) {
      stack.pop();
      continue;
    }
    if (m.type === "one") {
      sidOf.set(m, 1);
      stack.pop();
    } else if (m.type !== "eml") {
      sidOf.set(m, 0);
      stack.pop();
    } else {
      const sa = sidOf.get(m.a);
      const sb = sidOf.get(m.b);
      if (sa === undefined) stack.push(m.a);
      else if (sb === undefined) stack.push(m.b);
      else {
        sidOf.set(m, sa === 0 || sb === 0 ? 0 : lookupSid(sa, sb));
        stack.pop();
      }
    }
  }
  return sidOf.get(n) as number;
}

type Tmpl = { k: "1" } | { k: "x" } | { k: "y" } | { k: "E"; a: Tmpl; b: Tmpl; sid: number };
function tmplOf(word: string): Tmpl {
  const st: Tmpl[] = [];
  for (const c of word) {
    if (c === "1") st.push({ k: "1" });
    else if (c === "x" || c === "y") st.push({ k: c });
    else {
      const b = st.pop() as Tmpl;
      const a = st.pop() as Tmpl;
      const sa = a.k === "1" ? 1 : a.k === "E" ? a.sid : 0;
      const sb = b.k === "1" ? 1 : b.k === "E" ? b.sid : 0;
      st.push({ k: "E", a, b, sid: sa === 0 || sb === 0 ? 0 : internSid(sa, sb) });
    }
  }
  return st[0] as Tmpl;
}
const OP_TMPLS: Array<[string, Tmpl]> = Object.entries(OP_WORDS).map(([k, w]) => [k, tmplOf(w)]);
/** x^(−1), the power word. An imaginary-zero reciprocal is replaced after these gates. */
const POW_TMPL: Tmpl = tmplOf("1111yEE1EE11xE1EEE1EE1E1E");
/** The program for −1 (`best-known.json`). The exponent of a reciprocal power. */
const MINUS_ONE_TMPL: Tmpl = tmplOf("11111E1EEEE11EE");
/** The short 11-token subtraction word `eml(ln x, exp y)` (lowering's naiveSub), not a rotation. */
const NAIVE_SUB_TMPL: Tmpl = tmplOf("11xE1EEy1EE");
/** The 7-token ln word. */
const LN_TMPL: Tmpl = tmplOf("11xE1EE");
/**
 * best-known.json `add` (K 19): x + y while Im(x + y) is in (−π, π].
 * Integer literals past 4 are this word on an exact integer (5 = 4 + 1), not the long add.
 */
const SHORT_ADD_TMPL: Tmpl = tmplOf("1111y1EEE1EEx1EE1EE");
/** best-known.json programs for 2, 3 and 4: exact integers the K 19 add builds on. */
const SMALL_INTS: ReadonlyArray<readonly [bigint, Tmpl]> = [
  [B2, tmplOf("111111EEE1EE11EE1EE")],
  [BigInt(3), tmplOf("11111111EEE1EE11EEE1EE11EE1EE")],
  [BigInt(4), tmplOf("1111111111EEE1EE11EEE1EE11EEE1EE11EE1EE")],
];
function closedInt(n: Node): bigint | null {
  if (n.type === "one") return B1;
  const s = nodeSid(n);
  if (s === 0) return null;
  for (const [v, t] of SMALL_INTS) if (t.k === "E" && t.sid === s) return v;
  return null;
}
/** iπ and iπ-strict, the divisor of lowering's unscaled rotSub. */
const IPI_SIDS: ReadonlySet<number> = new Set(
  [tmplOf(WORD_IPI), tmplOf("111111E1E1EEE1EE11E1EEE")].map((t) => (t.k === "E" ? t.sid : 0)),
);
const NEG_I_WORD = `11111E1EEEE${WORD_I}1EE`;
/** i, −i, and −(−i), pure closed words matched by structural id. */
const IMAG_UNIT_SIDS: ReadonlySet<number> = new Set(
  [tmplOf(WORD_I), tmplOf(NEG_I_WORD), tmplOf(`11111E1EEEE${NEG_I_WORD}1EE`)].map((t) => (t.k === "E" ? t.sid : 0)),
);
function isIpiNode(n: Node): boolean {
  const s = nodeSid(n);
  return s !== 0 && IPI_SIDS.has(s);
}
const isOneNode = (n: Node | undefined): boolean => !!n && n.type === "one";
const emlOf = (n: Node | undefined): { a: Node; b: Node } | null => (n && n.type === "eml" && n.a && n.b ? { a: n.a, b: n.b } : null);
const expOf = (n: Node | undefined): Node | null => {
  const e = emlOf(n);
  return e && isOneNode(e.b) ? e.a : null;
};
const lnOf = (n: Node | undefined): Node | null => {
  const e = emlOf(n);
  if (!e || !isOneNode(e.a)) return null;
  const inner = emlOf(expOf(e.b) ?? undefined);
  return inner && isOneNode(inner.a) ? inner.b : null;
};
/** a, b of the div word exp(ln a − ln b). */
const divOf = (n: Node | undefined): [Node, Node] | null => {
  const g = emlOf(expOf(n) ?? undefined);
  if (!g) return null;
  const lb = emlOf(lnOf(g.a) ?? undefined);
  const ea = emlOf(expOf(g.b) ?? undefined);
  return lb && isOneNode(lb.a) && ea && isOneNode(ea.a) ? [ea.b, lb.b] : null;
};
/**
 * Unscaled rotSub, a − b. The minuend is `a` itself, or exp(a) when the circuit
 * dropped ln(exp(H)) (`viaExp`). The rotation's proof takes exp(+∞ + iθ) = +∞,
 * so an imaginary infinity on the minuend comes out a real +∞.
 */
function plainSubOf(n: Node): { a: Node; b: Node; viaExp: boolean } | null {
  const d = divOf(n);
  if (!d || !isIpiNode(d[1])) return null;
  const s = emlOf(d[0]);
  if (!s) return null;
  const body = emlOf(s.a);
  if (!body || !isOneNode(body.a)) return null;
  const inner = emlOf(expOf(body.b) ?? undefined);
  if (!inner) return null;
  const t1 = emlOf(inner.b);
  if (!t1) return null;
  const b = expOf(t1.b);
  if (!b || b === n || t1.a === n) return null;
  const x = lnOf(t1.a);
  if (x && x !== n) return { a: x, b, viaExp: false };
  return { a: t1.a, b, viaExp: true };
}
/**
 * Operands of raw(u, v) = eml(ln u, exp v). subOfExp peels a minuend that is already
 * an exponential (a mul or div word ends in exp), leaving eml(H, exp v). That peeled
 * gate is exp(H) − v, so the minuend operand is the exp(H) node.
 */
function rawSubOperands(n: Node): { a: Node; b: Node } | null {
  const naive = matchShape(NAIVE_SUB_TMPL, n);
  if (naive?.x && naive.y && naive.x !== n && naive.y !== n) return { a: naive.x, b: naive.y };
  const e = emlOf(n);
  if (!e) return null;
  const b = expOf(e.b);
  if (!b || b === n) return null;
  const a = E(e.a, ONE);
  if (a === n) return null;
  return { a, b };
}
/**
 * rotSub(a, b) = raw(c·raw(a, b), c·raw(b, b)) / c, c the structural +iπ word.
 * The same c node fills the divisor and both factors, and raw(b, b) uses one b
 * node twice. A ball near iπ is not this word: recognition is the word's sid.
 * The outer raw is subOfExp on the real compiler output, because each factor is a mul.
 */
export function ipiRotSubShape(n: Node): { a: Node; b: Node } | null {
  const m = matchNamed(n, "div");
  if (!m?.y || !isIpiNode(m.y) || m.x === n) return null;
  const outer = rawSubOperands(m.x);
  if (!outer || outer.a === n || outer.b === n) return null;
  const p1 = matchNamed(outer.a, "mul");
  const p2 = matchNamed(outer.b, "mul");
  if (!p1?.y || !p2?.y || p1.x !== m.y || p2.x !== m.y) return null;
  const left = rawSubOperands(p1.y);
  const right = rawSubOperands(p2.y);
  if (!left || !right || left.a === n || left.b === n) return null;
  if (left.b !== right.a || right.a !== right.b) return null;
  return { a: left.a, b: left.b };
}
/** Numerator and divisor of the div word, for the rotSub negative test. */
export function divWordOf(n: Node): { x: Node; y: Node } | null {
  const m = matchNamed(n, "div");
  return m?.y ? { x: m.x, y: m.y } : null;
}
/** The K 19 add word, or null. Both holes are bound. */
function shortAddOf(n: Node): { x: Node; y: Node } | null {
  if (n.type !== "eml") return null;
  const bind: { x?: Node; y?: Node } = {};
  const go = (u: Tmpl, m: Node): boolean => {
    if (u.k === "x" || u.k === "y") {
      const prev = bind[u.k];
      if (prev) return prev === m;
      bind[u.k] = m;
      return true;
    }
    if (u.k === "1") return m.type === "one";
    if (m.type !== "eml") return false;
    if (u.sid !== 0) return nodeSid(m) === u.sid;
    return go(u.a, m.a) && go(u.b, m.b);
  };
  if (!go(SHORT_ADD_TMPL, n) || !bind.x || !bind.y) return null;
  return { x: bind.x, y: bind.y };
}
function isNaiveSubOf(n: Node, x: Node, y: Node): boolean {
  const go = (u: Tmpl, m: Node): boolean => {
    if (u.k === "x") return m === x;
    if (u.k === "y") return m === y;
    if (u.k === "1") return m.type === "one";
    if (m.type !== "eml") return false;
    if (u.sid !== 0) return nodeSid(m) === u.sid;
    return go(u.a, m.a) && go(u.b, m.b);
  };
  return go(NAIVE_SUB_TMPL, n);
}
/** The node as the named one of OP_WORDS. mul's template also fits the negation word, so matchOp names that one mul. */
function matchNamed(n: Node, name: string): { op: string; x: Node; y?: Node } | null {
  const found = OP_TMPLS.find(([op]) => op === name);
  if (!found || n.type !== "eml") return null;
  const bind = matchShape(found[1], n);
  return bind?.x ? { op: name, x: bind.x, ...(bind.y ? { y: bind.y } : {}) } : null;
}

function tmplFromNode(n: Node): Tmpl {
  if (n.type === "one") return { k: "1" };
  if (n.type === "var") {
    if (n.name === "x") return { k: "x" };
    if (n.name === "y") return { k: "y" };
    throw new Error(`min/max word has var ${n.name}`);
  }
  if (n.type !== "eml") throw new Error(`min/max word has ${n.type}`);
  const a = tmplFromNode(n.a);
  const b = tmplFromNode(n.b);
  const sa = a.k === "1" ? 1 : a.k === "E" ? a.sid : 0;
  const sb = b.k === "1" ? 1 : b.k === "E" ? b.sid : 0;
  return { k: "E", a, b, sid: sa === 0 || sb === 0 ? 0 : internSid(sa, sb) };
}

/**
 * min and max of a variable are still the real formulas. The root is a product
 * with the 1/2 program, and that factor does not depend on the operands, so
 * anything else fails on one node identity before the body is walked.
 * Built lazily: constructing the words pulls the compiler in, and a re-entrant
 * match while they are being built is not itself a min.
 */
let extremeShape: { min: Tmpl; max: Tmpl; right: Node } | null = null;
let buildingExtreme = false;
onCircuitIsolate(() => {
  extremeShape = null;
});
function extremeOf(): { min: Tmpl; max: Tmpl; right: Node } | null {
  if (extremeShape || buildingExtreme) return extremeShape;
  buildingExtreme = true;
  try {
    const x = V("x");
    const y = V("y");
    const minN = tMinReal(x, y);
    const maxN = tMaxReal(x, y);
    if (minN.type !== "eml" || maxN.type !== "eml" || minN.b !== maxN.b) throw new Error("min and max are not half of a body");
    extremeShape = { min: tmplFromNode(minN.a), max: tmplFromNode(maxN.a), right: minN.b };
    return extremeShape;
  } finally {
    buildingExtreme = false;
  }
}

function bindExtreme(t: Tmpl, n: Node): { x: Node; y: Node } | null {
  const bind: { x?: Node; y?: Node } = {};
  const go = (u: Tmpl, m: Node): boolean => {
    if (u.k === "x" || u.k === "y") {
      const prev = bind[u.k];
      if (prev) return prev === m;
      bind[u.k] = m;
      return true;
    }
    if (u.k === "1") return m.type === "one";
    if (m.type !== "eml") return false;
    if (u.sid !== 0) return nodeSid(m) === u.sid;
    if (u.b.k === "E" && u.b.sid !== 0 && (u.a.k !== "E" || u.a.sid === 0)) return go(u.b, m.b) && go(u.a, m.a);
    return go(u.a, m.a) && go(u.b, m.b);
  };
  if (!go(t, n) || !bind.x || !bind.y) return null;
  return { x: bind.x, y: bind.y };
}

function matchExtreme(n: Node): { op: "min" | "max"; x: Node; y: Node } | null {
  if (n.type !== "eml") return null;
  const shape = extremeOf();
  if (!shape || n.b !== shape.right) return null;
  const minHit = bindExtreme(shape.min, n.a);
  if (minHit) return { op: "min", ...minHit };
  const maxHit = bindExtreme(shape.max, n.a);
  if (maxHit) return { op: "max", ...maxHit };
  return null;
}
const matchOpCache = new WeakMap<Node, { op: string; x: Node; y?: Node } | null>();

function matchTmplBind(u: Tmpl, m: Node, bind: { x?: Node; y?: Node }): boolean {
  if (u.k === "x" || u.k === "y") {
    const prev = bind[u.k];
    if (prev) return prev === m;
    bind[u.k] = m;
    return true;
  }
  if (u.k === "1") return m.type === "one";
  if (m.type !== "eml") return false;
  // A hole-free part of the word: equal exactly when the structural ids are equal.
  if (u.sid !== 0) return nodeSid(m) === u.sid;
  // Reject leaf mismatches before recursing into the holey child.
  if (u.b.k === "1") return m.b.type === "one" && matchTmplBind(u.a, m.a, bind);
  if (u.a.k === "1") return m.a.type === "one" && matchTmplBind(u.b, m.b, bind);
  if (u.b.k === "E" && u.b.sid !== 0) return nodeSid(m.b) === u.b.sid && matchTmplBind(u.a, m.a, bind);
  return matchTmplBind(u.a, m.a, bind) && matchTmplBind(u.b, m.b, bind);
}

/** The node as one of OP_WORDS, by shape: the word's tree, with x and y bound to the same node each time. */
function matchOp(n: Node): { op: string; x: Node; y?: Node } | null {
  if (n.type !== "eml") return null;
  if (matchOpCache.has(n)) return matchOpCache.get(n) ?? null;
  // Before mul: the min/max word's root is the multiply-by-1/2 program, and the
  // generic mul match would bind the formula instead of the two operands.
  const extreme = matchExtreme(n);
  if (extreme) {
    matchOpCache.set(n, extreme);
    return extreme;
  }
  for (let i = 0; i < OP_TMPLS.length; i += 1) {
    const [op, t] = OP_TMPLS[i]!;
    const bind: { x?: Node; y?: Node } = {};
    if (matchTmplBind(t, n, bind) && bind.x) {
      const hit = { op, x: bind.x, ...(bind.y ? { y: bind.y } : {}) };
      matchOpCache.set(n, hit);
      return hit;
    }
  }
  matchOpCache.set(n, null);
  return null;
}

/**
 * Exact Gaussian rational of a pure + − · / circuit, or null (Out 6).
 * A node under a square root, an absolute value, a series, a variable, or π is null,
 * and so is anything built on a null. The recorded `gaussian` fact is not read.
 * A literal whose decade sits past DECIMAL_SCALE_MAX and was not recorded as a
 * decimal is null, so 1e±1100 is not laned.
 */
function circuitGaussian(n: Node, memo: WeakMap<Node, Gaussian | null>): Gaussian | null {
  if (memo.has(n)) return memo.get(n) ?? null;
  memo.set(n, null);
  const g = gaussianOf(n, memo);
  memo.set(n, g);
  return g;
}

function gaussianOf(n: Node, memo: WeakMap<Node, Gaussian | null>): Gaussian | null {
  if (n.type === "var" || isSeriesShortcut(n) || isUnverified(n) || isExactUnsure(n) || seriesMeaningsOf(n).length > 0) return null;
  const f = factsOf(n);
  if (f.angle || f.infinity) return null;
  const op = n.type === "eml" ? matchOp(n) : null;
  // Before the i fact: sqrt(−1) carries imaginaryUnit and must stay off the lane.
  if (op?.op === "sqrt" || op?.op === "abs") return null;
  const decade = decadeOf(n);
  if (decade !== undefined && Math.abs(decade) > DECIMAL_SCALE_MAX && exactDecimalOf(n) === null) return null;
  if (n.type === "one") return realGaussian(B1);
  if (f.imaginaryUnit) return { re: { n: B0, d: B1 }, im: { n: BigInt(f.imaginaryUnit), d: B1 } };
  if (f.imagRational && fitsGaussianDigits(f.imagRational)) return { re: { n: B0, d: B1 }, im: f.imagRational };
  if (isMarkedExactInt(n)) {
    const v = provenInteger(n);
    return v === undefined ? null : realGaussian(v);
  }
  // A power such as 10^(−300) is not a lane op, but its exact decimal is the value.
  // Reading it here lets the lane drop the gate's one-ulp radius, which would otherwise
  // swallow a residual's next term (Re of cosh((1+i)·10^(−300)) − 1).
  if (op && !isLaneOp(op.op)) return realLeafGaussian(n);
  if (op && isLaneOp(op.op) && op.x !== n && op.y !== n) {
    const x = circuitGaussian(op.x, memo);
    const y = op.y ? circuitGaussian(op.y, memo) ?? undefined : undefined;
    if (x && (!op.y || y)) {
      const combined = laneCombine(op.op, x, y);
      if (combined) return combined;
    }
  }
  if (n.type === "eml") {
    const sum = sumOperandsOf(n);
    const sub = sum ? undefined : subOperandsOf(n);
    const arm = sum ?? sub;
    if (arm && arm.left !== n && arm.right !== n) {
      const x = circuitGaussian(arm.left, memo);
      const y = circuitGaussian(arm.right, memo);
      if (x && y) return laneCombine(sum ? "add" : "sub", x, y);
    }
  }
  const leaf = realLeafGaussian(n);
  if (leaf) return leaf;
  if (n.type !== "eml") {
    const pint = provenInteger(n);
    if (pint !== undefined) return realGaussian(pint);
  }
  return null;
}

function matchShape(t: Tmpl, n: Node): { x?: Node; y?: Node } | null {
  const bind: { x?: Node; y?: Node } = {};
  const go = (u: Tmpl, m: Node): boolean => {
    if (u.k === "x" || u.k === "y") {
      const prev = bind[u.k];
      if (prev) return prev === m;
      bind[u.k] = m;
      return true;
    }
    if (u.k === "1") return m.type === "one";
    if (m.type !== "eml") return false;
    if (u.sid !== 0) return nodeSid(m) === u.sid;
    // The power word's spine is E(…, 1). Check that leaf before the holey side,
    // or every gate walks the whole word.
    if (u.b.k === "1") return m.b.type === "one" && go(u.a, m.a);
    if (u.a.k === "1") return m.a.type === "one" && go(u.b, m.b);
    return go(u.a, m.a) && go(u.b, m.b);
  };
  return go(t, n) ? bind : null;
}

/** The power word with exponent −1: x^(−1). Any other exponent is not this. */
function matchPowMinusOne(n: Node): { x: Node; y: Node } | null {
  if (n.type !== "eml") return null;
  const bind = matchShape(POW_TMPL, n);
  if (!bind?.x || !bind.y || !matchShape(MINUS_ONE_TMPL, bind.y)) return null;
  return { x: bind.x, y: bind.y };
}


const ABS_TMPL = OP_TMPLS.find(([op]) => op === "abs")?.[1] as Tmpl;
/** True when this node is the abs word. Its gates are ±z, so a later fallback must not walk them. */
function isAbsShape(n: Node): boolean {
  if (n.type !== "eml") return false;
  const bind: { x?: Node } = {};
  const go = (u: Tmpl, m: Node): boolean => {
    if (u.k === "x" || u.k === "y") {
      if (bind.x && bind.x !== m) return false;
      bind.x = m;
      return true;
    }
    if (u.k === "1") return m.type === "one";
    if (m.type !== "eml") return false;
    if (u.sid !== 0) return nodeSid(m) === u.sid;
    return go(u.a, m.a) && go(u.b, m.b);
  };
  return go(ABS_TMPL, n) && bind.x !== undefined;
}
const absInside = new WeakMap<Node, boolean>();
/** An eml node strictly inside an abs word, not itself an abs word. Its ball is ±z. */
const underAbs = new WeakSet<Node>();
function markAbsBody(n: Node): void {
  if (n.type !== "eml") return;
  const stack: Node[] = [n.a, n.b];
  while (stack.length) {
    const m = stack.pop() as Node;
    if (m.type !== "eml") continue;
    if (isAbsShape(m)) {
      if (!absInside.has(m)) subtreeHasAbs(m);
      continue;
    }
    if (underAbs.has(m)) continue;
    underAbs.add(m);
    stack.push(m.a, m.b);
  }
}
/** Cached: an abs word sits in this subtree. Filled once per node per enclosure. */
function subtreeHasAbs(n: Node): boolean {
  const known = absInside.get(n);
  if (known !== undefined) return known;
  let yes = false;
  if (n.type === "eml") {
    if (isAbsShape(n)) {
      yes = true;
      markAbsBody(n);
    } else yes = subtreeHasAbs(n.a) || subtreeHasAbs(n.b);
  }
  absInside.set(n, yes);
  return yes;
}
/** The hole sits strictly inside an abs word under n, so this match would read ±z. */
function holeInAbs(n: Node, hole: Node): boolean {
  if (!subtreeHasAbs(n) || n === hole) return false;
  let m = n;
  let crossed = false;
  while (m !== hole) {
    if (m.type !== "eml") return false;
    if (m !== n && isAbsShape(m)) crossed = true;
    if (nodeContains(m.a, hole)) m = m.a;
    else if (nodeContains(m.b, hole)) m = m.b;
    else return false;
  }
  return crossed;
}
function nodeContains(n: Node, hole: Node): boolean {
  if (n === hole) return true;
  if (n.type !== "eml") return false;
  const stack: Node[] = [n];
  while (stack.length) {
    const m = stack.pop() as Node;
    if (m === hole) return true;
    if (m.type === "eml") stack.push(m.a, m.b);
  }
  return false;
}

/** library.ts LEAD_NOTE: an odd function replaced by its argument, for |x| ≤ 10^(−241). */
export const LEAD_SHORTCUT = "series shortcut: the leading term, for |x| ≤ 10^(−241)";

/**
 * The remainder a series shortcut leaves on node n, as an absolute radius, or null when the
 * builder recorded none the ball can use (that circuit is refused, see ball-report.ts).
 *
 * - `seriesErrorExp` e: the builder's exponent of the dropped term, carried through sums,
 *   products and quotients and onto any node a fold left in its place. Each site sets it
 *   from ⌈3·log10|z|⌉ (odd functions: the tail is under |z|³/3·1/(1−|z|²) < 10^e) or 2d+2
 *   (exp−1, ln(1+x), √(1+x)−1 at |x| < 10^d: the tail is under |x|² < 10^(2d+2)). The ball
 *   adds 10^(e+1).
 * - The leading-term shortcut: the node is its own argument x, |x| ≤ 10^(−241), and every
 *   odd series the library shortcuts this way has coefficients at most 1/3, so the tail
 *   is under |x|³. The ball adds (|x|+r)³ from its own enclosure.
 */
function remainderOf(n: Node): { exp?: number; cube?: boolean } | null {
  const e = seriesErrorExp(n);
  const note = seriesShortcutText(n);
  if (e !== undefined) return { exp: e, ...(note === LEAD_SHORTCUT ? { cube: true } : {}) };
  if (note === LEAD_SHORTCUT) return { cube: true };
  return null;
}

// Directed rounding clones for radii (upper bounds) and denominators (lower bounds).
const DU = Decimal.clone({ precision: 20, rounding: Decimal.ROUND_UP, minE: -9e15, maxE: 9e15 });
const DD = Decimal.clone({ precision: 20, rounding: Decimal.ROUND_DOWN, minE: -9e15, maxE: 9e15 });
const zeroU = new DU(0);
const zeroD = new DD(0);
const oneU = new DU(1);
const oneD = new DD(1);
// new DU(x) does not round until an operation; adding 0 forces directed rounding.
// For wide Decimals (> 4 base-1e7 limbs = 22+ digits), truncate to the top 4 limbs
// with a sticky low bit for ROUND_UP: identical to rounding all limbs at 20 digits.
const up = (w: Decimal): Decimal => {
  const raw = w as unknown as { d: number[] | null; e: number; s: number };
  if (!raw.d) return new DU(w.abs());
  const len = raw.d.length;
  if (len <= 4) {
    if (w.constructor === DU && raw.s > 0 && len <= 3 && w.sd() <= 20) return w;
    return new DU(raw.s < 0 ? w.neg() : w).add(zeroU);
  }
  let sticky = false;
  for (let i = 4; i < len; i += 1) {
    if (raw.d[i] !== 0) {
      sticky = true;
      break;
    }
  }
  const tmp = new DU(0);
  const c = tmp as unknown as { s: number; e: number; d: number[] };
  c.s = 1;
  c.e = raw.e;
  c.d = sticky ? [raw.d[0]!, raw.d[1]!, raw.d[2]!, raw.d[3]!, 1] : [raw.d[0]!, raw.d[1]!, raw.d[2]!, raw.d[3]!];
  return tmp.add(zeroU);
};
const dn = (w: Decimal): Decimal => {
  const raw = w as unknown as { d: number[] | null; e: number; s: number };
  if (!raw.d) return new DD(w.abs());
  const len = raw.d.length;
  if (len <= 4) {
    if (w.constructor === DD && raw.s > 0 && len <= 3 && w.sd() <= 20) return w;
    return new DD(raw.s < 0 ? w.neg() : w).add(zeroD);
  }
  const tmp = new DD(0);
  const c = tmp as unknown as { s: number; e: number; d: number[] };
  c.s = 1;
  c.e = raw.e;
  c.d = [raw.d[0]!, raw.d[1]!, raw.d[2]!, raw.d[3]!];
  return tmp.add(zeroD);
};
const duBump = new DU("1.000000000000000001"); // 1 + 10^(1 - 20) * 10 for transcendental DU ops

type PrecCtx = {
  B: Decimal.Constructor;
  L: Decimal.Constructor;
  WU: Decimal.Constructor;
  zeroB: Decimal;
  oneB: Decimal;
  negOneB: Decimal;
  epsU: Decimal;
  tenU: Decimal;
  pi: Decimal;
  piL: Decimal;
  ln10L?: Decimal;
  piLowD: Decimal;
  ZERO: Comp;
  NEG_ZERO: Comp;
  epsL: Decimal;
};

const precCache = new Map<number, PrecCtx>();

function lnReducedL(x: Decimal, L: Decimal.Constructor, epsL: Decimal): Decimal {
  // Repeatedly take square roots until |x - 1| < 0.05, then use 2*artanh((x-1)/(x+1)).
  // Never calls decimal.js's built-in LN10 table (which caps out around 500-1000 digits).
  let r = new L(x);
  let k = 0;
  while (r.sub(1).abs().gt("0.05") && k < 16) {
    r = r.sqrt();
    k += 1;
  }
  const u = r.sub(1).div(r.plus(1));
  if (!u.isFinite() || u.abs().gte("0.5")) throw new BallFail("ln-unconverged");
  const u2 = u.mul(u);
  let term = u;
  let sum = u;
  for (let n = 3; term.abs().gt(epsL) && n < 4001; n += 2) {
    term = term.mul(u2);
    sum = sum.plus(term.div(n));
  }
  if (term.abs().gt(epsL)) throw new BallFail("ln-unconverged");
  return sum.mul(2 * (1 << k));
}

function precCtx(P: number): PrecCtx {
  let ctx = precCache.get(P);
  if (ctx) return ctx;
  const rawB = Decimal.clone({ precision: P, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
  const rawL = Decimal.clone({ precision: P + 12, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
  // BigInt fastMul beats decimal.js schoolbook multiply above ~40 limbs (~280 digits); below that, native mul is faster.
  const B = P >= 360 ? installFastMul(rawB) : rawB;
  const L = P >= 360 ? installFastMul(rawL) : rawL;
  const WU = Decimal.clone({ precision: P + 12, rounding: Decimal.ROUND_CEIL, minE: -9e15, maxE: 9e15 });
  const zeroB = new B(0);
  const oneB = new B(1);
  const negOneB = new B(-1);
  const epsU = new DU(10).pow(1 - P);
  const tenU = epsU.mul(10);
  const pi = B.acos(-1);
  const piL = L.acos(-1);
  const epsL = new L(10).pow(-(P + 10));
  // A lower bound of π at P + 12 digits: piL is within half an ulp there, so one whole ulp below is safe.
  const piLowD = new (Decimal.clone({ precision: P + 12, rounding: Decimal.ROUND_FLOOR, minE: -9e15, maxE: 9e15 }))(piL).sub(new Decimal(10).pow(-(P + 10)));
  const ZERO: Comp = { v: zeroB, r: zeroU, exact: true };
  const NEG_ZERO: Comp = { v: new B(-0), r: zeroU, exact: true };
  ctx = { B, L, WU, zeroB, oneB, negOneB, epsU, tenU, pi, piL, piLowD, ZERO, NEG_ZERO, epsL };
  precCache.set(P, ctx);
  return ctx;
}

function cosSinSmallL(r: Decimal, L: Decimal.Constructor, epsL: Decimal): { c: Decimal; s: Decimal } {
  try {
    return { c: r.cos(), s: r.sin() };
  } catch (err) {
    if (!(err instanceof Error) || !/DecimalError/.test(err.message)) throw err;
  }
  // Halve r until |r| < 0.1 so Taylor converges fast, then double back.
  let h = new L(r);
  let halves = 0;
  while (h.abs().gt("0.1") && halves < 12) {
    h = h.div(2);
    halves += 1;
  }
  const h2 = h.mul(h);
  let c = new L(1);
  let s = h;
  let cTerm = new L(1);
  let sTerm = h;
  for (let n = 1; (cTerm.abs().gt(epsL) || sTerm.abs().gt(epsL)) && n < 2000; n += 1) {
    cTerm = cTerm.mul(h2).neg().div((2 * n - 1) * (2 * n));
    sTerm = sTerm.mul(h2).neg().div((2 * n) * (2 * n + 1));
    c = c.plus(cTerm);
    s = s.plus(sTerm);
  }
  if (cTerm.abs().gt(epsL) || sTerm.abs().gt(epsL)) throw new BallFail("trig-unconverged");
  for (let j = 0; j < halves; j += 1) {
    const c2 = c.mul(c).sub(s.mul(s));
    const s2 = c.mul(s).mul(2);
    c = c2;
    s = s2;
  }
  return { c, s };
}

const wideCache = new Map<number, { W: Decimal.Constructor; halfPi: Decimal }>();
const productClones = new Map<number, Decimal.Constructor>();
/** A clone wide enough that the products exactProduct keeps are exact. */
function productClone(P: number): Decimal.Constructor {
  let W = productClones.get(P);
  if (!W) {
    W = Decimal.clone({ precision: 4 * P, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
    productClones.set(P, W);
  }
  return W;
}

function cosSinL(theta: Decimal, ctx: PrecCtx): { c: Decimal; s: Decimal } {
  const { L, epsL } = ctx;
  const thL = new L(theta);
  if (thL.abs().lt(1)) return cosSinSmallL(thL, L, epsL);
  // Reduce with π carried past the angle's integer digits, so k·π/2 loses less than 10^(−P−10).
  const wide = ctx.B.precision + 14 + Math.max(0, theta.e + 1);
  let w = wideCache.get(wide);
  if (!w) {
    const W = Decimal.clone({ precision: wide, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
    w = { W, halfPi: W.acos(-1).div(2) };
    wideCache.set(wide, w);
  }
  const thW = new w.W(theta);
  const kDec = thW.div(w.halfPi).toDecimalPlaces(0, Decimal.ROUND_HALF_UP);
  if (!kDec.isFinite()) throw new BallFail("trig-range");
  const r = new L(thW.sub(w.halfPi.mul(kDec)));
  const { c, s } = cosSinSmallL(r, L, epsL);
  const k = Number(kDec.mod(4).add(4).mod(4).toString());
  if (k === 0) return { c, s };
  if (k === 1) return { c: s.neg(), s: c };
  if (k === 2) return { c: c.neg(), s: s.neg() };
  return { c: s, s: c.neg() };
}

function cosSinBall(theta: Decimal, ctx: PrecCtx): { cos: Decimal; sin: Decimal } {
  const { B, L } = ctx;
  return memoElem1(B, "cs", theta, () => {
    const fast = fastCosSin(theta, L);
    const { c, s } = fast ?? cosSinL(theta, ctx);
    return { cos: new B(c), sin: new B(s) };
  });
}

/** e^x at x's own precision: the fixed-point exp, or decimal.js's past its range. */
function expCenter(x: Decimal): Decimal {
  const C = x.constructor as Decimal.Constructor;
  return memoElem1(C, "e", x, () => fastExp(x, C) ?? x.exp());
}

function lnPosBall(h: Decimal, ctx: PrecCtx): Decimal {
  return memoElem1(ctx.B, "l", h, () => lnPosBallRaw(h, ctx));
}

function lnPosBallRaw(h: Decimal, ctx: PrecCtx): Decimal {
  const fast = fastLn(h, h.constructor as Decimal.Constructor);
  if (fast) return fast;
  try {
    return h.ln();
  } catch (err) {
    if (!(err instanceof Error) || !/DecimalError/.test(err.message)) throw err;
  }
  const { B, L, epsL } = ctx;
  const diff = h.sub(1);
  if (diff.isZero()) return ctx.zeroB;
  if (diff.abs().lt("0.05")) return new B(lnReducedL(h, L, epsL));
  const e = h.e;
  if (e === 0) return new B(lnReducedL(h, L, epsL));
  if (!ctx.ln10L) ctx.ln10L = lnReducedL(new L(10), L, epsL);
  const m = new L(h).div(new L(10).pow(e));
  const lnM = m.eq(1) ? new L(0) : lnReducedL(m, L, epsL);
  return new B(lnM.plus(ctx.ln10L.mul(e)));
}

function atan2Ball(y: Decimal, x: Decimal, ctx: PrecCtx): Decimal {
  // decimal.js atan2 at 12 guard digits, then one rounding to P (charged by the caller's 4·tenU).
  return memoElem(ctx.B, "a", [y, x], () => new ctx.B(fastAtan2(y, x, ctx.L) ?? ctx.L.atan2(new ctx.L(y), new ctx.L(x))));
}

/**
 * True when every enclosure candidate at `precision` digits shows each nonzero
 * component of `value` correct to `agree` digits and each zero component exactly 0.
 * A 0 the keys cannot prove (circuits also build 0 through products such as
 * exp(a)·exp(−a), and only the gates' snap makes it exact) leaves the ball unable
 * to take its ln, and the value is not confirmed.
 */
export function engineEnclose(
  root: Node,
  env: Record<string, BallValue>,
  precision: number,
  budget: {
    maxNodes?: number;
    deadline?: number;
    words?: boolean;
    signed?: boolean;
    cut?: boolean;
    /** Plant two balls with one key and run the real merge or subtract. Check 226 only. */
    keyProbe?: { op: "merge" | "sub"; a: KeyProbeBall; b: KeyProbeBall };
    /**
     * Multiply one nonzero part of the root's Gaussian by 1 + num/den before the
     * containment check. Check 270 only. Not set on the report path.
     */
    gaussianPerturb?: { num: bigint; den: bigint };
  } = {},
): BallEncloseResult {
  const maxNodes = budget.maxNodes ?? 400_000;
  // `cut` asks where the root's imaginary part came from (cutIm below). It walks
  // every gate: no operation words and no inverse templates, which skip them.
  const traceCut = budget.cut === true;
  const useWords = !traceCut && budget.words !== false;
  const laneMemo = new WeakMap<Node, Gaussian | null>();
  let rootGaussian: Gaussian | null = null;
  let laneOn = false;
  let sawLn0 = false;
  const deadline = budget.deadline ?? 0;
  const P = Math.max(precision, 40);
  const ctx = precCtx(P);
  const { B, epsU, tenU, pi, piLowD, ZERO, NEG_ZERO } = ctx;
  const signedZero = (neg: boolean): Comp => (neg ? NEG_ZERO : ZERO);
  const infinite = (neg: boolean): Comp => ({ v: new B(neg ? -Infinity : Infinity), r: zeroU, exact: true });
  const isExactZero = (c: Comp) => c.exact && c.v.isZero();
  const isInf = (c: Comp) => !c.v.isFinite() && !c.v.isNaN();
  const zeroVector = (x: Ball) => isExactZero(x.re) && isExactZero(x.im);
  const fail = (reason = "fail"): never => {
    // The gate walk of a circuit that holds an abs word is ±z. A word walk that
    // fails for an ordinary reason must not hand that circuit to the gates.
    throw new BallFail(useWords && reason === "fail" && subtreeHasAbs(root) ? "abs-gate" : reason);
  };
  /** Upper bound on one ulp of `w` at precision P, computed on DU. */
  const ulp = (w: Decimal): Decimal => up(w).mul(epsU);
  const WU = ctx.WU;
  const upWide = (a: Decimal, b: Decimal): Decimal => new WU(a).add(new WU(b));

  // Keys: interned integer combinations of atoms.
  const ids = new Map<string, number>();
  const combos: Map<number, number>[] = [];
  const keyOfPairs = (pairs: Array<[number, number]>): number => {
    const len = pairs.length;
    if (len === 0) return EMPTY;
    if (len > 1) pairs.sort((x, y) => x[0] - y[0]);
    let text = "C";
    for (let i = 0; i < len; i += 1) {
      const p = pairs[i]!;
      if (i > 0) text += ";";
      text += `${p[0]}:${p[1]}`;
    }
    let id = ids.get(text);
    if (id === undefined) {
      id = combos.length;
      ids.set(text, id);
      const m = new Map<number, number>();
      for (let i = 0; i < len; i += 1) m.set(pairs[i]![0], pairs[i]![1]);
      combos.push(m);
    }
    return id;
  };
  const EMPTY = 0;
  ids.set("C", 0);
  combos.push(new Map());
  const atomIds = new Map<string, number>();
  const atomKeyCache = new Map<string, number>();
  const atom = (text: string): number => {
    const cached = atomKeyCache.get(text);
    if (cached !== undefined) return cached;
    const a = atomIds.size + 1;
    atomIds.set(text, a);
    const id = combos.length;
    ids.set(`C${a}:1`, id);
    combos.push(new Map([[a, 1]]));
    atomKeyCache.set(text, id);
    return id;
  };
  const negKeyCache = new Map<number, number>();
  const keyNeg = (a: number): number => {
    if (a === EMPTY) return EMPTY;
    const cached = negKeyCache.get(a);
    if (cached !== undefined) return cached;
    const ca = combos[a];
    if (!ca || ca.size === 0) return EMPTY;
    const pairs: Array<[number, number]> = [];
    for (const [k, c] of ca) pairs.push([k, -c]);
    const id = keyOfPairs(pairs);
    negKeyCache.set(a, id);
    negKeyCache.set(id, a);
    return id;
  };
  const keyDiff = (a: number, b: number): number => {
    if (a === b) return EMPTY;
    if (b === EMPTY) return a;
    if (a === EMPTY) return keyNeg(b);
    const ca = combos[a];
    const cb = combos[b];
    if (!cb || cb.size === 0) return a;
    if (!ca || ca.size === 0) return keyNeg(b);
    const out = new Map(ca);
    for (const [k, c] of cb) {
      const next = (out.get(k) ?? 0) - c;
      if (next === 0) out.delete(k);
      else out.set(k, next);
    }
    if (out.size === 0) return EMPTY;
    const pairs: Array<[number, number]> = [];
    for (const [k, c] of out) pairs.push([k, c]);
    return keyOfPairs(pairs);
  };
  /** Exact value of each leaf atom R<v>. */
  const leafAtomValue = new Map<number, Decimal>();
  /**
   * A key that is an integer combination of leaf atoms only is that exact number: the
   * keys are sound (each atom is a function of exact values, and equal keys are equal
   * values), so e − (e − 2) with key 2·[1] is exactly 2. Null when an atom is not a leaf
   * or the sum does not fit in P digits.
   */
  const leafValue = (k: number): Decimal | null => {
    const combo = combos[k];
    if (!combo || combo.size === 0) return null;
    const terms: Decimal[] = [];
    let lo = Infinity;
    let hi = -Infinity;
    for (const [a, c] of combo) {
      const v = leafAtomValue.get(a);
      if (!v) return null;
      const t = v.mul(c);
      terms.push(t);
      lo = Math.min(lo, t.e - t.sd());
      hi = Math.max(hi, t.e);
    }
    const wide = hi - lo + 4 + Math.ceil(Math.log10(terms.length + 1));
    if (wide > P + 40) return null;
    const W = Decimal.clone({ precision: Math.max(wide, 20), rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
    let sum = new W(0);
    for (const t of terms) sum = sum.add(new W(t));
    if (sum.isZero() || sum.sd() > P) return null;
    return new B(sum);
  };
  /** Canonical representative of {k, -k} for even/odd real identities (cos, sin, ln|z|, atan2). */
  const absKey = (k: number): { k: number; neg: boolean } => {
    const combo = combos[k];
    if (!combo || combo.size === 0) return { k: EMPTY, neg: false };
    let minAtom = Infinity;
    let minCoeff = 0;
    for (const [a, c] of combo) {
      if (a < minAtom) {
        minAtom = a;
        minCoeff = c;
      }
    }
    return minCoeff < 0 ? { k: keyNeg(k), neg: true } : { k, neg: false };
  };
  const compKey = (c: Comp): number | undefined => c.key ?? (isExactZero(c) ? EMPTY : undefined);
  const ONE_KEY = atom("R1");
  const NEG_ONE_KEY = keyNeg(ONE_KEY);
  /** The ball each exp atom was taken of, and each ln atom of. */
  const expArg = new Map<number, Ball>();
  const lnArg = new Map<number, Ball>();
  const lnAtomArg = new Map<number, Ball>();
  /** Positive-real Comp whose ln produced this real-component key. */
  const lnMagArg = new Map<number, Comp>();

  const zeroBall = (re: Comp, im: Comp): Ball => {
    const key = !re.v.isNeg() && !im.v.isNeg() ? EMPTY : atom(`Z${re.v.isNeg() ? "-" : "+"}${im.v.isNeg() ? "-" : "+"}`);
    return { re, im, key };
  };

  /** q·π. The center is π at P digits times n/d, within a relative 10^(2−P). */
  const fromQ = (q: Q): Comp => {
    if (q.n === B0) return ZERO;
    const big = (x: bigint) => (x < B0 ? -x : x) > Q_LIMIT;
    const v = pi.mul(q.n.toString()).div(q.d.toString());
    if (big(q.n) || big(q.d)) return { v, r: up(v).mul(tenU), exact: false };
    return { v, r: up(v).mul(tenU), exact: false, q };
  };

  const subComp = (a: Comp, b: Comp): Comp => {
    if (isInf(a) || isInf(b)) {
      if (isInf(a) && isInf(b)) {
        if (a.v.isNeg() === b.v.isNeg()) fail("indeterminate");
        return a;
      }
      return isInf(a) ? a : infinite(!b.v.isNeg());
    }
    // Signed zeros follow IEEE subtraction, as decimal.js and exact mode do.
    if (isExactZero(a) && isExactZero(b)) {
      const v = a.v.sub(b.v);
      return v.isNeg() === a.v.isNeg() ? a : { v, r: zeroU, exact: true };
    }
    const qa = a.q ?? (isExactZero(a) ? Q0 : undefined);
    const qb = b.q ?? (isExactZero(b) ? Q0 : undefined);
    if (qa !== undefined && qb !== undefined) return fromQ(qSub(qa, qb));
    if (isExactZero(b)) return a;
    if (isExactZero(a)) {
      const kb = compKey(b);
      return { v: b.v.neg(), r: b.r, exact: b.exact, ...(kb !== undefined ? { key: keyNeg(kb) } : {}) };
    }
    const ka = compKey(a);
    const kb = compKey(b);
    let key: number | undefined;
    if (ka !== undefined && kb !== undefined) {
      key = keyDiff(ka, kb);
      if (key === EMPTY) return ZERO;
      const known = leafValue(key);
      if (known) return { v: known, r: zeroU, exact: true, key };
    }
    // Two exact finite points subtract exactly (rule 9, componentwise) when the difference fits in P digits.
    if (a.exact && b.exact && a.q === undefined && b.q === undefined) {
      const wide = Math.max(a.v.e, b.v.e) - Math.min(a.v.e - a.v.sd(), b.v.e - b.v.sd()) + 2;
      if (wide <= P) {
        const W = Decimal.clone({ precision: wide, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
        const exactV = new W(a.v).sub(new W(b.v));
        if (exactV.isFinite() && !exactV.isZero() && exactV.sd() <= P) return { v: new B(exactV), r: zeroU, exact: true, ...(key !== undefined ? { key } : {}) };
      }
    }
    const v = a.v.sub(b.v);
    if (!v.isFinite()) fail();
    return { v, r: a.r.add(b.r).add(ulp(v)), exact: false, ...(key !== undefined ? { key } : {}) };
  };

  const finishSub = (a: Ball, b: Ball, re: Comp, im: Comp, kind?: Axis): Ball => {
    if (keyCheckEnabled() && a.key !== undefined && a.key === b.key) guardSharedKey("sub", a, b);
    // a − 0 is a itself, signed zeros and key included. A new axis is not the same ball.
    if (re === a.re && im === a.im && kind === a.kind) return a;
    let out: Ball;
    if (re.exact && im.exact && re.v.isZero() && im.v.isZero()) out = zeroBall(re, im);
    else if (a.key !== undefined && b.key !== undefined) {
      const key = keyDiff(a.key, b.key);
      // Two finite values with one exact value subtract to an exact +0.
      out = key === EMPTY && !isInf(re) && !isInf(im) ? zeroBall(ZERO, ZERO) : { re, im, key };
    } else {
      out = { re, im };
    }
    return kind ? { ...out, kind } : out;
  };
  const negComp = (c: Comp): Comp => {
    const k = compKey(c);
    return { v: c.v.neg(), r: c.r, exact: c.exact, ...(c.q !== undefined ? { q: qNeg(c.q) } : {}), ...(k !== undefined ? { key: keyNeg(k) } : {}) };
  };
  /**
   * Negation keeps the axis. A real's absent imaginary part stays +0: flipping it to −0
   * would make the next add do (+0)+(−0)=+0 and drop a signed imaginary zero (Annex G G.5.2).
   */
  const negTyped = (b: Ball): Ball => ({
    re: b.kind === "imag" ? b.re : negComp(b.re),
    im: b.kind === "real" ? b.im : negComp(b.im),
    ...(b.key !== undefined ? { key: keyNeg(b.key) } : {}),
    ...(b.kind ? { kind: b.kind } : {}),
  });
  /**
   * Annex G G.5.2: a real is added only to the real part, an imaginary only to the
   * imaginary part. The other part is copied, so (+0)+(−0) never runs on it.
   * Two complexes stay on the four-part sum (the untyped path).
   */
  const addTyped = (a: Ball, b: Ball, sub: boolean): Ball => {
    const sb = sub ? negTyped(b) : b;
    const aR = a.kind === "real";
    const bR = sb.kind === "real";
    const aI = a.kind === "imag";
    const bI = sb.kind === "imag";
    let re: Comp;
    let im: Comp;
    if (aR && bR) {
      re = subComp(a.re, negComp(sb.re));
      im = ZERO;
    } else if (aI && bI) {
      re = ZERO;
      im = subComp(a.im, negComp(sb.im));
    } else if (aR && bI) {
      re = a.re;
      im = sb.im;
    } else if (aI && bR) {
      re = sb.re;
      im = a.im;
    } else if (aR) {
      re = subComp(a.re, negComp(sb.re));
      im = sb.im;
    } else if (bR) {
      re = subComp(a.re, negComp(sb.re));
      im = a.im;
    } else if (aI) {
      re = sb.re;
      im = subComp(a.im, negComp(sb.im));
    } else {
      re = a.re;
      im = subComp(a.im, negComp(sb.im));
    }
    const kind = a.kind && a.kind === sb.kind ? a.kind : undefined;
    // key(a)+key(sb) = key(a)−key(−sb). For a subtraction, sb is already −b, so this is key(a)−key(b).
    return finishSub(a, negTyped(sb), re, im, kind);
  };
  /**
   * Balls whose Annex G value differs from promoted arithmetic by the sign of an
   * exact zero. directOne must not run plusZero or bothSigns over these.
   */
  const annexKept = new WeakSet<Ball>();
  const sameZeroOrPart = (p: Comp, q: Comp): boolean => {
    if (isExactZero(p) && isExactZero(q)) return true;
    return p.exact === q.exact && p.v.eq(q.v) && p.r.eq(q.r) && p.v.isNeg() === q.v.isNeg();
  };
  /** Annex G when only an exact-zero sign moves. A different radius or magnitude stays promoted. */
  const keepAnnex = (annex: Ball, promo: Ball): Ball => {
    if (!sameZeroOrPart(annex.re, promo.re) || !sameZeroOrPart(annex.im, promo.im)) return promo;
    const signMoved = (p: Comp, q: Comp) => isExactZero(p) && isExactZero(q) && p.v.isNeg() !== q.v.isNeg();
    if (signMoved(annex.re, promo.re) || signMoved(annex.im, promo.im)) {
      // A nonzero part with a radius is not one of the exact signed-zero pins.
      // Keeping the annex sign there drops the other sign the old ball carried,
      // and a later add no longer widens that part into a bound.
      const point = (c: Comp) => c.exact || isExactZero(c);
      if (point(annex.re) && point(annex.im)) {
        annexKept.add(annex);
        return annex;
      }
      return promo;
    }
    return annex.kind && !promo.kind ? { ...promo, kind: annex.kind } : promo;
  };
  /**
   * The zero signs G.5 reads are certain: a flagged ball, or no exact zero on a part the
   * axis uses. A typed ball's absent part is not read.
   */
  const isSure = (b: Ball): boolean =>
    b.sure === true || (b.kind === "real" ? !isExactZero(b.re) : b.kind === "imag" ? !isExactZero(b.im) : !isExactZero(b.re) && !isExactZero(b.im));
  /**
   * keepAnnex on sure operands. The result is sure when each of its exact-zero parts
   * is the annex part with the annex sign.
   */
  const keepSure = (annex: Ball, promo: Ball): Ball => {
    const r = keepAnnex(annex, promo);
    const agrees = (p: Comp, q: Comp) => !isExactZero(p) || (isExactZero(q) && p.v.isNeg() === q.v.isNeg());
    if (!agrees(r.re, annex.re) || !agrees(r.im, annex.im)) return r;
    const out = { ...r, sure: true };
    if (annexKept.has(r)) annexKept.add(out);
    return out;
  };
  const subParts = (a: Ball, b: Ball): Ball => finishSub(a, b, subComp(a.re, b.re), subComp(a.im, b.im));
  const subBall = (a: Ball, b: Ball): Ball => {
    if (!a.kind && !b.kind) return subParts(a, b);
    // A zero sign G.5 would copy or move is not certain: the promoted, untyped difference.
    if (!isSure(a) || !isSure(b)) return subParts(a, b);
    return keepSure(addTyped(a, b, true), subParts(a, b));
  };
  /** a + b as a − (−b) when both are complex. A real or imaginary operand uses G.5.2. */
  const addBall = (a: Ball, b: Ball): Ball => {
    const negB: Ball = { re: negComp(b.re), im: negComp(b.im), ...(b.key !== undefined ? { key: keyNeg(b.key) } : {}) };
    const promo = (): Ball => {
      if (keyCheckEnabled() && a.key !== undefined && a.key === b.key) guardSharedKey("sub", a, b);
      return subParts(a, negB);
    };
    if (!a.kind && !b.kind) return promo();
    if (!isSure(a) || !isSure(b)) return promo();
    return keepSure(addTyped(a, b, false), promo());
  };

  /** cos and sin of an exact angle on an axis (0, ±1, signed zeros as exact mode snaps them), or null. */
  const axisTrig = (theta: Comp): { c: Decimal; s: Decimal } | null => {
    if (isExactZero(theta)) return { c: new B(1), s: theta.v };
    if (theta.q === undefined || (B2 * theta.q.n) % theta.q.d !== B0) return null;
    const k = Number(((((B2 * theta.q.n) / theta.q.d) % BigInt(4)) + BigInt(4)) % BigInt(4));
    return { c: new B(k === 0 ? 1 : k === 2 ? -1 : 0), s: new B(k === 1 ? 1 : k === 3 ? -1 : 0) };
  };

  /** Signs a cos or sin of the angle ball can take: both when the interval meets 0 (exact comparison). */
  const signsOf = (value: Decimal, radius: Decimal): boolean[] => (radius.isZero() || value.abs().gt(radius) ? [value.isNeg()] : [false, true]);

  /** Y with exp(ln(Y)) = Y, signed zeros included: finite, not 0, and no −0 part (ln(−5 − 0i) is the cut's −π). */
  const roundTrips = (y: Ball): boolean => {
    if (!y.re.v.isFinite() || !y.im.v.isFinite()) return false;
    if ((isExactZero(y.re) && y.re.v.isNeg()) || (isExactZero(y.im) && y.im.v.isNeg())) return false;
    return y.re.v.abs().gt(y.re.r) || y.im.v.abs().gt(y.im.r);
  };

  /** Im X in [−π, π), where ln(exp(X)) is X under this cut. Uses upward-rounded |Im| + r < piLow. */
  const principal = (x: Ball): boolean => {
    if (!x.re.v.isFinite()) return false;
    if (isExactZero(x.im)) return true;
    if (x.im.q !== undefined) return -x.im.q.d <= x.im.q.n && x.im.q.n < x.im.q.d;
    // |Im X| + r < π, the sum rounded up at P + 12 digits (a 20-digit π refused π − 10^(−120)).
    return upWide(x.im.v.abs(), x.im.r).lt(piLowD);
  };

  /** An exact finite nonzero point that no rounding touched, as (re, im), or null. */
  const exactPoint = (y: Ball): [Decimal, Decimal] | null => {
    if (!y.re.exact || !y.im.exact || y.re.q !== undefined || y.im.q !== undefined) return null;
    if (!y.re.v.isFinite() || !y.im.v.isFinite() || (y.re.v.isZero() && y.im.v.isZero())) return null;
    return [y.re.v, y.im.v];
  };
  /**
   * The exact value of exp(key) when the key is an integer combination of logs of exact
   * points (rule 9's q·x and x/q rows, by value rather than by word): Π Aₖ^cₖ. Null when an
   * atom is anything else, a power is large, or the quotient does not terminate in P digits.
   */
  const productMemo = new Map<number, Ball | null>();
  const exactProduct = (k: number): Ball | null => {
    if (productMemo.has(k)) return productMemo.get(k) as Ball | null;
    const got = exactProductOf(k);
    productMemo.set(k, got);
    return got;
  };
  const exactProductOf = (k: number): Ball | null => {
    const combo = combos[k];
    if (!combo || combo.size === 0) return null;
    // One atom (coefficient 1) may be the log of any finite nonzero ball Z, the rest logs of
    // exact real points rₖ: then the value is Z·R with R = Π rₖ^cₖ, part by part. A π
    // coefficient scales exactly ((q·R)·π), an exact 0 stays exact, a ball widens by |R|.
    let free: Ball | null = null;
    let allReal = true;
    for (const [aId, c] of combo) {
      const y = lnAtomArg.get(aId);
      if (!y || Math.abs(c) > 8) return null;
      const pt = exactPoint(y);
      if (pt && isExactZero(y.im)) continue;
      if (pt) {
        allReal = false;
        continue;
      }
      if (free || c !== 1 || !roundTrips(y)) return null;
      free = y;
    }
    if (free) {
      if (!allReal) return null;
      let r = QONE;
      for (const [aId, c] of combo) {
        const y = lnAtomArg.get(aId) as Ball;
        if (y === free) continue;
        const rk = qOfDecimal(y.re.v);
        for (let j = 0; j < Math.abs(c); j += 1) r = c > 0 ? qMul(r, rk) : qMul(r, qOf(rk.d, rk.n));
      }
      if (r.n === B0) return null;
      const rNeg = r.n < B0;
      const absR = up(new DU(r.n.toString()).div(new DU(r.d.toString())));
      const scale = (c: Comp): Comp | null => {
        if (!c.v.isFinite() || !c.r.isFinite()) return null;
        if (c.q !== undefined) {
          const qc = fromQ(qMul(c.q, r));
          return qc.q !== undefined ? qc : null;
        }
        if (isExactZero(c)) return signedZero(c.v.isNeg() !== rNeg);
        const v = c.v.mul(r.n.toString()).div(r.d.toString());
        if (c.exact) {
          const W = productClone(P);
          const t = new W(c.v).mul(r.n.toString());
          const exactV = t.div(r.d.toString());
          if (exactV.mul(r.d.toString()).eq(t) && exactV.sd() <= P) return { v: new B(exactV), r: zeroU, exact: true };
        }
        // Two roundings (the product and the quotient), each under one ulp of the result.
        return { v, r: c.r.mul(absR).add(ulp(v).mul(2)), exact: false };
      };
      const re = scale(free.re);
      const im = scale(free.im);
      if (!re || !im) return null;
      // Only the parts the scaling makes exact are worth taking; the caller keeps its own
      // ball (and that ball's part keys, which later cancellations read) for the rest.
      const sharp = (c: Comp) => c.exact || c.q !== undefined;
      if (!sharp(re) && !sharp(im)) return null;
      return { re, im, upgrade: true } as unknown as Ball;
    }
    const W = productClone(P);
    let nr = new W(1);
    let ni = new W(0);
    let dr = new W(1);
    let di = new W(0);
    for (const [aId, c] of combo) {
      const y = lnAtomArg.get(aId);
      const pt = y ? exactPoint(y) : null;
      if (!pt || Math.abs(c) > 8) return null;
      const [ar, ai] = [new W(pt[0]), new W(pt[1])];
      for (let j = 0; j < Math.abs(c); j += 1) {
        if (c > 0) [nr, ni] = [nr.mul(ar).sub(ni.mul(ai)), nr.mul(ai).add(ni.mul(ar))];
        else [dr, di] = [dr.mul(ar).sub(di.mul(ai)), dr.mul(ai).add(di.mul(ar))];
      }
      // Each product of exact decimals is exact while it fits; 4P digits is far past any we accept.
      if (Math.max(nr.sd(), ni.sd(), dr.sd(), di.sd()) > 2 * P) return null;
    }
    // N / D = N·conj(D) / |D|², exact only when the division terminates: check by multiplying back.
    const m2 = dr.mul(dr).add(di.mul(di));
    const tr = nr.mul(dr).add(ni.mul(di));
    const ti = ni.mul(dr).sub(nr.mul(di));
    const qr = tr.div(m2);
    const qi = ti.div(m2);
    if (!qr.mul(m2).eq(tr) || !qi.mul(m2).eq(ti) || qr.sd() > P || qi.sd() > P) return null;
    const part = (v: Decimal): Comp => (v.isZero() ? ZERO : leafComp(new B(v).toString()));
    const re = part(qr);
    const im = part(qi);
    if (!re.exact || !im.exact) return null;
    // The result's key is exp of the argument's key, as for any other exp, so ln of it returns that sum.
    const key = atom(`E${k}`);
    if (!expArg.has(key)) return null;
    return { re, im, key };
  };

  const expBalls = (x: Ball): Ball[] => {
    if (x.re.v.isNaN() || x.im.v.isNaN() || !x.im.v.isFinite()) fail("indeterminate");
    if (x.key !== undefined) {
      const y = lnArg.get(x.key);
      if (y && roundTrips(y)) return [y];
      const eKey = atom(`E${x.key}`);
      if (!expArg.has(eKey)) expArg.set(eKey, x);
      // exp(Σ cₖ·ln Aₖ) with integer cₖ is Π Aₖ^cₖ on every branch, since exp(ln A) = A.
      const product = exactProduct(x.key);
      if (product && !(product as Ball & { upgrade?: boolean }).upgrade) return [product];
      if (product) {
        // Z·R: the generic exp, with each part the scaling made exact put in its place.
        const raw = expBallsRaw(x);
        if (raw.length !== 1) return raw;
        const g = raw[0] as Ball;
        const sharp = (c: Comp) => c.exact || c.q !== undefined;
        return [{ re: sharp(product.re) ? product.re : g.re, im: sharp(product.im) ? product.im : g.im, ...(g.key !== undefined ? { key: g.key } : {}) }];
      }
    }
    return expBallsRaw(x);
  };

  const expRotComp = (unit: Decimal, mag: Comp): Comp => {
    if (unit.isZero()) return signedZero(unit.isNeg());
    if (!unit.isNeg()) return mag;
    const mk = compKey(mag);
    return { v: mag.v.neg(), r: mag.r, exact: mag.exact, ...(mk !== undefined ? { key: keyNeg(mk) } : {}) };
  };
  const expTrigPart = (unit: Decimal, reExactZero: boolean, m: Decimal, rad: Decimal, ek: number | undefined): Comp => {
    if (unit.isZero()) return signedZero(unit.isNeg());
    if (reExactZero) return { v: unit, r: zeroU, exact: true, key: unit.isNeg() ? NEG_ONE_KEY : ONE_KEY };
    return {
      v: unit.isNeg() ? m.neg() : m,
      r: rad,
      exact: false,
      ...(ek !== undefined ? { key: unit.isNeg() ? keyNeg(ek) : ek } : {}),
    };
  };
  const expBallsRaw = (x: Ball): Ball[] => {
    if (x.key !== undefined) {
      // The ln of an infinity y with a finite imaginary part dropped that part. An exp of a
      // combination of it rebuilds a value from the real direction alone.
      if (infLn.size > 0) {
        const atoms = combos[x.key];
        if (atoms) for (const [aId, coeff] of atoms) if (coeff > 0) for (const k of infLn) if (combos[k]?.has(aId)) fail("inf-sign");
      }
      if (lossyLn.size > 0) {
        const atoms = combos[x.key];
        if (atoms) for (const aId of atoms.keys()) for (const k of lossyLn) if (combos[k]?.has(aId)) fail("inf-sign");
      }
      // exp(ln(A) − ln(B)) is A / B for exact π-multiples and exact ±1, ±2, ±i.
      const combo = combos[x.key];
      if (combo && combo.size === 2) {
        let posAtom = -1;
        let negAtom = -1;
        for (const [aId, coeff] of combo) {
          if (coeff === 1) posAtom = aId;
          else if (coeff === -1) negAtom = aId;
        }
        if (posAtom !== -1 && negAtom !== -1) {
          const a = lnAtomArg.get(posAtom);
          const b = lnAtomArg.get(negAtom);
          if (a && b && roundTrips(a) && roundTrips(b)) {
            const key = atom(`E${x.key}`);
            if (!expArg.has(key)) expArg.set(key, x);
            if (isExactZero(a.re) && a.im.q !== undefined) {
              if (isExactZero(b.im) && b.re.exact && (b.re.v.abs().eq(1) || b.re.v.abs().eq(2))) {
                return [{ re: ZERO, im: fromQ(qMul(a.im.q, qOf(B1, BigInt(b.re.v.toNumber())))), key }];
              }
              if (isExactZero(b.re) && b.im.exact && b.im.v.abs().eq(1)) {
                return [{ re: fromQ(qMul(a.im.q, qOf(BigInt(b.im.v.toNumber())))), im: ZERO, key }];
              }
            }
            if (isExactZero(a.im) && a.re.q !== undefined) {
              if (isExactZero(b.im) && b.re.exact && (b.re.v.abs().eq(1) || b.re.v.abs().eq(2))) {
                return [{ re: fromQ(qMul(a.re.q, qOf(B1, BigInt(b.re.v.toNumber())))), im: ZERO, key }];
              }
            }
          }
        }
      }
    }
    const key = x.key !== undefined ? atom(`E${x.key}`) : undefined;
    if (key !== undefined && !expArg.has(key)) expArg.set(key, x);
    const trig = axisTrig(x.im);
    const r = trig ? zeroU : x.im.r.add(tenU);
    const cs = trig ? { cos: trig.c, sin: trig.s } : cosSinBall(x.im.v, ctx);
    const cos = cs.cos;
    const sin = cs.sin;
    if (isInf(x.re)) {
      if (!x.re.exact) fail();
      const out: Ball[] = [];
      if (x.re.v.isNeg()) {
        // exp(−∞ + iθ) is 0 with the signs of cos θ and sin θ, which a later ln reads.
        for (const cNeg of signsOf(cos, r)) for (const sNeg of signsOf(sin, r)) out.push(zeroBall(signedZero(cNeg), signedZero(sNeg)));
        // One candidate is the value exp of that key; several are several values.
        return out.length === 1 ? [{ ...(out[0] as Ball), key }] : out;
      }
      // exp(+∞ + iθ): a cos or sin under 10^(−15) is that axis (a signed 0), any other ±∞.
      // No snap: an exact 0 only on an exact axis angle, ±∞ only when the interval excludes 0.
      const parts = (value: Decimal): Comp[] => {
        if (trig && value.isZero()) return [signedZero(value.isNeg())];
        if (value.abs().gt(r)) return [infinite(value.isNeg())];
        return fail("inf-angle");
      };
      for (const re of parts(cos)) for (const im of parts(sin)) out.push({ re, im });
      return out.length === 1 ? [{ ...(out[0] as Ball), key }] : out;
    }
    if (!x.re.r.isFinite() || !x.im.r.isFinite()) fail();
    if (zeroVector(x)) return [{ re: { v: ctx.oneB, r: zeroU, exact: true, key: ONE_KEY }, im: signedZero(x.im.v.isNeg()), key }];
    const m = expCenter(x.re.v);
    if (!m.isFinite() || m.isZero()) fail("overflow");
    const mUp = up(m).mul(oneU.add(epsU.mul(2)));
    const d = x.re.r.add(trig ? zeroU : x.im.r);
    // |e^(z+δ) − e^z| ≤ e^Re z · (e^|δ| − 1).
    // For d ≤ 1: e^d − 1 ≤ d·(1 + d) (polynomial, no exp(d)−1 cancellation).
    // For d > 1: e^d − 1 ≤ d·e^d · duBump.
    let stretch = zeroU;
    if (!d.isZero()) {
      const factor = d.lte(1) ? d.mul(oneU.add(d)) : d.mul(d.exp()).mul(duBump);
      if (!factor.isFinite()) fail();
      stretch = mUp.mul(factor);
    }
    if (!stretch.isFinite()) fail();
    const rk = compKey(x.re);
    if (trig) {
      // exp(ln(A) + i·kπ/2) = A · i^k when A is a known positive real Comp (keeps exactness on 6*i, 4*i, 0.00005*i).
      if (rk !== undefined) {
        const mag = lnMagArg.get(rk);
        if (mag && !mag.v.isNeg() && mag.v.gt(mag.r)) {
          return [{ re: expRotComp(trig.c, mag), im: expRotComp(trig.s, mag), key }];
        }
      }
      const ek = rk !== undefined ? atom(`RE${rk}`) : undefined;
      const reExactZero = x.re.exact && x.re.v.isZero();
      const rad = reExactZero ? zeroU : stretch.add(mUp.mul(tenU));
      return [{ re: expTrigPart(trig.c, reExactZero, m, rad, ek), im: expTrigPart(trig.s, reExactZero, m, rad, ek), key }];
    }
    const round = mUp.mul(epsU.mul(8));
    const rad = stretch.add(round);
    const ik = compKey(x.im);
    let cosKey: number | undefined;
    let sinKey: number | undefined;
    if (rk !== undefined && ik !== undefined) {
      const absIm = absKey(ik);
      cosKey = atom(`EC${rk},${absIm.k}`);
      const sinAtom = atom(`ES${rk},${absIm.k}`);
      sinKey = absIm.neg ? keyNeg(sinAtom) : sinAtom;
    }
    return [
      {
        re: { v: m.mul(cos), r: rad, exact: false, ...(cosKey !== undefined ? { key: cosKey } : {}) },
        im: { v: m.mul(sin), r: rad, exact: false, ...(sinKey !== undefined ? { key: sinKey } : {}) },
        key,
      },
    ];
  };

  /** Keys of an ln of an infinity with a finite imaginary part: an exp of one cannot rebuild its argument. */
  const lossyLn = new Set<number>();
  let lossyCount = 0;
  /** Keys of an ln of an infinity: exp(+ln y) rebuilds y from its real direction alone. */
  const infLn = new Set<number>();
  const lnBalls = (y: Ball): Ball[] => {
    const out = lnBallsRaw(y);
    if (!isInf(y.re) && !isInf(y.im)) return out;
    return out.map((o) => {
      const k = o.key ?? atom(`NI${lossyCount++}`);
      infLn.add(k);
      return { ...o, key: k };
    });
  };
  const lnBallsRaw = (y: Ball): Ball[] => {
    const key = y.key !== undefined ? atom(`N${y.key}`) : undefined;
    if (key !== undefined && !lnArg.has(key)) {
      lnArg.set(key, y);
      const aId = atomIds.get(`N${y.key}`);
      if (aId !== undefined) lnAtomArg.set(aId, y);
    }
    if (y.key !== undefined) {
      // ln(exp(X)) is X when Im X lies in [−π, π). For any exact half-integer q·π,
      // ln(exp(a + i·qπ)) = a + i·wrapLower(q)·π with the exact same real part a.
      const x = expArg.get(y.key);
      if (x && (x.re.v.isFinite() || (isInf(x.re) && x.re.v.isNeg()))) {
        if (zeroVector(y)) sawLn0 = true;
        if (principal(x)) return [isExactZero(x.re) && x.re.v.isNeg() ? { ...x, re: ZERO, key: undefined, sure: undefined } : x];
        // ln(exp(a + iqπ)) = a + i·wrap(q)·π for every exact rational q (exp has period 2πi).
        if (x.im.q !== undefined) {
          const re = isExactZero(x.re) && x.re.v.isNeg() ? ZERO : x.re;
          return [{ re, im: fromQ(qWrap(x.im.q)), key }];
        }
      }
    }
    // Both parts infinite: the quadrant (G.6.3.2). +∞+i∞ is π/4, −∞+i∞ is 3π/4,
    // and the lower half is the conjugate.
    if (isInf(y.re) && y.re.exact && isInf(y.im) && y.im.exact) {
      const reNeg = y.re.v.isNeg();
      const imNeg = y.im.v.isNeg();
      const threeQ = qOf(BigInt(3), BigInt(4));
      const quarter = qOf(B1, BigInt(4));
      const q = reNeg ? (imNeg ? qNeg(threeQ) : threeQ) : imNeg ? qNeg(quarter) : quarter;
      return [{ re: infinite(false), im: fromQ(q), key }];
    }
    // A finite real (zero or not) beside an exact imaginary infinity is ±π/2.
    if (isInf(y.im) && y.im.exact && y.re.v.isFinite() && y.re.r.isFinite()) {
      return [{ re: infinite(false), im: fromQ(y.im.v.isNeg() ? qNeg(QHALF) : QHALF), key }];
    }
    // (b1) dirLowerLog: an exact real ±∞ and any finite imag ball ψ.
    // ln(+∞ + iψ) = +∞, with imag an exact 0 of sign sgn ψ (both signs when ψ contains 0).
    // ln(−∞ + iψ) = +∞ + iπ when ψ > 0, and +∞ − iπ when ψ < 0.
    // Both exact zeros take −π here. lnUpper then lifts an exact +0 to +π and
    // leaves an exact −0 on this lower bank. A non-exact ψ that contains 0 on
    // the −∞ side is π against −π, so it is refused.
    if (isInf(y.re) && y.re.exact && y.im.v.isFinite() && y.im.r.isFinite()) {
      const psiPos = y.im.v.gt(y.im.r);
      const psiNeg = y.im.v.isNeg() && y.im.v.abs().gt(y.im.r);
      const psiExact = isExactZero(y.im);
      // A finite part that is a number of the circuit's own (1, 0.5), not an angle (a multiple of π, as ln i gives).
      const settledPsi = (psiPos || psiNeg) && y.im.q === undefined;
      if (y.re.v.isNeg()) {
        if (!psiExact && !psiPos && !psiNeg) fail();
        const im = psiPos ? fromQ(QONE) : fromQ(qNeg(QONE));
        // exp(ln y) is not y here: the finite imaginary part is gone, so an exp of this
        // ln must not rebuild y from the real direction alone.
        if (settledPsi) {
          const lossy = key ?? atom(`NL${lossyCount++}`);
          lossyLn.add(lossy);
          return [{ re: infinite(false), im, key: lossy }];
        }
        return [{ re: infinite(false), im, key }];
      }
      const lossyKey = settledPsi ? (key ?? atom(`NL${lossyCount++}`)) : key;
      if (settledPsi && lossyKey !== undefined) lossyLn.add(lossyKey);
      const zeros = psiExact ? [y.im.v.isNeg()] : psiPos ? [false] : psiNeg ? [true] : [false, true];
      return zeros.map((neg) => ({ re: infinite(false), im: signedZero(neg), ...(zeros.length === 1 ? { key: lossyKey } : {}) }));
    }
    if (!y.re.v.isFinite() || !y.im.v.isFinite()) fail();
    if (zeroVector(y)) sawLn0 = true;
    if (zeroVector(y)) return [{ re: infinite(true), im: y.re.v.isNeg() ? fromQ(qNeg(QONE)) : signedZero(y.im.v.isNeg()), key }];
    if (isExactZero(y.im) && y.re.exact && y.re.v.eq(1)) return [{ re: ZERO, im: signedZero(y.im.v.isNeg()), key }];
    if (isExactZero(y.im) && y.re.exact && y.re.v.eq(-1)) return [{ re: ZERO, im: fromQ(qNeg(QONE)), key }];
    if (isExactZero(y.re) && y.im.exact && y.im.v.abs().eq(1)) return [{ re: ZERO, im: fromQ(y.im.v.isNeg() ? qNeg(QHALF) : QHALF), key }];
    // Exact center-vs-radius comparisons (never v ± r under ROUND_HALF_UP).
    const reStrictlyPos = y.re.v.gt(y.re.r);
    const reStrictlyNeg = y.re.v.isNeg() && y.re.v.abs().gt(y.re.r);
    const reLoLeZero = !reStrictlyPos;
    const imStrictlyPos = y.im.v.gt(y.im.r);
    const imStrictlyNeg = y.im.v.isNeg() && y.im.v.abs().gt(y.im.r);
    const imContainsZero = y.im.v.abs().lte(y.im.r);
    if (y.re.v.abs().lte(y.re.r) && imContainsZero) fail();
    const rho = y.re.r.add(y.im.r);
    const h = fastHypot(y.re.v, y.im.v, B);
    if (!h.isFinite() || h.isZero()) fail();
    // Sound lower bound on dist(0, Z) computed on DD: max(|x|-rx, |y|-ry, |c|*(1-ten)-rho).
    const dx = y.re.v.abs().gt(y.re.r) ? dn(y.re.v).sub(new DU(y.re.r)) : zeroD;
    const dy = y.im.v.abs().gt(y.im.r) ? dn(y.im.v).sub(new DU(y.im.r)) : zeroD;
    const hLow = dn(h).mul(oneD.sub(new DD(tenU)));
    const hDist = hLow.gt(rho) ? hLow.sub(new DD(rho)) : zeroD;
    const dist = DD.max(dx, dy, hDist);
    if (!dist.isFinite() || dist.lte(0)) fail();
    const ims: Comp[] = [];
    if (isExactZero(y.im)) {
      if (reStrictlyPos) ims.push(signedZero(y.im.v.isNeg()));
      else if (reStrictlyNeg) ims.push(fromQ(qNeg(QONE)));
      else fail();
    } else if (isExactZero(y.re)) {
      if (imStrictlyPos) ims.push(fromQ(QHALF));
      else if (imStrictlyNeg) ims.push(fromQ(qNeg(QHALF)));
      else fail();
    } else if (reLoLeZero && imContainsZero) {
      // The rectangle meets the negative real axis, where Arg jumps from π to −π.
      // Carry both sides, each within asin(|Im|/|z|) ≤ (π/2)·|Im|/dist(0, Z).
      if (!reStrictlyNeg) fail();
      const imMax = up(y.im.v).add(y.im.r);
      const span = imMax.div(dist).mul("1.6");
      if (!span.lt(1)) fail();
      const half = span.div(2);
      const halfB = new B(half.toString());
      ims.push({ v: pi.neg().add(halfB), r: half.add(tenU.mul(4)), exact: false });
      ims.push({ v: pi.sub(halfB), r: half.add(tenU.mul(4)), exact: false });
    } else {
      // On any convex rectangle off the cut, |L(z) − L(c)| ≤ ρ / dist(0, Z).
      const yrk = compKey(y.re);
      const yik = compKey(y.im);
      let imKey: number | undefined;
      if (reStrictlyPos && yrk !== undefined && yik !== undefined) {
        const absIm = absKey(yik);
        const atAtom = atom(`AT${yrk},${absIm.k}`);
        imKey = absIm.neg ? keyNeg(atAtom) : atAtom;
      }
      ims.push({ v: atan2Ball(y.im.v, y.re.v, ctx), r: rho.div(dist).add(tenU.mul(4)), exact: false, ...(imKey !== undefined ? { key: imKey } : {}) });
    }
    const lnv = lnPosBall(h, ctx);
    // |ln|z+δ| − ln|z|| ≤ ρ / dist(0, Z), plus rounding of |z| and of ln.
    const spread = rho.isZero() ? zeroU : rho.div(dist);
    const yrk = compKey(y.re);
    const yik = compKey(y.im);
    const reKey = yrk !== undefined && yik !== undefined ? atom(`LM${absKey(yrk).k},${absKey(yik).k}`) : undefined;
    if (reKey !== undefined && !lnMagArg.has(reKey)) {
      if (isExactZero(y.im) && reStrictlyPos) lnMagArg.set(reKey, y.re);
      else if (isExactZero(y.im) && reStrictlyNeg) {
        const mk = compKey(y.re);
        lnMagArg.set(reKey, { v: y.re.v.neg(), r: y.re.r, exact: y.re.exact, ...(mk !== undefined ? { key: keyNeg(mk) } : {}) });
      } else if (isExactZero(y.re) && imStrictlyPos) lnMagArg.set(reKey, y.im);
      else if (isExactZero(y.re) && imStrictlyNeg) {
        const mk = compKey(y.im);
        lnMagArg.set(reKey, { v: y.im.v.neg(), r: y.im.r, exact: y.im.exact, ...(mk !== undefined ? { key: keyNeg(mk) } : {}) });
      }
    }
    const re: Comp = { v: lnv, r: spread.add(tenU).add(up(lnv).mul(tenU)), exact: false, ...(reKey !== undefined ? { key: reKey } : {}) };
    // Two candidates are two values, so neither keeps the key.
    return ims.length === 1 ? [{ re, im: ims[0] as Comp, key }] : ims.map((im) => ({ re, im }));
  };

  /** Every value and every exactness claim of y is already x's, so keeping x alone loses nothing. */
  const covers = (x: Comp, y: Comp): boolean => {
    if (x === y) return true;
    if ((x.key !== undefined && x.key !== y.key) || (x.q !== undefined && (y.q === undefined || !qEq(x.q, y.q)))) return false;
    if (x.exact || !x.v.isFinite() || !y.v.isFinite()) return x.exact && y.exact && x.v.eq(y.v) && x.v.isNeg() === y.v.isNeg();
    const gap = up(Decimal.max(new WU(x.v).sub(new WU(y.v)), new WU(y.v).sub(new WU(x.v))));
    return gap.add(y.r).lte(x.r);
  };

  const unitePart = (x: Comp, y: Comp): Comp | null => {
    if (x.exact && y.exact) return x.v.eq(y.v) && x.v.isNeg() === y.v.isNeg() ? x : null;
    if (x.q !== undefined && y.q !== undefined && qEq(x.q, y.q)) return x;
    if (!x.v.isFinite() || !y.v.isFinite()) return null;
    // Midpoint of the two centers, with radius enclosing both intervals on DU.
    const v = x.v.add(y.v).div(2);
    if (!v.isFinite()) return null;
    const dx = x.v.sub(v);
    const dy = y.v.sub(v);
    const rx = up(dx).add(ulp(dx)).add(x.r);
    const ry = up(dy).add(ulp(dy)).add(y.r);
    const r = DU.max(rx, ry).add(ulp(v));
    if (!r.isFinite() || r.gt(DU.max(x.r, y.r).mul(4))) return null;
    return { v, r, exact: false };
  };

  /** One ball holding both, when they nearly coincide (two branches that exp brought back together). */
  const unite = (a: Ball, b: Ball): Ball | null => {
    // An equal key alone does not drop a candidate: the ball kept has to hold the other one.
    if (a.key !== undefined && a.key === b.key) {
      if (keyCheckEnabled()) guardSharedKey("merge", a, b);
      if (covers(a.re, b.re) && covers(a.im, b.im)) return a;
      if (covers(b.re, a.re) && covers(b.im, a.im)) return b;
    }
    const re = unitePart(a.re, b.re);
    const im = unitePart(a.im, b.im);
    return re && im ? { re, im } : null;
  };

  const gate = (xs: Ball[], ys: Ball[]): Ball[] => {
    const out: Ball[] = [];
    const lns = ys.flatMap(lnBalls);
    for (const ex of xs.flatMap(expBalls)) {
      for (const l of lns) {
        let next = subBall(ex, l);
        for (let k = 0; k < out.length; k += 1) {
          const joined = unite(out[k] as Ball, next);
          if (joined) {
            out.splice(k, 1);
            next = joined;
            k = -1;
          }
        }
        out.push(next);
        if (out.length > MAX_BRANCHES) fail();
      }
    }
    return out;
  };

  const leafComp = (val: Decimal.Value): Comp => {
    const raw = new B(val);
    if (!raw.isFinite()) fail();
    // A wide exact integer (sd > P) would lose digits on the first rounded op on B;
    // round it into P digits up front and charge one ulp to its radius.
    if (raw.sd() > P) {
      const v = raw.toSignificantDigits(P);
      return { v, r: ulp(v), exact: false };
    }
    if (raw.isZero()) return { v: raw, r: zeroU, exact: true, key: EMPTY };
    const absAtom = atom(`R${raw.abs().toString()}`);
    const aId = atomIds.get(`R${raw.abs().toString()}`);
    if (aId !== undefined) leafAtomValue.set(aId, raw.abs());
    return { v: raw, r: zeroU, exact: true, key: raw.isNeg() ? keyNeg(absAtom) : absAtom };
  };

  const leaf = (re: Decimal.Value, im: Decimal.Value): Ball => {
    const a = leafComp(re);
    const b = leafComp(im);
    const ball: Ball = { re: a, im: b };
    if (isExactZero(a) && isExactZero(b)) return zeroBall(a, b);
    if (a.exact && b.exact) return { ...ball, key: atom(`L${a.v.toString()},${b.v.toString()}`) };
    return ball;
  };

  // ---- Direct ball arithmetic for a recognized operation word (OP_WORDS). ----
  const finiteBall = (x: Ball) => x.re.v.isFinite() && x.im.v.isFinite() && x.re.r.isFinite() && x.im.r.isFinite();
  const nonFiniteBall = (b: Ball) => !finiteBall(b);
  const negZeroPart = (x: Ball) => (isExactZero(x.re) && x.re.v.isNeg()) || (isExactZero(x.im) && x.im.v.isNeg());
  /** x·y on one part: the product of centers, |x|·ry + |y|·rx + rx·ry, and one ulp. */
  const mulPart = (x: Comp, y: Comp): Comp => {
    if (isExactZero(x) || isExactZero(y)) {
      const z = isExactZero(x) ? x : y;
      const other = z === x ? y : x;
      // sign(0·a) = sign(a) when a is exact or its ball stays off 0. Otherwise the
      // sign is not known: +0 lets the caller carry both signs, as before.
      if (other.v.isFinite() && other.r.isFinite() && (isExactZero(other) || other.v.abs().gt(other.r))) {
        return z.v.isNeg() !== other.v.isNeg() ? NEG_ZERO : ZERO;
      }
      return ZERO;
    }
    // A π coefficient times an exact rational stays a π coefficient.
    const exactRat = (c: Comp) => c.exact && c.q === undefined && c.v.isFinite();
    if (x.q !== undefined && exactRat(y)) return fromQ(qMul(x.q, qOfDecimal(y.v)));
    if (y.q !== undefined && exactRat(x)) return fromQ(qMul(y.q, qOfDecimal(x.v)));
    const v = x.v.mul(y.v);
    if (x.exact && y.exact && x.q === undefined && y.q === undefined) {
      const W = productClone(P);
      const t = new W(x.v).mul(new W(y.v));
      if (t.sd() <= P) return { v: new B(t), r: zeroU, exact: true };
    }
    return { v, r: up(x.v).mul(y.r).add(up(y.v).mul(x.r)).add(x.r.mul(y.r)).add(ulp(v)), exact: false };
  };
  /** a − b of two parts, without their keys (a product's part keys are not the factors'). */
  const plainSub = (a: Comp, b: Comp): Comp => subComp({ v: a.v, r: a.r, exact: a.exact, ...(a.q !== undefined ? { q: a.q } : {}) }, { v: b.v, r: b.r, exact: b.exact, ...(b.q !== undefined ? { q: b.q } : {}) });
  /**
   * Finite signed-zero product. A zero factor keeps sign(x) XOR sign(y); mulPart would return +0.
   * That sign is known only when both factors' signs are: an exact zero, or a part that
   * excludes 0. A zero times a ball that straddles 0 (or 0·∞) is null: the caller keeps
   * the promoted product and its sign-unknown zero.
   */
  const knownSign = (c: Comp): boolean => isExactZero(c) || (c.v.isFinite() && c.r.isFinite() && !c.v.isZero() && c.v.abs().gt(c.r));
  const mulZero = (x: Comp, y: Comp): Comp | null => {
    if (!isExactZero(x) && !isExactZero(y)) return mulPart(x, y);
    if (!knownSign(x) || !knownSign(y)) return null;
    return signedZero(x.v.isNeg() !== y.v.isNeg());
  };
  /**
   * Annex G G.5.1. A real or imaginary operand is not promoted, so a real times a
   * complex scales each part and never adds (+0) to a signed imaginary zero.
   * Two complexes keep the four-multiply formula.
   */
  const mulPromo = (x: Ball, y: Ball): Ball => ({
    re: plainSub(mulPart(x.re, y.re), mulPart(x.im, y.im)),
    im: plainSub(mulPart(x.re, y.im), negComp(mulPart(x.im, y.re))),
  });
  const negMaybeComp = (c: Comp | null): Comp | null => (c ? negComp(c) : null);
  const mulBall = (x: Ball, y: Ball): Ball => {
    const promo = mulPromo(x, y);
    const kx = x.kind;
    const ky = y.kind;
    if (!kx && !ky) return promo;
    // G.5 reads the factors' zero signs. A zero from a gate walk has none: promoted.
    if (!isSure(x) || !isSure(y)) return promo;
    const parts: [Comp | null, Comp | null, Axis | undefined] =
      kx === "real" && ky === "real" ? [mulZero(x.re, y.re), ZERO, "real"]
      : kx === "imag" && ky === "imag" ? [negMaybeComp(mulZero(x.im, y.im)), ZERO, "real"]
      : kx === "real" && ky === "imag" ? [ZERO, mulZero(x.re, y.im), "imag"]
      : kx === "imag" && ky === "real" ? [ZERO, mulZero(y.re, x.im), "imag"]
      : kx === "real" ? [mulZero(x.re, y.re), mulZero(x.re, y.im), undefined]
      : ky === "real" ? [mulZero(y.re, x.re), mulZero(y.re, x.im), undefined]
      : kx === "imag" ? [negMaybeComp(mulZero(x.im, y.im)), mulZero(x.im, y.re), undefined]
      : [negMaybeComp(mulZero(y.im, x.im)), mulZero(y.im, x.re), undefined];
    const [re, im, kind] = parts;
    // A zero sign the factors do not fix: the promoted product, untyped, so the caller
    // carries that zero as both signs.
    if (!re || !im) return promo;
    return keepSure({ re, im, ...(kind ? { kind } : {}) }, promo);
  };
  /** p / m for a real ball m that excludes 0: |p/m − p₀/m₀| ≤ (rp + |p₀/m₀|·rm) / (|m₀| − rm). */
  const divReal = (p: Comp, m: Comp): Comp | null => {
    if (!m.v.abs().gt(m.r)) return null;
    if (isExactZero(p)) return ZERO;
    // A π coefficient over an exact rational stays a π coefficient.
    if (p.q !== undefined && m.exact && m.q === undefined) {
      const mq = qOfDecimal(m.v);
      return fromQ(qMul(p.q, qOf(mq.d, mq.n)));
    }
    const v = p.v.div(m.v);
    if (p.exact && m.exact && p.q === undefined && m.q === undefined) {
      const W = productClone(P);
      const t = new W(p.v).div(new W(m.v));
      if (t.mul(new W(m.v)).eq(new W(p.v)) && t.sd() <= P) return { v: new B(t), r: zeroU, exact: true };
    }
    const low = dn(m.v).sub(new DU(m.r));
    if (!low.gt(0)) return null;
    return { v, r: p.r.add(up(v).mul(m.r)).div(low).add(ulp(v).mul(2)), exact: false };
  };
  const divBall = (x: Ball, y: Ball): Ball | null => {
    // x / y = x·conj(y) / |y|². Promoted conj flips a real's absent +0 into −0.
    const promoNum = mulPromo(x, { re: y.re, im: negComp(y.im) });
    const promoM = plainSub(mulPart(y.re, y.re), negComp(mulPart(y.im, y.im)));
    const promoRe = divReal(promoNum.re, promoM);
    const promoIm = divReal(promoNum.im, promoM);
    const promo = promoRe && promoIm ? { re: promoRe, im: promoIm } : null;
    if (!x.kind && !y.kind) return promo;
    if (!isSure(x) || !isSure(y)) return promo;
    const yConj: Ball =
      y.kind === "real"
        ? { re: y.re, im: ZERO, kind: "real" }
        : y.kind === "imag"
          ? { re: ZERO, im: negComp(y.im), kind: "imag" }
          : { re: y.re, im: negComp(y.im) };
    const num = mulBall(x, yConj);
    const m2 = y.kind === "real" ? mulPart(y.re, y.re) : y.kind === "imag" ? mulPart(y.im, y.im) : plainSub(mulPart(y.re, y.re), negComp(mulPart(y.im, y.im)));
    const re = divReal(num.re, m2);
    const im = divReal(num.im, m2);
    if (!re || !im) return promo;
    let kind = num.kind;
    if (y.kind === "imag") kind = num.kind === "real" ? "imag" : num.kind === "imag" ? "real" : undefined;
    if (!y.kind) kind = undefined;
    const annex = { re: kind === "imag" ? ZERO : re, im: kind === "real" ? ZERO : im, ...(kind ? { kind } : {}) };
    return promo ? keepAnnex(annex, promo) : annex;
  };
  const halfComp = (c: Comp): Comp => {
    if (c.q !== undefined) return fromQ(qMul(c.q, QHALF));
    if (isExactZero(c)) return c;
    const v = c.v.div(2);
    if (c.exact && v.sd() <= P) return { v, r: zeroU, exact: true };
    return { v, r: c.r.div(2).add(ulp(v)), exact: false };
  };
  /** The principal log on Lean's upper bank: an exact negative real with Im +0 gets +iπ, not the gate's −iπ. Im −0 stays on the lower bank. */
  const lnUpper = (x: Ball): Ball[] =>
    lnBalls(x).map((l) => {
      // Same value as the gate's log except on the negative real axis, so it keeps that key there.
      if (isExactZero(x.im) && !x.im.v.isNeg() && x.re.v.isNeg() && l.im.q !== undefined && l.im.q.n === -l.im.q.d) {
        return { re: l.re, im: fromQ(QONE), ...(x.key !== undefined ? { key: atom(`NU${x.key}`) } : {}) };
      }
      return l;
    });
  // `signed` is the third enclosure. It runs only after both normal enclosures
  // refuse. It carries an exact −0 through add, sub and mul (the gate walk of
  // those words logs −0 and the power-of-ten lift overflows) and applies the word
  // to every pair of operand candidates. The normal enclosures do not, so a row
  // they already decide is unchanged.
  const carryZero = budget.signed === true;
  /** True when the walk hit a branch where `signed: true` (`carryZero`) would behave differently. */
  let signedDiff = false;
  // ln(−∞ + 0i) is +∞ + iπ (Annex G). The mul and div gates keep only the infinite
  // part, so a real scale was certified as a real infinity: ln(−∞)·(−1) as −∞,
  // ln(−∞)/2 as +∞. Division and doubling stay on the root word: those templates
  // also match a subtree, and replacing that subtree changes the gates around it.
  // A product does not. (−1)·ln(−0) inside exp was left to the gates, which dropped
  // π, and exp(−ln(−0)) + 0 certified +∞. An i-turn is left to the gates.
  const offAxisRealInf = (b: Ball): boolean =>
    isInf(b.re) && b.re.exact && b.im.v.isFinite() && b.im.r.isFinite() && b.im.v.abs().gt(b.im.r);
  const realFactor = (b: Ball): Comp | null =>
    isExactZero(b.im) && !b.im.v.isNeg() && b.re.v.isFinite() && b.re.r.isFinite() && !isExactZero(b.re) && b.re.v.abs().gt(b.re.r) ? b.re : null;
  const scalePartner = (inf: Ball, by: Comp, divide: boolean): Ball | null => {
    const im = divide ? divReal(inf.im, by) : mulPart(inf.im, by);
    if (!im || !im.v.isFinite() || !im.r.isFinite()) return null;
    return { re: infinite(inf.re.v.isNeg() !== by.v.isNeg()), im };
  };
  const scaleOffAxis = (op: string, x: Ball, y: Ball | undefined, atRoot: boolean): Ball[] | null => {
    if (!atRoot && op !== "mul") return null;
    const xOff = offAxisRealInf(x);
    const yOff = !!y && offAxisRealInf(y);
    if (!xOff && !yOff) return null;
    if (op === "neg" && xOff && !y) {
      const im = negComp(x.im);
      return im.v.isFinite() && im.r.isFinite() ? [{ re: infinite(!x.re.v.isNeg()), im }] : null;
    }
    if ((op === "twoMul" || op === "mulTwo") && xOff) {
      const hit = scalePartner(x, { v: new B(2), r: zeroU, exact: true }, false);
      return hit ? [hit] : null;
    }
    if (op === "divTwo" && xOff) {
      const im = halfComp(x.im);
      return im.v.isFinite() && im.r.isFinite() ? [{ re: infinite(x.re.v.isNeg()), im }] : null;
    }
    if (op === "mul" && y) {
      const inf = xOff && !yOff ? x : yOff && !xOff ? y : null;
      const by = inf === x ? realFactor(y) : inf === y ? realFactor(x) : null;
      if (!inf || !by) return null;
      const hit = scalePartner(inf, by, false);
      return hit ? [hit] : null;
    }
    if (op === "div" && y && xOff && !yOff) {
      const by = realFactor(y);
      if (!by) return null;
      const hit = scalePartner(x, by, true);
      return hit ? [hit] : null;
    }
    return null;
  };
  /**
   * |z| as a real component. An exact rational whose square is a perfect square is
   * that rational. Anything else is √(re² + im²), with re² + im² formed as
   * (re²) − (−im²) so the sum is a subtraction of a negation. A π coefficient is
   * not a plain length. Null refuses: the gates of this word are ±z, not |z|.
   */
  const modulusComp = (x: Ball): Comp | null => {
    if (x.re.q !== undefined || x.im.q !== undefined) return null;
    const rat = (c: Comp): Q | null => {
      if (!c.exact || !c.v.isFinite()) return null;
      if (isExactZero(c)) return Q0;
      return qOfDecimal(c.v);
    };
    const re = rat(x.re);
    const im = rat(x.im);
    if (re && im) {
      const ad = re.n * im.d;
      const cb = im.n * re.d;
      const a = ad < B0 ? -ad : ad;
      const b = cb < B0 ? -cb : cb;
      const sum = (a - b) * (a + b) + (b * b << B1);
      const den = re.d * im.d;
      const denAbs = den < B0 ? -den : den;
      const root = isqrtBig(sum);
      if (root !== null && denAbs > B0) {
        const g = gcd(root, denAbs) || B1;
        const n = root / g;
        const d = denAbs / g;
        const W = productClone(P);
        const t = new W(n.toString()).div(new W(d.toString()));
        if (t.isFinite() && !t.isZero() && t.sd() <= P && t.mul(new W(d.toString())).eq(new W(n.toString()))) {
          return { v: new B(t), r: zeroU, exact: true };
        }
        if (t.isFinite() && t.isZero() && n === B0) return ZERO;
      }
    }
    // |z| ≤ |re| + |im|. A disk of radius under 1 that the log cannot root is
    // still that bound: the screen prints "0 to N digits", which contains |z|.
    const nearZeroModulus = (): Comp | null => {
      const upper = up(x.re.v).add(x.re.r).add(up(x.im.v)).add(x.im.r);
      if (!upper.isFinite() || !upper.lt(1)) return null;
      if (upper.eq(zeroU)) return ZERO;
      return { v: new B(0), r: upper, exact: false };
    };
    const mag2 = plainSub(mulPart(x.re, x.re), negComp(mulPart(x.im, x.im)));
    if (!mag2.v.isFinite() || !mag2.r.isFinite() || (mag2.v.isNeg() && mag2.v.abs().gt(mag2.r))) return nearZeroModulus();
    const sqrts: Ball[] = [];
    try {
      for (const l of lnUpper({ re: mag2, im: ZERO })) {
        for (const e of expBalls({ re: halfComp(l.re), im: halfComp(l.im) })) sqrts.push(e);
      }
    } catch (err) {
      if (err instanceof BallFail) return nearZeroModulus();
      throw err;
    }
    const s = sqrts.length === 1 ? sqrts[0] : null;
    if (!s || !s.re.v.isFinite() || !s.re.r.isFinite()) return nearZeroModulus();
    const extra = up(s.im.v).add(s.im.r);
    if (s.re.exact && extra.eq(zeroU) && isExactZero(s.im)) return s.re;
    return { v: s.re.v, r: s.re.r.add(extra).add(ulp(s.re.v)), exact: false };
  };
  const plusZeroBall = (b: Ball): Ball => ({
    re: isExactZero(b.re) ? ZERO : b.re,
    im: isExactZero(b.im) ? ZERO : b.im,
    ...(b.key !== undefined ? { key: b.key } : {}),
    ...(b.kind ? { kind: b.kind } : {}),
  });
  // Up to the sign of a zero: an exact 0 part is carried as both +0 and −0, and a later
  // decision that depends on the sign has to hold for both.
  const bothSignsBall = (b: Ball | null): Ball[] | null => {
    if (!b) return null;
    const res = isExactZero(b.re) ? [ZERO, NEG_ZERO] : [b.re];
    const ims = isExactZero(b.im) ? [ZERO, NEG_ZERO] : [b.im];
    const out: Ball[] = [];
    for (const re of res) for (const im of ims) out.push({ re, im });
    if (out.length === 1) return [{ ...(out[0] as Ball), ...(b.key !== undefined ? { key: b.key } : {}), ...(b.kind ? { kind: b.kind } : {}) }];
    return out;
  };
  // A product or negation is one value when G.5 moved a zero sign (annexKept), when it
  // is a sure complex, or when it is a sure typed zero (the used part an exact zero of
  // certain sign). A typed nonzero keeps its absent part as both signs, as the promoted
  // word does, so it walks the same gates and reciprocal reads as before G.5.
  const oneValueBall = (s: Ball): boolean => {
    if (annexKept.has(s)) return true;
    if (!s.sure) return false;
    return s.kind === "real" ? isExactZero(s.re) : s.kind === "imag" ? isExactZero(s.im) : true;
  };
  const strictPartComp = (c: Comp): boolean => c.v.isFinite() && c.r.isFinite() && (isExactZero(c) || c.v.abs().gt(c.r));
  const directOne = (op: string, x: Ball, y: Ball | undefined, atRoot: boolean, signKnown = false): Ball[] | null => {
    const scaled = scaleOffAxis(op, x, y, atRoot);
    if (scaled) return scaled;
    // An off-axis real infinity (ln(-inf) or ln(-0)) at the root that scaleOffAxis did not
    // decide must not fall through to mul/div/neg gates, which drop the imaginary partner.
    if (
      atRoot &&
      (op === "neg" || op === "twoMul" || op === "mulTwo" || op === "divTwo" || op === "mul" || op === "div") &&
      (offAxisRealInf(x) || (!!y && offAxisRealInf(y)))
    ) {
      // inf-sign, not nonfinite: the gate walk is no second opinion on a product, it drops
      // the imaginary partner ((i + π/4)·ln(−∞) printed ∞ for ∞ + ∞i). A quotient with
      // one infinite side keeps the direction in the gates' angle (and a finite number
      // over an infinity is 0), so those stay open to the second walk.
      const quotient = op === "div" && !!y && offAxisRealInf(x) !== offAxisRealInf(y);
      fail(quotient ? "nonfinite" : "inf-sign");
    }
    // twoMul and divTwo of an exact −0 (Im +0) are −0. Lean's exact form is false there
    // (twoMul_negZero, divTwo_negZero); plusZero would turn it into +0. A real or
    // imaginary operand keeps that sign in the word (G.5). Any other −0 part still
    // skips the word and walks the gates.
    if ((op === "twoMul" || op === "mulTwo" || op === "divTwo") && isExactZero(x.re) && x.re.v.isNeg() && isExactZero(x.im) && !x.im.v.isNeg()) {
      return [{ re: NEG_ZERO, im: ZERO, kind: "real" }];
    }
    // A non-real abs is the modulus. Falling through would certify the principal √(z·z), which is ±z.
    if (op === "abs" && !isExactZero(x.im)) {
      if (!finiteBall(x)) fail("abs");
      const mod = modulusComp(x);
      if (!mod) fail("abs");
      else return [{ re: mod, im: ZERO }];
    }
    if (!finiteBall(x) || (y && !finiteBall(y))) return null;
    const signedPart = negZeroPart(x) || (y !== undefined && negZeroPart(y));
    // A pure zero factor keeps its IEEE sign here, including −0·0 = −0. Sending
    // it to the gates rebuilt +0, and that certificate was kept.
    const zeroFactor = op === "mul" && !!y && (zeroVector(x) || zeroVector(y));
    // A real or imaginary operand takes G.5 even when a part is −0. Promoting it
    // and walking the gates adds (+0) to that −0. Complex operands still do.
    const onAxis = x.kind === "real" || x.kind === "imag" || y?.kind === "real" || y?.kind === "imag";
    const axisArith = onAxis && (op === "add" || op === "sub" || op === "mul" || op === "sq" || op === "neg" || op === "twoMul" || op === "mulTwo" || op === "divTwo");
    if (signedPart && !zeroFactor && !axisArith && op !== "add" && op !== "sub" && (!carryZero || op === "div" || op === "inv" || op === "sqrt")) {
      if (!carryZero && op !== "div" && op !== "inv" && op !== "sqrt") signedDiff = true;
      return null;
    }
    switch (op) {
      case "add": {
        if (!y) return null;
        const s = addBall(x, y);
        if (s.sure) return [s];
        return negZeroPart(s) ? null : [plusZeroBall(s)];
      }
      case "sub": {
        if (!y) return null;
        const s = subBall(x, y);
        if (s.sure) return [s];
        return negZeroPart(s) ? null : [plusZeroBall(s)];
      }
      case "mulTwo":
      case "twoMul": {
        const s = addBall(x, x);
        return [s.sure ? s : plusZeroBall(s)];
      }
      case "divTwo":
        return [plusZeroBall({ re: halfComp(x.re), im: halfComp(x.im), ...(x.kind ? { kind: x.kind } : {}) })];
      case "sq": {
        const s = mulBall(x, x);
        return [s.sure ? s : plusZeroBall(s)];
      }
      case "mul": {
        if (!y) return null;
        if ((zeroVector(x) && (isInf(y.re) || isInf(y.im))) || (zeroVector(y) && (isInf(x.re) || isInf(x.im)))) fail("indeterminate");
        const s = mulBall(x, y);
        if (oneValueBall(s)) return [s];
        const determined =
          (zeroVector(x) && strictPartComp(y.re) && strictPartComp(y.im)) || (zeroVector(y) && strictPartComp(x.re) && strictPartComp(x.im));
        // The sign is the IEEE sign. Expanding a real ±0 to both signs certified +0 for −0.
        // An imaginary −0 prints as a real 0, so it stays expanded and the walk refuses
        // a zero root (the gates would rebuild that same +0). A finite result such as
        // 2^(0·z) does not read the sign.
        // Only when both operands carry their true signs (signKnown): a zero met inside a
        // word's gate walk is a limit, not a signed value. One sign for it let (x/0)/1 at
        // x = i certify a real ∞ and drop the imaginary infinity. And only at the root:
        // a later word reads the zero through its gates, which rebuild +0 for the one
        // sign kept, so −(x·(y·0)) at y = 0, x = i printed 0 for −0.
        if (signKnown && atRoot && determined && isExactZero(s.re) && isExactZero(s.im) && !s.im.v.isNeg()) return [s];
        // Otherwise a −0 part goes to the gates outside the signed pass, as before
        // the zero-factor exemption: its expanded candidates let a loaded
        // ln(1/(x·y)) at (−10^309, 0·10^400) certify ∞ for ∞ + iπ.
        if (zeroFactor && signedPart && !axisArith && !carryZero) {
          signedDiff = true;
          return null;
        }
        return bothSignsBall(s);
      }
      case "div": {
        if (!y) return null;
        // C(±0, y)/R(0) is C(NaN, ±∞). I(y)/R(0) keeps kind "imag" and stays I(±∞),
        // including the loaded word of i/0. A complex zero such as 0−(−i) does not.
        const denRealZero = (y.kind === "real" || (isExactZero(y.im) && !y.im.v.isNeg())) && !y.re.v.abs().gt(y.re.r);
        const numRealZero =
          x.kind !== "imag" && x.kind !== "real" && isExactZero(x.re) && x.im.v.isFinite() && x.im.r.isFinite() && !isExactZero(x.im) && x.im.v.abs().gt(x.im.r);
        if (atRoot && denRealZero && numRealZero) fail("indeterminate");
        const s = divBall(x, y);
        return s && annexKept.has(s) ? [s] : bothSignsBall(s);
      }
      case "inv":
        return bothSignsBall(divBall({ re: { v: ctx.oneB, r: zeroU, exact: true }, im: ZERO }, x));
      case "neg": {
        const promo: Ball = { re: negComp(x.re), im: negComp(x.im) };
        const s = x.kind && isSure(x) ? keepSure(negTyped(x), promo) : promo;
        return oneValueBall(s) ? [s] : bothSignsBall(s);
      }
      case "abs":
        // A real operand: −(−√(z·z)) is |z|. The gates already certify it.
        return null;
      case "sqrt": {
        if (zeroVector(x)) return [{ re: ZERO, im: ZERO, key: EMPTY }];
        const out: Ball[] = [];
        for (const l of lnUpper(x)) for (const e of expBalls({ re: halfComp(l.re), im: halfComp(l.im) })) out.push(plusZeroBall(e));
        return out;
      }
      default:
        return null;
    }
  };
  const sameComp = (a: Comp, b: Comp): boolean =>
    a.exact === b.exact && a.v.eq(b.v) && a.v.isNeg() === b.v.isNeg() && a.r.eq(b.r);
  const dedupBalls = (list: Ball[]): Ball[] => {
    if (list.length <= 1) return list;
    const unique: Ball[] = [];
    for (const b of list) {
      const hit = unique.find((u) => sameComp(u.re, b.re) && sameComp(u.im, b.im) && u.kind === b.kind && u.sure === b.sure);
      if (!hit) unique.push(b);
      else if (hit.key !== b.key) delete hit.key;
    }
    return unique;
  };
  /**
   * min and max are real. An operand off the real axis has no value here: the
   * formula's gates are a principal square root and would certify one. A finite
   * exact real is the IEEE choice, so a signed zero is not rebuilt as +0.
   * An inexact real, or a real infinity, falls through to those gates.
   */
  const realExtreme = (op: "min" | "max", x: Ball, y: Ball): Ball | "refuse" | null => {
    const onReal = (b: Ball) => isExactZero(b.im) && !b.im.v.isNeg();
    if (!onReal(x) || !onReal(y)) return "refuse";
    if (!x.re.v.isFinite() || !y.re.v.isFinite() || !x.re.r.isFinite() || !y.re.r.isFinite()) return null;
    if (!x.re.exact || !y.re.exact || !x.re.r.isZero() || !y.re.r.isZero()) return null;
    const av = x.re.v;
    const bv = y.re.v;
    if (av.isZero() && bv.isZero()) {
      const neg = op === "min" ? av.isNeg() || bv.isNeg() : av.isNeg() && bv.isNeg();
      return { re: neg ? NEG_ZERO : ZERO, im: ZERO };
    }
    if (av.eq(bv) || av.lt(bv)) return op === "min" ? x : y;
    return op === "min" ? y : x;
  };
  /**
   * Annex G G.5.1 division by an infinity. A real ±∞ divides each part (a/u, b/u);
   * a real numerator keeps imag +0. Any other infinite denominator uses the _Cdivd
   * box: infinite parts become ±1, finite parts become signed 0, and each result
   * part is +0 times that combination. Null means the denominator is finite.
   * "nan" is an uncertified zero sign or an infinite numerator.
   */
  const cdivd = (num: Ball, den: Ball): Ball | "nan" | null => {
    const cInf = den.re.exact && isInf(den.re);
    const dInf = den.im.exact && isInf(den.im);
    if (!cInf && !dInf) return null;
    if (!num.re.v.isFinite() || !num.im.v.isFinite() || !num.re.r.isFinite() || !num.im.r.isFinite()) return "nan";
    const oneP: Comp = { v: new B(1), r: zeroU, exact: true };
    const negOne: Comp = { v: new B(-1), r: zeroU, exact: true };
    const quotZero = (p: Comp, uNeg: boolean): Comp | "nan" => {
      if (isInf(p) || !p.v.isFinite() || !p.r.isFinite()) return "nan";
      if (!p.exact && !isExactZero(p) && !p.v.abs().gt(p.r)) return "nan";
      return signedZero(p.v.isNeg() !== uNeg);
    };
    if (cInf && !dInf && isExactZero(den.im) && !den.im.v.isNeg()) {
      const re = quotZero(num.re, den.re.v.isNeg());
      if (re === "nan") return "nan";
      if (isExactZero(num.im) && !num.im.v.isNeg()) return { re, im: ZERO };
      const im = quotZero(num.im, den.re.v.isNeg());
      if (im === "nan") return "nan";
      return { re, im };
    }
    const box = (inf: boolean, neg: boolean): Comp => (inf ? (neg ? negOne : oneP) : signedZero(neg));
    const cp = box(cInf, den.re.v.isNeg());
    const dp = box(dInf, den.im.v.isNeg());
    const prod = (x: Comp, y: Comp): Comp | "nan" => {
      if (isInf(x) || isInf(y) || !x.v.isFinite() || !y.v.isFinite() || !x.r.isFinite() || !y.r.isFinite()) return "nan";
      if (!x.exact && !isExactZero(x) && !x.v.abs().gt(x.r)) return "nan";
      if (!y.exact && !isExactZero(y) && !y.v.abs().gt(y.r)) return "nan";
      return mulPart(x, y);
    };
    const ac = prod(num.re, cp);
    const bd = prod(num.im, dp);
    const bc = prod(num.im, cp);
    const ad = prod(num.re, dp);
    if (ac === "nan" || bd === "nan" || bc === "nan" || ad === "nan") return "nan";
    let reC: Comp;
    let imC: Comp;
    try {
      reC = subComp(ac, negComp(bd));
      imC = subComp(bc, ad);
    } catch (err) {
      if (err instanceof BallFail) return "nan";
      throw err;
    }
    const zt = (comb: Comp): Comp | "nan" => {
      if (!comb.v.isFinite() || !comb.r.isFinite()) return "nan";
      if (isExactZero(comb) || comb.v.abs().gt(comb.r)) return signedZero(comb.v.isNeg());
      return "nan";
    };
    const re = zt(reC);
    const im = zt(imC);
    if (re === "nan" || im === "nan") return "nan";
    return { re, im };
  };
  /** The ball of a recognized word on its operands' balls, or null to evaluate the gates instead. */
  const directOp = (op: string, xs: Ball[], ys: Ball[] | undefined, atRoot: boolean, ix: bigint | null = null, iy: bigint | null = null, cleanZero = true, signKnown = false, zeroSignCollapse = false): Ball[] | null => {
    // C(±0, y) / R(0) is C(NaN, ±∞). Several candidates (both zero signs) still refuse.
    // A pure imaginary I(y)/R(0) is I(±∞) and is left to the one-ball path.
    if (atRoot && op === "div" && ys && ys.length > 0 && xs.length > 1) {
      // Two or more numerator candidates, each C(±0, y), over a real 0: the real
      // part is 0/0. One ball is I(y)/0 (∞i), even after a copy drops kind "imag".
      const denZero = (y: Ball) => (y.kind === "real" || (isExactZero(y.im) && !y.im.v.isNeg())) && !y.re.v.abs().gt(y.re.r);
      const numMixed = (x: Ball) =>
        x.kind !== "imag" && x.kind !== "real" && isExactZero(x.re) && x.im.v.isFinite() && x.im.r.isFinite() && !isExactZero(x.im) && x.im.v.abs().gt(x.im.r);
      if (ys.every(denZero) && xs.every(numMixed)) fail("indeterminate");
    }
    // An exact real −0 keeps its sign in a reciprocal. The gates log −0 as +0, so
    // 1/(−0) walked to +∞. IEEE: 1/(−0) is −∞, 3/(−0) is −∞, and (−i)/(−0) is +∞i.
    const exactRealNegZero = (b: Ball) => b.re.exact && b.im.exact && b.re.v.isZero() && b.re.v.isNeg() && b.im.v.isZero() && !b.im.v.isNeg();
    if (op === "inv" && xs.length === 1 && xs[0] && exactRealNegZero(xs[0])) {
      return [{ re: infinite(true), im: signedZero(false) }];
    }
    if (op === "div" && ys && xs.length === 1 && ys.length === 1 && xs[0] && ys[0] && exactRealNegZero(ys[0])) {
      const num = xs[0];
      const realNum = num.re.exact && num.im.exact && isExactZero(num.im) && !num.im.v.isNeg() && num.re.v.isFinite() && (isExactZero(num.re) || num.re.v.abs().gt(num.re.r));
      if (realNum) {
        if (isExactZero(num.re)) fail("indeterminate");
        return [{ re: infinite(!num.re.v.isNeg()), im: signedZero(false) }];
      }
      const imagNum = num.re.exact && num.im.exact && isExactZero(num.re) && !num.re.v.isNeg() && num.im.v.isFinite() && num.im.v.abs().gt(num.im.r);
      if (imagNum) return [{ re: signedZero(false), im: infinite(!num.im.v.isNeg()) }];
    }
    if ((op === "min" || op === "max") && ys) {
      if (xs.length === 0 || ys.length === 0) return null;
      const hits: Ball[] = [];
      let open = false;
      for (const x of xs) {
        for (const y of ys) {
          const hit = realExtreme(op, x, y);
          if (hit === "refuse") fail("minmax");
          else if (hit === null) open = true;
          else hits.push(hit);
        }
      }
      if (open || hits.length === 0) return null;
      return hits;
    }
    // An exact real ±∞ (imaginary part +0). The gates are exp and ln, so once ln of a
    // directed infinity succeeds they rebuild the magnitude and can drop the product's
    // sign. The word is the operation: × and √ of an exact real infinity are the limit,
    // for every candidate. A pair the limit does not decide falls through to the gates.
    const exactRealInf = (b: Ball) => isInf(b.re) && b.re.exact && isExactZero(b.im) && !b.im.v.isNeg();
    const infTimesFinite = (inf: Ball, fin: Ball): Ball | null => {
      if (!exactRealInf(inf)) return null;
      if (!fin.re.v.isFinite() || !fin.im.v.isFinite() || !fin.re.r.isFinite() || !fin.im.r.isFinite()) return null;
      if (isExactZero(fin.re) && isExactZero(fin.im)) return null;
      const comp = (c: Comp): Comp | null => {
        if (isExactZero(c)) return signedZero(false);
        const neg = c.v.isNeg() && c.v.abs().gt(c.r);
        if (!neg && !c.v.gt(c.r)) return null;
        return infinite(inf.re.v.isNeg() !== neg);
      };
      const re = comp(fin.re);
      const im = comp(fin.im);
      return re && im ? { re, im } : null;
    };
    // An exact imaginary ±∞ times a finite real or imaginary whose sign is proved.
    // (∞i)·2 is ∞i, and (∞i)·i is −∞. The gates keep only a real direction.
    const exactImagInf = (b: Ball) => isInf(b.im) && b.im.exact && isExactZero(b.re) && !b.re.v.isNeg();
    const imagInfTimesFinite = (inf: Ball, fin: Ball): Ball | null => {
      if (!exactImagInf(inf)) return null;
      if (!fin.re.v.isFinite() || !fin.im.v.isFinite() || !fin.re.r.isFinite() || !fin.im.r.isFinite()) return null;
      const realFin = isExactZero(fin.im) && !fin.im.v.isNeg() && fin.re.exact && fin.re.v.abs().gt(fin.re.r);
      if (realFin) return { re: signedZero(false), im: infinite(inf.im.v.isNeg() !== fin.re.v.isNeg()) };
      const imagFin = isExactZero(fin.re) && !fin.re.v.isNeg() && fin.im.exact && fin.im.v.abs().gt(fin.im.r);
      if (imagFin) return { re: infinite(inf.im.v.isNeg() === fin.im.v.isNeg()), im: signedZero(false) };
      return null;
    };
    // n·(∞ + i·qπ) and (∞ + i·qπ)/n for a positive integer n. ln of an axis
    // infinity is this shape (ln(−∞) = ∞ + iπ, ln(∞i) = ∞ + i·π/2). The mul and
    // div words are exp(ln a ± ln b), and ln of +∞ collapses any finite θ to a
    // signed 0, so a loaded (ln 0)^3 was +∞ and (ln(ln 0))/2 was a real +∞.
    // `known` is that integer when the factor's circuit is the K 19 add of two
    // smaller ones (5 = 4 + 1) and the enclosure is only the rounding of that sum.
    const factorInt = (fin: Ball, known: bigint | null): bigint | null => {
      if (!fin.re.v.isFinite() || !fin.re.r.isFinite() || !fin.im.v.isFinite() || !fin.im.r.isFinite()) return null;
      if (known !== null) {
        if (!isExactZero(fin.im) && fin.im.v.abs().gt(fin.im.r)) return null;
        const gap = fin.re.v.sub(new B(known.toString())).abs();
        return !gap.gt(fin.re.r) && fin.re.r.lt("0.5") ? known : null;
      }
      if (!fin.re.exact || !isExactZero(fin.im)) return null;
      const rat = qOfDecimal(fin.re.v);
      if (rat.d !== B1 || rat.n <= B0 || rat.n > Q_LIMIT) return null;
      return rat.n;
    };
    const angleScaled = (inf: Ball, n: bigint, divide: boolean): Ball | null => {
      if (n <= B0 || n > Q_LIMIT) return null;
      if (!isInf(inf.re) || !inf.re.exact || inf.re.v.isNeg() || inf.im.q === undefined) return null;
      if (!inf.im.v.isFinite() || !inf.im.r.isFinite()) return null;
      const coeff = divide ? qOf(B1, n) : qOf(n);
      return { re: infinite(false), im: fromQ(qMul(inf.im.q, coeff)) };
    };
    if ((op === "mul" || op === "mulTwo" || op === "twoMul") && xs.length > 0 && (op !== "mul" || (ys && ys.length > 0))) {
      const factors: Ball[] = op === "mul" ? (ys as Ball[]) : [{ re: { v: new B(2), r: zeroU, exact: true }, im: ZERO }];
      // 0 · ∞ is NaN (Annex G). An exact zero vector times an infinite part must not
      // certify +0: (i·∞)·0 is I(NaN), and the gates rebuild that product as 0.
      const zeroTimesInf = (p: Ball, q: Ball) => zeroVector(p) && (isInf(q.re) || isInf(q.im));
      for (const a of xs) for (const b of factors) if (zeroTimesInf(a, b) || zeroTimesInf(b, a)) fail("indeterminate");
      const hits: Ball[] = [];
      let decided = true;
      for (const a of xs) {
        for (const b of factors) {
          const na = factorInt(a, ix);
          const nb = factorInt(b, op === "mul" ? iy : B2);
          const hit =
            exactRealInf(a) && exactRealInf(b)
              ? { re: infinite(a.re.v.isNeg() !== b.re.v.isNeg()), im: signedZero(false) }
              : infTimesFinite(a, b) ??
                infTimesFinite(b, a) ??
                imagInfTimesFinite(a, b) ??
                imagInfTimesFinite(b, a) ??
                (nb !== null ? angleScaled(a, nb, false) : null) ??
                (na !== null ? angleScaled(b, na, false) : null);
          // A real ±∞ times a finite nonzero ball whose part signs the limit cannot read
          // (−2 with an imaginary part that only contains 0). The gates rebuild that
          // product from ln and exp and can keep the wrong sign (loaded ln(x)·(x − 2) at
          // x = 0 read −∞), so neither they nor a later walk decide it.
          const infBeside = (inf: Ball, fin: Ball) => exactRealInf(inf) && finiteBall(fin) && !zeroVector(fin);
          if (!hit && !opInternal && (infBeside(a, b) || infBeside(b, a))) fail("inf-sign");
          if (!hit) {
            decided = false;
            break;
          }
          hits.push(hit);
        }
        if (!decided) break;
      }
      if (decided) return hits;
    }
    if ((op === "div" || op === "divTwo") && xs.length > 0 && (op === "divTwo" || (ys && ys.length > 0))) {
      const n = op === "divTwo" ? B2 : iy;
      if (n !== null && n > B0) {
        const hits: Ball[] = [];
        let decided = true;
        for (const a of xs) {
          const hit = angleScaled(a, n, true);
          if (!hit) {
            decided = false;
            break;
          }
          hits.push(hit);
        }
        if (decided) return hits;
      }
    }
    // (±∞)² is +∞, and ±∞ over an exact real is ±∞ with the IEEE sign of that real
    // (its zero included: −∞/(+0) is −∞). Their gates would otherwise be left to
    // decide an infinite operand (inf-sign).
    if (op === "sq" && xs.length > 0 && xs.every(exactRealInf)) return [{ re: infinite(false), im: signedZero(false) }];
    if (op === "div" && ys && xs.length === 1 && ys.length === 1 && xs[0] && ys[0] && (isInf(ys[0].re) || isInf(ys[0].im))) {
      const hit = cdivd(xs[0], ys[0]);
      if (hit === "nan") fail("indeterminate");
      else if (hit) return [hit];
    }
    if (op === "div" && ys && xs.length === 1 && ys.length === 1 && xs[0] && ys[0] && exactRealInf(xs[0])) {
      const d = ys[0];
      const realExact = d.re.exact && d.re.v.isFinite() && isExactZero(d.im) && !d.im.v.isNeg();
      if (realExact) return [{ re: infinite(xs[0].re.v.isNeg() !== d.re.v.isNeg()), im: signedZero(false) }];
    }
    if (op === "divTwo" && xs.length === 1 && xs[0] && exactImagInf(xs[0])) {
      return [{ re: signedZero(false), im: infinite(xs[0].im.v.isNeg()) }];
    }
    if (op === "div" && ys && xs.length === 1 && ys.length === 1 && xs[0] && ys[0] && exactImagInf(xs[0])) {
      const d = ys[0];
      const realNonzero = d.re.exact && d.re.v.isFinite() && !d.re.v.isZero() && isExactZero(d.im) && !d.im.v.isNeg();
      if (realNonzero) return [{ re: signedZero(false), im: infinite(xs[0].im.v.isNeg() !== d.re.v.isNeg()) }];
    }
    // √ of an infinity with an infinite imaginary part (G.6.4.2): any real part, finite or
    // infinite, gives +∞ ± ∞i with the sign of the imaginary infinity.
    if (op === "sqrt" && xs.length === 1 && xs[0] && isInf(xs[0].im) && xs[0].im.exact && ((isInf(xs[0].re) && xs[0].re.exact) || xs[0].re.v.isFinite())) {
      return [{ re: infinite(false), im: infinite(xs[0].im.v.isNeg()) }];
    }
    // √(±∞ + iψ) for a finite ψ off 0 (a sum of an infinity and a finite complex number):
    // Re √(−R + iψ) → +0 and Im → ±∞ with the sign of ψ; √(R + iψ) is +∞ with Im → ±0.
    if (op === "sqrt" && xs.length === 1 && xs[0] && isInf(xs[0].re) && xs[0].re.exact && xs[0].im.v.isFinite() && xs[0].im.r.isFinite() && !isExactZero(xs[0].im)) {
      const w = xs[0];
      const neg = w.im.v.isNeg();
      if (w.im.v.abs().lte(w.im.r)) fail("inf-sign");
      return [w.re.v.isNeg() ? { re: signedZero(false), im: infinite(neg) } : { re: infinite(false), im: signedZero(neg) }];
    }
    // √(±∞ ± 0i). An exact −0 imaginary part is the lower bank: √(−∞ − 0i) = +0 − ∞i
    // and √(+∞ − 0i) = +∞ − 0i. An exact +0 stays on the upper bank.
    if (op === "sqrt" && xs.length === 1 && xs[0] && isInf(xs[0].re) && xs[0].re.exact && isExactZero(xs[0].im)) {
      const w = xs[0];
      const imNeg = w.im.v.isNeg();
      return [w.re.v.isNeg() ? { re: signedZero(false), im: infinite(imNeg) } : { re: infinite(false), im: signedZero(imNeg) }];
    }
    // An exact infinity beside a finite number keeps that number's other part.
    // The add word's rotation gates turn −∞ + 1 and ∞i + 1 into a real +∞,
    // so a loaded (ln 0)^3 + 1 and (sqrt(ln 0)) + 1 lost the direction, and ∞i + 1 lost the 1.
    // Each part adds on its own: an infinite part stays, the other part is the finite sum.
    if ((op === "add" || op === "sub") && ys && xs.length > 0 && ys.length > 0) {
      const axisInf = (b: Ball): boolean =>
        (isInf(b.re) && b.re.exact && isExactZero(b.im)) || (isInf(b.im) && b.im.exact && isExactZero(b.re));
      if (xs.length === 1 && ys.length === 1 && xs[0] && ys[0] && axisInf(xs[0]) && axisInf(ys[0])) {
        const hit = op === "add" ? addBall(xs[0], ys[0]) : subBall(xs[0], ys[0]);
        return [hit];
      }
      const infOf = (b: Ball): boolean => isInf(b.re) || isInf(b.im);
      const exactInfOnly = (b: Ball): boolean => (!isInf(b.re) || b.re.exact) && (!isInf(b.im) || b.im.exact);
      const oneInfinite = (a: Ball, b: Ball): boolean =>
        infOf(a) !== infOf(b) && (infOf(a) ? exactInfOnly(a) && finiteBall(b) : exactInfOnly(b) && finiteBall(a));
      const hits: Ball[] = [];
      let decided = true;
      for (const a of xs) {
        for (const b of ys) {
          let hit: Ball | null = null;
          if (oneInfinite(a, b)) {
            try {
              hit = op === "add" ? addBall(a, b) : subBall(a, b);
            } catch (err) {
              if (!(err instanceof BallFail)) throw err;
            }
          }
          if (!hit) {
            decided = false;
            break;
          }
          hits.push(hit);
        }
        if (!decided) break;
      }
      if (decided) return hits;
    }
    // Every candidate, not only a single ball. 1/(−i) is i on two branches, and
    // dropping to the gates would certify that i instead of the modulus.
    if (op === "abs") {
      if (!xs || xs.length === 0 || xs.length > MAX_BRANCHES) fail("abs");
      // A real operand falls through: the gates of −(−√(z·z)) are |z|. An exact
      // real −0 is the exception. −0 < 0 is false and the gates keep the sign.
      const realNegZero = (b: Ball) => isExactZero(b.im) && isExactZero(b.re) && b.re.v.isNeg();
      if (xs.every((b) => isExactZero(b.im))) {
        if (xs.some(realNegZero) && xs.every((b) => b.re.exact)) {
          const zeros: Ball[] = [];
          for (const b of xs) {
            if (isExactZero(b.re)) zeros.push({ re: ZERO, im: ZERO });
            else zeros.push({ re: b.re.v.isNeg() ? negComp(b.re) : b.re, im: ZERO });
          }
          return zeros;
        }
        return null;
      }
      const out: Ball[] = [];
      for (const b of xs) {
        if (!finiteBall(b)) fail("abs");
        if (isExactZero(b.im)) {
          const re = b.re.v.isNeg() ? negComp(b.re) : b.re;
          out.push({ re: isExactZero(re) ? ZERO : re, im: ZERO });
          continue;
        }
        const mod = modulusComp(b);
        if (!mod) fail("abs");
        else out.push({ re: mod, im: ZERO });
      }
      return out;
    }
    if (!carryZero) {
      if (xs.length === 1 && (!ys || ys.length === 1)) {
        return directOne(op, xs[0] as Ball, ys ? (ys[0] as Ball) : undefined, atRoot, signKnown);
      }
      signedDiff = true;
      // Only an abs operand. Several candidates that differ only by the sign of an
      // exact zero are the same value: bothSigns splits i·|z| into +0 and −0. Falling
      // through to the gates there rebuilds ±z and drops the modulus. Collapsing a
      // zero's sign on any other word changes a branch the gates were the certificate for.
      if (zeroSignCollapse) {
        const collapseZeroSigns = (list: Ball[]): Ball[] | null => {
          const base = list[0];
          if (!base) return null;
          const same = (a: Comp, b: Comp) =>
            isExactZero(a) && isExactZero(b) ? a.r.eq(b.r) : a.exact === b.exact && a.v.eq(b.v) && a.v.isNeg() === b.v.isNeg() && a.r.eq(b.r);
          for (const b of list) {
            if (!same(base.re, b.re) || !same(base.im, b.im)) return null;
          }
          const plus = (c: Comp): Comp => (isExactZero(c) ? ZERO : c);
          return [{ re: plus(base.re), im: plus(base.im), ...(base.key !== undefined ? { key: base.key } : {}) }];
        };
        const cx = collapseZeroSigns(xs);
        const cy = ys ? collapseZeroSigns(ys) : undefined;
        if (cx && (!ys || cy)) return directOne(op, cx[0] as Ball, cy ? (cy[0] as Ball) : undefined, atRoot, signKnown);
      }
      if (
        cleanZero &&
        (op === "add" || op === "sub") &&
        ys &&
        xs.length > 0 &&
        ys.length > 0 &&
        xs.length * ys.length <= MAX_BRANCHES &&
        xs.every((b) => b.re.exact && b.im.exact) &&
        ys.every((b) => b.re.exact && b.im.exact)
      ) {
        const out: Ball[] = [];
        for (const x of xs) {
          for (const y of ys) {
            const part = directOne(op, x, y, atRoot);
            if (!part) return null;
            out.push(...part);
          }
        }
        return dedupBalls(out);
      }
      return null;
    }
    if (xs.length === 0 || (ys && ys.length === 0)) return null;
    const out: Ball[] = [];
    const take = (part: Ball[] | null): boolean => {
      if (!part) return false;
      for (const b of part) {
        out.push(b);
        if (out.length > MAX_BRANCHES) return false;
      }
      return true;
    };
    if (!ys) {
      for (const x of xs) if (!take(directOne(op, x, undefined, atRoot))) return null;
      return out;
    }
    for (const x of xs) for (const y of ys) if (!take(directOne(op, x, y, atRoot, signKnown && xs.length === 1 && ys.length === 1))) return null;
    return out;
  };

  const memo = new Map<Node, Ball[]>();
  /**
   * Sign of an exact real zero, every candidate the same sign, imaginary part +0.
   * A −0 imaginary part is not a real zero.
   */
  const realZeroSign = (balls: Ball[]): -1 | 1 | null => {
    if (balls.length === 0) return null;
    let sign: -1 | 1 | null = null;
    for (const b of balls) {
      // An imaginary zero (G.5) is not a real zero, whatever its parts read.
      if (b.kind === "imag") return null;
      if (!isExactZero(b.re) || !isExactZero(b.im) || b.im.v.isNeg()) return null;
      const next: -1 | 1 = b.re.v.isNeg() ? -1 : 1;
      if (sign === null) sign = next;
      else if (sign !== next) return null;
    }
    return sign;
  };
  /** Sign of an exact finite pure imaginary, real part an exact zero of either sign. */
  const imagAxisSign = (balls: Ball[]): -1 | 1 | null => {
    if (balls.length === 0) return null;
    let sign: -1 | 1 | null = null;
    for (const b of balls) {
      if (!isExactZero(b.re) || !b.im.exact || !b.im.r.isZero() || !b.im.v.isFinite() || b.im.v.isZero()) return null;
      const next: -1 | 1 = b.im.v.isNeg() ? -1 : 1;
      if (sign === null) sign = next;
      else if (sign !== next) return null;
    }
    return sign;
  };
  const realFiniteSign = (balls: Ball[]): -1 | 1 | null => {
    if (balls.length !== 1) return null;
    const b = balls[0] as Ball;
    if (!b.re.exact || !b.re.r.isZero() || !b.re.v.isFinite() || b.re.v.isZero()) return null;
    if (!isExactZero(b.im) || b.im.v.isNeg()) return null;
    return b.re.v.isNeg() ? -1 : 1;
  };
  const isExactNegOne = (balls: Ball[] | undefined): boolean => {
    if (!balls || balls.length !== 1) return false;
    const b = balls[0] as Ball;
    return b.re.exact && b.re.r.isZero() && b.re.v.isNeg() && b.re.v.eq(-1) && isExactZero(b.im) && !b.im.v.isNeg();
  };
  /**
   * Imaginary-part sign of a zero that is a real zero times a pure imaginary,
   * or a real zero over a pure imaginary. Annex G keeps that product imaginary
   * (G.5.1). The ball of the product does not: mulPart of an exact zero is +0,
   * so both parts come out +0 and a later reciprocal reads a real +0.
   */
  const zeroImagSign = (node: Node): -1 | 1 | null => {
    const m = matchOp(node);
    if (!m?.y) return null;
    // A factor that read an unsettled or unsigned zero, or is itself an imaginary zero,
    // is not a real factor whose sign multiplies with the other.
    if (read.has(m.x) || read.has(m.y) || tainted.has(m.x) || tainted.has(m.y) || imagZero.has(m.x) || imagZero.has(m.y)) return null;
    const left = memo.get(m.x);
    const right = memo.get(m.y);
    if (!left || !right) return null;
    const product = (real: Ball[], imag: Ball[]): -1 | 1 | null => {
      const r = realZeroSign(real);
      const s = imagAxisSign(imag);
      if (r === null || s === null) return null;
      return r === s ? 1 : -1;
    };
    if (m.op === "mul") return product(left, right) ?? product(right, left);
    if (m.op === "div") {
      const r = realZeroSign(left);
      const s = imagAxisSign(right);
      if (r === null || s === null) return null;
      // (R·0) / (S·i) = −(R·S)·0 i.
      return r === s ? -1 : 1;
    }
    return null;
  };
  /** Directed imaginary infinity: sign −1 is −∞i, sign +1 is +∞i. Real part +0. */
  const imagInfinity = (sign: -1 | 1): Ball => ({ re: signedZero(false), im: infinite(sign < 0) });
  /**
   * The gates' reading of an imaginary zero: every part exact +0. A −0 or a
   * second sign is the zero-sign refusal, left alone.
   */
  const collapsedPosZero = (bs: Ball[] | undefined): boolean =>
    !!bs && bs.length > 0 && bs.every((b) => isExactZero(b.re) && !b.re.v.isNeg() && isExactZero(b.im) && !b.im.v.isNeg());
  /**
   * Reciprocal of that imaginary zero. 1/(P·0 i) is an infinity on the
   * imaginary axis with the opposite sign. A div whose denominator collapsed
   * to real +0 certifies a real ∞; a power x^(−1) does too, and it does not
   * take the zero-sign refusal, so a multi-sign product is corrected there.
   * mulBall stays the full complex product; only this read is corrected.
   */
  const imaginaryReciprocal = (opName: string, xNode: Node, yNode: Node | undefined, xs: Ball[] | undefined, ys: Ball[] | undefined): Ball | null => {
    const flip = (p: -1 | 1): -1 | 1 => (p === 1 ? -1 : 1);
    if (opName === "div" && xs && ys && yNode) {
      if (!collapsedPosZero(ys)) return null;
      const nSign = realFiniteSign(xs);
      const p = zeroImagSign(yNode);
      if (nSign === null || p === null) return null;
      return imagInfinity(nSign === p ? -1 : 1);
    }
    if (opName === "inv" && xs) {
      if (!collapsedPosZero(xs)) return null;
      const p = zeroImagSign(xNode);
      return p === null ? null : imagInfinity(flip(p));
    }
    if (opName === "pow" && ys) {
      if (!isExactNegOne(ys)) return null;
      const p = zeroImagSign(xNode);
      return p === null ? null : imagInfinity(flip(p));
    }
    return null;
  };
  /** Nodes recognized as an operation word, with their operands. */
  const ops = new Map<Node, { op: string; x: Node; y?: Node }>();
  const opFallback = new Set<Node>(), signRead = new Set<Node>();
  /**
   * Nodes inside the gates of a word that fell back (its template, not its operands).
   * Their own infinities are the word's working (ln(−0) in −(−0)), not values the
   * user computed, so the inf-sign refusal is left to the word itself.
   */
  const internal = new Set<Node>();
  /** Arithmetic words whose infinite operand went through their gates, and nodes built on one. */
  const infGate = new Set<Node>();
  /**
   * Nodes holding an infinity beside a finite part that arithmetic produced (∞ + i, −∞ + 10^400·i), and
   * every node built on one. The gates rebuild such a value from its real direction alone, and the
   * limit rules decide only the products and quotients. A root built on one is refused.
   */
  const mixedInf = new Set<Node>();
  /** Nodes holding an ln of an infinity (∞ + angle), and what is built on one: an exp or product rebuilds the value from its real direction. */
  const lnOfInf = new Set<Node>();
  const belowLnOfInf = new Set<Node>();
  /** A sum or difference holding an infinity, and what is built on one: the sign of a zero part cannot be told apart. */
  const sumOfInf = new Set<Node>();
  const belowSumOfInf = new Set<Node>();
  const offAxisInf = (b: Ball): boolean => !(isInf(b.re) && isInf(b.im)) && ((isInf(b.re) && !isExactZero(b.im)) || (isInf(b.im) && !isExactZero(b.re)));
  const DIRECT_LIMIT_OPS = new Set(["mul", "div", "neg", "sq", "inv", "sqrt", "mulTwo", "twoMul", "divTwo", "abs"]);
  let opInternal = false;
  /** Reciprocals of an imaginary zero whose Annex G sign imaginaryReciprocal derived from signed factors. */
  const imagRecip = new Set<Node>();
  /** Unsettled exact zeros (bad), nodes that consumed one (read), and cut-shaped results of those (axis). */
  const bad = new Set<Node>(), read = new Set<Node>(), axis = new Set<Node>();
  let cutLater = false;
  const CUT_FNS = new Set(["ln", "sqrt", "arcsin", "arccos", "arcosh", "artanh", "pow", "asin", "acos", "acosh", "atanh", "asinAsym"]);
  /** Unscaled rotSub nodes. A failed axis rule falls through to the gates. */
  const rots = new Map<Node, { a: Node; b: Node; viaExp: boolean }>();
  const rotFallback = new Set<Node>();
  /** Positive integer by shape: 1, the programs 2/3/4, the K 19 add, or a product of those. */
  const posIntStruct = (node: Node, depth: number): bigint | null => {
    if (depth > 16) return null;
    const known = closedInt(node);
    if (known !== null && known > B0) return known;
    const sum = shortAddOf(node);
    if (sum) {
      const left = posIntStruct(sum.x, depth + 1);
      const right = posIntStruct(sum.y, depth + 1);
      if (left === null || right === null) return null;
      const total = left + right;
      return total > B0 && total <= Q_LIMIT ? total : null;
    }
    const op = matchOp(node);
    if (op?.op === "mul" && op.y) {
      const left = posIntStruct(op.x, depth + 1);
      const right = posIntStruct(op.y, depth + 1);
      if (left === null || right === null || left <= B0 || right <= B0) return null;
      const total = left * right;
      return total > B0 && total <= Q_LIMIT ? total : null;
    }
    if (op?.op === "sq") {
      const left = posIntStruct(op.x, depth + 1);
      if (left === null || left <= B0) return null;
      const total = left * left;
      return total <= Q_LIMIT ? total : null;
    }
    return null;
  };
  const posIntOf = (node: Node, balls: Ball[]): bigint | null => {
    if (balls.length !== 1) return null;
    const b = balls[0] as Ball;
    if (b.re.exact && b.re.v.isFinite() && isExactZero(b.im) && b.re.v.gt(0) && b.re.v.isInteger()) {
      const rat = qOfDecimal(b.re.v);
      if (rat.d === B1 && rat.n > B0 && rat.n <= Q_LIMIT) return rat.n;
    }
    const total = posIntStruct(node, 0);
    if (total === null) return null;
    if (!b.re.v.isFinite() || !b.re.r.isFinite() || !b.im.v.isFinite()) return null;
    if (!isExactZero(b.im) && b.im.v.abs().gt(b.im.r)) return null;
    const gap = b.re.v.sub(new B(total.toString())).abs();
    if (gap.gt(b.re.r) || !b.re.r.lt("0.5")) return null;
    return total;
  };
  /**
   * rotSub's a − b when a is an exact axis infinity and b an exact finite real:
   * that infinity. The gates assume exp(+∞ + iθ) = +∞ and turn ∞i − (−1) into +∞.
   */
  const axisMinusReal = (rot: { a: Node; b: Node; viaExp: boolean }, as: Ball[], bs: Ball[]): Ball[] | null => {
    if (infGate.has(rot.a) || bad.has(rot.b) || read.has(rot.b) || tainted.has(rot.b)) return null;
    const axisOf = (ball: Ball): Ball | null => {
      if (isInf(ball.re) && ball.re.exact && isExactZero(ball.im) && !ball.im.v.isNeg()) return { re: infinite(ball.re.v.isNeg()), im: signedZero(false) };
      if (isInf(ball.im) && ball.im.exact && isExactZero(ball.re) && !ball.re.v.isNeg()) return { re: signedZero(false), im: infinite(ball.im.v.isNeg()) };
      return null;
    };
    const finiteReal = (ball: Ball) => ball.re.exact && ball.re.v.isFinite() && isExactZero(ball.im);
    const hits: Ball[] = [];
    for (const a0 of as) {
      let mins: Ball[];
      if (rot.viaExp) {
        if (!isInf(a0.re) || !a0.re.exact || a0.re.v.isNeg() || a0.im.q === undefined || !a0.im.v.isFinite()) return null;
        try {
          mins = expBalls(a0);
        } catch (err) {
          if (err instanceof BallFail) return null;
          throw err;
        }
      } else mins = [a0];
      for (const m of mins) {
        const ax = axisOf(m);
        // ln(−∞) − 2πi is +∞ − πi. The real infinity is exact and the imaginary
        // part is a finite angle, so the difference is componentwise.
        if (!ax && isInf(m.re) && m.re.exact && m.im.v.isFinite() && m.im.r.isFinite()) {
          for (const b of bs) {
            if (!finiteBall(b)) return null;
            try {
              hits.push(subBall(m, b));
            } catch (err) {
              if (err instanceof BallFail) return null;
              throw err;
            }
          }
          continue;
        }
        if (!ax) return null;
        for (const b of bs) {
          if (!finiteReal(b)) {
            // A finite number with an imaginary part beside the axis infinity: the infinite
            // part stays and the other is the finite difference (∞i − 1 is −1 + ∞i).
            if (!finiteBall(b) || !(isInf(m.re) ? m.re.exact : m.im.exact)) return null;
            try {
              hits.push(subBall(m, b));
            } catch (err) {
              if (err instanceof BallFail) return null;
              throw err;
            }
          } else hits.push(subBall(m, b));
          if (hits.length > MAX_BRANCHES) return null;
        }
      }
    }
    return hits.length > 0 ? hits : null;
  };
  /**
   * Nodes whose balls carry the value's true IEEE signs: a binding, a literal, 1, and a
   * word decided directly from such operands. A ball out of a gate walk (exp and ln) is
   * only known up to the sign of a zero.
   */
  const signExact = new Set<Node>();
  /** Product words of a real and a zero whose result was carried as both signs. */
  const zeroProducts = new Set<Node>();
  /**
   * The literal 0, program 111E1EE = eml(1, eml(eml(1, 1), 1)) = e − e: +0 wherever it
   * sits, since no input reaches it. Its gate walk gives that one ball.
   */
  const isZeroProgram = (n: Node): boolean =>
    n.type === "eml" && n.a.type === "one" && n.b.type === "eml" && n.b.b.type === "one" &&
    n.b.a.type === "eml" && n.b.a.a.type === "one" && n.b.a.b.type === "one";
  const signedOperand = (n: Node): boolean => {
    if (signExact.has(n)) return true;
    const bs = memo.get(n);
    const b = bs && bs.length === 1 ? bs[0] : undefined;
    return !!b && isZeroProgram(n) && isExactZero(b.re) && !b.re.v.isNeg() && isExactZero(b.im) && !b.im.v.isNeg();
  };
  /**
   * Store a node's balls, widened by the remainder of a series shortcut on it. A widened
   * ball is a different value from the circuit's, so it gets a fresh key and no part keys:
   * sinh(x) − x must not cancel because the shortcut made sinh(x) the node x.
   */
  /**
   * Theorem A: asin z = A(z) + R with |R| ≤ (1 + m⁻²)/(4m²) for |z| ≥ m ≥ 2.
   * The circuit is A. The side is re-checked on the ball; an imag ball that
   * contains 0 is refused (the two banks differ by about 2·acosh|x|). On an
   * axis R is purely imaginary, so the real part of A is kept.
   */
  const widenAsym = (cur: Ball, a: Ball, side: "U" | "L" | undefined, negZeroStamp = false): Ball => {
    const gap = (v: Decimal, r: Decimal): Decimal => {
      const g = new DD(dn(v)).sub(new DU(r));
      return g.gt(0) ? g : zeroD;
    };
    const gx = gap(a.re.v, a.re.r);
    const gy = gap(a.im.v, a.im.r);
    const m = new DD(gx).mul(gx).add(new DD(gy).mul(gy)).sqrt();
    if (m.lt(2)) fail("series-range");
    const imPos = a.im.v.gt(a.im.r);
    const imNeg = a.im.v.isNeg() && a.im.v.abs().gt(a.im.r);
    const im0 = isExactZero(a.im);
    const imNeg0 = im0 && (a.im.v.isNeg() || negZeroStamp);
    const rePos = a.re.v.gt(a.re.r);
    const reNeg = a.re.v.isNeg() && a.re.v.abs().gt(a.re.r);
    const ballSide: "U" | "L" | null =
      imNeg || (imNeg0 && (rePos || reNeg)) ? "U" : imPos || (im0 && !imNeg0 && (rePos || reNeg)) ? "L" : null;
    if (!ballSide || (side !== undefined && side !== ballSide)) fail("series-side");
    const m2 = new DD(m).mul(m);
    const num = new DU(1).add(new DU(1).div(m2));
    const den = new DD(4).mul(m2);
    const extra = num.div(den);
    const onAxis = im0 || isExactZero(a.re);
    const widen = (c: Comp): Comp => (c.v.isFinite() ? { v: c.v, r: c.r.add(extra), exact: false } : c);
    // No key: hullSeries gives the node's ball its own.
    return { re: onAxis ? cur.re : widen(cur.re), im: widen(cur.im) };
  };
  /**
   * The key of a node's ball that is a value of its own. A key names one value, so only a
   * node with one candidate gets one. Several candidates are alternatives for the value,
   * and one key for all of them let a gate keep the first and drop the rest, which
   * certified ln(−4 − i·e^(−2000)) with +iπ.
   */
  const ownKey = (name: string, candidates: number): { key?: number } => (candidates === 1 ? { key: atom(name) } : {});
  /**
   * A shortcut that recorded what it stands for, f(arg) (facts.ts noteSeriesMeaning): the
   * hull of the circuit's ball and f's Taylor enclosure on each candidate of arg's ball
   * (ball-series.ts, which proves the remainder). The hull, not f alone, because a
   * hash-consed node may also be reached as its plain circuit. An exclusive meaning is
   * the tail itself, so the Taylor ball is the value and is not hulled with the lead circuit.
   * A part stays an exact 0 only where the circuit has that exact 0 and f is 0 on the whole
   * rectangle, or where an exclusive tail is exactly 0 on the rectangle.
   * An asinAsym meaning is Theorem A above, not a Taylor polynomial.
   */
  const hullSeries = (n: Node, balls: Ball[]): Ball[] => {
    const meanings = seriesMeaningsOf(n);
    if (meanings.length === 0) return balls;
    const hullComp = (c: Comp, s: { v: Decimal; r: Decimal }, zero: boolean): Comp => {
      if (zero && c.exact && c.v.isZero()) return c.v.isNeg() ? NEG_ZERO : ZERO;
      if (!c.v.isFinite() || !c.r.isFinite()) fail("series-hull");
      const v = new B(s.v);
      // |x − y| from above: both orders rounded toward +∞, and the larger is the nonnegative one.
      const absDiff = (x: Decimal, y: Decimal): Decimal => up(Decimal.max(new WU(x).sub(new WU(y)), new WU(y).sub(new WU(x))));
      const gap = absDiff(c.v, v).add(c.r);
      const own = absDiff(s.v, v).add(s.r);
      return { v, r: gap.gt(own) ? gap : own, exact: false };
    };
    const out: Ball[] = [];
    for (const b of balls) {
      let cur = b;
      for (const m of meanings) {
        if (m.arg !== n && axis.has(m.arg) && CUT_FNS.has(m.fn)) cutLater = true;
        const args = m.arg === n ? [b] : memo.get(m.arg);
        if (!args) fail("series-arg");
        for (const a of args as Ball[]) {
          if (!a.re.v.isFinite() || !a.im.v.isFinite()) fail("series-arg");
          if (m.fn === "asinAsym") {
            cur = widenAsym(cur, a, m.side, cutImagOf(m.arg) === -1);
            continue;
          }
          const dec = decadeOf(m.arg);
          if (dec !== undefined && dec < 0 && isExactZero(a.re) && isExactZero(a.im) && a.re.r.isZero() && a.im.r.isZero()) fail("series-range");
          // An exclusive tail's next term can sit far below one ulp of the leading term
          // (Re of cosh((1+i)·10^(−300)) − 1). When the argument is a proved Gaussian
          // inside this ball, enclose the tail at that point.
          let reV = a.re.v;
          let reR = a.re.r;
          let imV = a.im.v;
          let imR = a.im.r;
          if (m.exclusive) {
            const gArg = circuitGaussian(m.arg, laneMemo);
            const holds = (c: Comp, q: Rational): boolean => {
              if (partIsZero(q)) return c.v.isFinite() && c.r.isFinite() && c.v.abs().lte(c.r);
              return c.v.isFinite() && c.r.isFinite() && partContains(c.v, c.r, q, ulp(c.v));
            };
            if (gArg && holds(a.re, gArg.re) && holds(a.im, gArg.im)) {
              const take = (q: Rational, c: Comp): { v: Decimal; r: Decimal } | null => {
                if (partIsZero(q)) return { v: c.v.isZero() ? c.v : new B(0), r: zeroU };
                const t = roundGaussianPart(q, P);
                if (!t.v.isFinite() || !t.r.isFinite()) return null;
                const v = new B(t.v);
                const r = t.exact ? zeroU : new DU(t.r);
                return v.isFinite() && r.isFinite() ? { v, r } : null;
              };
              const reT = take(gArg.re, a.re);
              const imT = take(gArg.im, a.im);
              if (reT && imT) {
                reV = reT.v;
                reR = reT.r;
                imV = imT.v;
                imR = imT.r;
              }
            }
          }
          const f = seriesEnclose(m.fn, { v: reV, r: reR }, { v: imV, r: imR }, P);
          if (!f) fail("series-range");
          const g = f as NonNullable<typeof f>;
          if (m.exclusive) {
            const re = g.reZero ? ZERO : { v: new B(g.re.v), r: new DU(g.re.r), exact: false };
            const im = g.imZero ? ZERO : { v: new B(g.im.v), r: new DU(g.im.r), exact: false };
            if (!g.reZero && (!re.v.isFinite() || !re.r.isFinite())) fail("series-range");
            if (!g.imZero && (!im.v.isFinite() || !im.r.isFinite())) fail("series-range");
            cur = { re, im };
          } else {
            cur = { re: hullComp(cur.re, g.re, g.reZero), im: hullComp(cur.im, g.im, g.imZero) };
          }
        }
      }
      out.push({ re: cur.re, im: cur.im });
    }
    const unique = dedupBalls(out);
    return unique.length === 1 && unique[0] ? [{ ...unique[0], ...ownKey(`H${n.id}`, 1) }] : unique;
  };
  const laneComp = (q: Rational): Comp => {
    const t = roundGaussianPart(q, P);
    const v = new B(t.v);
    if (!v.isFinite()) fail("gaussian-mismatch");
    // Radius 0, but not the exact flag. exactText prints an integer in full and
    // only twelve decimal places, so 10^300 became 301 digits and 1+10^(−16)
    // printed as 1. A zero radius still takes the digit expansion, which shows
    // the tail and keeps a huge power of ten in scientific form.
    if (t.exact) return { v, r: zeroU, exact: false };
    const r = new DU(t.r);
    if (!r.isFinite()) fail("gaussian-mismatch");
    return { v, r, exact: false };
  };
  const laneBall = (g: Gaussian): Ball => ({
    re: partIsZero(g.re) ? ZERO : laneComp(g.re),
    im: partIsZero(g.im) ? ZERO : laneComp(g.im),
    g,
  });
  /** The root check sees the mutant; every other node, and every replacement, sees the real value. */
  const laneSeen = (n: Node, g: Gaussian): Gaussian => {
    const spec = n === root ? budget.gaussianPerturb : undefined;
    if (!spec || spec.den === B0 || gaussianBothZero(g)) return g;
    if (!partIsZero(g.re)) return { re: perturbRational(g.re, spec.num, spec.den), im: g.im };
    return { re: g.re, im: perturbRational(g.im, spec.num, spec.den) };
  };
  const laneHolds = (c: Comp, q: Rational): boolean => {
    if (partIsZero(q)) return c.v.isFinite() && c.r.isFinite() && c.v.abs().lte(c.r);
    if (!c.v.isFinite() || !c.r.isFinite()) return false;
    return partContains(c.v, c.r, q, ulp(c.v));
  };
  const replaceLanePart = (c: Comp, q: Rational): Comp => {
    // Below the ladder cap, a part that does not fit in P stays the engine's ball,
    // so 4+10^(−400) can climb until the tail is a point. At the cap the one-ulp
    // rounding is the certificate (2/(10^600+1) prints −2×10^−600).
    if (!roundGaussianPart(q, P).exact && P < 480) return c;
    const next = laneComp(q);
    if (c.exact && c.r.isZero() && c.v.eq(next.v) && c.v.isNeg() === next.v.isNeg()) return c;
    if (c.exact && c.r.isZero()) return c;
    return next;
  };
  const tightenLane = (n: Node, balls: Ball[], g: Gaussian): Ball[] => {
    const seen = laneSeen(n, g);
    for (const b of balls) {
      if (!laneHolds(b.re, seen.re) || !laneHolds(b.im, seen.im)) fail("gaussian-mismatch");
    }
    return balls.map((b) => ({
      ...b,
      re: partIsZero(g.re) ? b.re : replaceLanePart(b.re, g.re),
      im: partIsZero(g.im) ? b.im : replaceLanePart(b.im, g.im),
      g,
    }));
  };
  /**
   * A carried huge integer (lowering's carryHugeInt) is a node whose gates hold only the
   * bare power, 10^400, while its value is 1−10^400. Its own ball is the exact integer,
   * but a node built on it can read the log inside it (ln(e^H) is H) and so skip the
   * integer: that node's ball is the gates' value, not the value. carriedLogs is those
   * logs; a node that reads one is lossy, and so is everything built on it. A lossy
   * root is refused. A sum or difference whose gate ball misses its operands' sum is
   * replaced by it (see put), and is clean.
   */
  const carriedLogs = new Set<Node>();
  const lossy = new Set<Node>();
  const replaced = new Set<Node>();
  {
    const seenScan = new Set<Node>();
    const scan: Node[] = [root];
    while (scan.length) {
      const m = scan.pop() as Node;
      if (seenScan.has(m)) continue;
      seenScan.add(m);
      if (m.type !== "eml") continue;
      if (isMarkedExactInt(m)) {
        const big = provenInteger(m);
        if (big !== undefined && !Number.isFinite(Number(big))) carriedLogs.add(m.a);
        continue;
      }
      scan.push(m.a, m.b);
      // A sum's operands are not always under its gates, and a carried integer is one that is not.
      for (const op of [sumOperandsOf(m), subOperandsOf(m), besideSumOf(m)]) {
        if (!op) continue;
        if ("huge" in op) scan.push(op.huge, op.other);
        else scan.push(op.left, op.right);
      }
    }
  }
  // Hoisted helpers used by put() — avoids per-node closure allocation.
  const ballTrace = !!process.env.BALL_TRACE;
  // A gate's own mixed ball with an angle (a multiple of π) is the ln word's output: ln(−∞) = ∞ + πi.
  const angledBall = (b: Ball): boolean => (isInf(b.re) ? b.im.q !== undefined : b.re.q !== undefined);
  const hasAnyInf = (b: Ball): boolean => isInf(b.re) || isInf(b.im);
  const isLnOfInfBall = (b: Ball): boolean => isInf(b.re) && !isInf(b.im) && !isExactZero(b.im) && b.im.q !== undefined;
  const isMixedNonArith = (b: Ball): boolean => offAxisInf(b) && !angledBall(b);
  // ∞ ± a finite number is componentwise (ln(−∞) − 2πi = +∞ − πi). The rotation
  // lemmas refuse every infinite operand, which also refused that difference.
  const componentwiseAddSub = (a: Ball, b: Ball, adding: boolean): Ball | null => {
    const aInf = isInf(a.re) || isInf(a.im);
    const bInf = isInf(b.re) || isInf(b.im);
    if (aInf === bInf) return null;
    const inf = aInf ? a : b;
    const fin = aInf ? b : a;
    if (!finiteBall(fin)) return null;
    if ((isInf(inf.re) && !inf.re.exact && inf.re.r.isZero() === false) || (isInf(inf.im) && !inf.im.exact)) return null;
    if (!inf.im.v.isFinite() && !inf.im.exact) return null;
    if (!inf.re.v.isFinite() && !inf.re.exact && !isInf(inf.re)) return null;
    try {
      return adding ? addBall(a, b) : subBall(a, b);
    } catch (err) {
      if (err instanceof BallFail) return null;
      throw err;
    }
  };
  const compMeets = (g: Comp, d: Comp): boolean => new WU(g.v).sub(new WU(d.v)).abs().lte(upWide(g.r, d.r).add(ulp(g.v)).add(ulp(d.v)));
  const finiteComp = (c: Comp): boolean => c.v.isFinite() && c.r.isFinite();
  const strictlyPos = (c: Comp): boolean => finiteComp(c) && c.v.gt(c.r);
  const strictlyNeg = (c: Comp): boolean => finiteComp(c) && c.v.isNeg() && c.v.abs().gt(c.r);
  const nonNeg = (c: Comp): boolean => isExactZero(c) || strictlyPos(c);
  const absLeOne = (c: Comp): boolean => finiteComp(c) && up(c.v).add(c.r).lte(oneU);
  const absLtOne = (c: Comp): boolean => finiteComp(c) && up(c.v).add(c.r).lt(oneU);
  const containsZero = (c: Comp): boolean => finiteComp(c) && c.v.abs().lte(c.r);
  const widenComp = (c: Comp, extra: Decimal): Comp => {
    if (!c.v.isFinite()) return c;
    return { v: c.v, r: c.r.add(extra), exact: false };
  };
  /**
   * Closed image rules (R, I, S, SR) on a library-built node's recorded meaning f(arg).
   * Never snaps a ball to 0: exact 0 is emitted only when a theorem proves the exact
   * part is 0 on the entire operand enclosure (and 0 already lies inside the ball).
   */
  const applyMeanings = (node: Node, list: Ball[]): Ball[] => {
    const ms = meaningsOf(node);
    if (ms.length === 0 || list.length === 0 || !list.every(finiteBall)) return list;
    let cur = list;
    let changed = false;
    for (const m of ms) {
      if (m.arg !== node && axis.has(m.arg) && CUT_FNS.has(m.fn)) cutLater = true;
      const argBalls = memo.get(m.arg);
      if (!argBalls || argBalls.length === 0 || !argBalls.every(finiteBall)) continue;
      const argReal = argBalls.every((a) => isExactZero(a.im));
      const argRealAllNeg = argReal && argBalls.every((a) => a.im.v.isNeg());
      const argImag = argBalls.every((a) => isExactZero(a.re));
      const argImagAllNeg = argImag && argBalls.every((a) => a.re.v.isNeg());

      // Rule S: principal-branch sign selection for inverse trig / hyperbolic functions.
      const filterBy = (pred: (b: Ball) => boolean) => {
        const kept = cur.filter(pred);
        if (kept.length > 0 && kept.length < cur.length) {
          cur = kept;
          changed = true;
        }
      };
      if (m.fn === "asin") {
        if (argBalls.every((a) => strictlyPos(a.re))) filterBy((b) => !strictlyNeg(b.re));
        else if (argBalls.every((a) => strictlyNeg(a.re))) filterBy((b) => !strictlyPos(b.re));
        if (argBalls.every((a) => strictlyPos(a.im))) filterBy((b) => !strictlyNeg(b.im));
        else if (argBalls.every((a) => strictlyNeg(a.im))) filterBy((b) => !strictlyPos(b.im));
      } else if (m.fn === "asinh") {
        if (argBalls.every((a) => strictlyPos(a.re))) filterBy((b) => !strictlyNeg(b.re));
        else if (argBalls.every((a) => strictlyNeg(a.re))) filterBy((b) => !strictlyPos(b.re));
        if (argBalls.every((a) => strictlyPos(a.im))) filterBy((b) => !strictlyNeg(b.im));
        else if (argBalls.every((a) => strictlyNeg(a.im))) filterBy((b) => !strictlyPos(b.im));
      } else if (m.fn === "atan" || m.fn === "atanh") {
        if (argBalls.every((a) => strictlyPos(a.re))) filterBy((b) => !strictlyNeg(b.re));
        else if (argBalls.every((a) => strictlyNeg(a.re))) filterBy((b) => !strictlyPos(b.re));
        if (m.fn === "atanh" && argImag) {
          if (argBalls.every((a) => strictlyPos(a.im))) filterBy((b) => !strictlyNeg(b.im));
          else if (argBalls.every((a) => strictlyNeg(a.im))) filterBy((b) => !strictlyPos(b.im));
        }
        if (m.fn === "atanh" && argReal && invMeaningsOf(node).some((k) => k.fn === "atanh")) {
          const stamp = cutImagOf(m.arg);
          if (stamp === -1 || argRealAllNeg) {
            if (cur.every((b) => strictlyPos(b.im))) fail("atanh-bank");
            filterBy((b) => !strictlyPos(b.im));
          } else if (stamp !== 0 && !argBalls.some((a) => a.im.v.isNeg())) {
            if (cur.every((b) => strictlyNeg(b.im))) fail("atanh-bank");
            filterBy((b) => !strictlyNeg(b.im));
          }
        }
      }

      // Rule R (and SR when run after remainder widening): real-axis preservation (Im = 0).
      let realOutput = false;
      if (argReal && !argRealAllNeg) {
        switch (m.fn) {
          case "exp":
          case "sin":
          case "cos":
          case "tan":
          case "sinh":
          case "cosh":
          case "tanh":
          case "atan":
          case "asinh":
            realOutput = true;
            break;
          case "ln":
            realOutput = argBalls.every((a) => strictlyPos(a.re));
            break;
          case "sqrt":
            realOutput = argBalls.every((a) => nonNeg(a.re));
            break;
          case "asin":
          case "acos":
            realOutput = argBalls.every((a) => absLeOne(a.re));
            break;
          case "atanh":
            realOutput = argBalls.every((a) => absLtOne(a.re));
            break;
          case "pow": {
            const yBalls = m.y ? memo.get(m.y) : undefined;
            if (yBalls && yBalls.length > 0 && yBalls.every((y) => finiteBall(y) && isExactZero(y.im) && !y.im.v.isNeg()) && argBalls.every((a) => strictlyPos(a.re))) {
              realOutput = true;
            }
            break;
          }
          default:
            break;
        }
      } else if (argImag && (m.fn === "cos" || m.fn === "cosh")) {
        realOutput = true;
      }
      if (realOutput) {
        let updated = false;
        const next = cur.map((b) => {
          if (isExactZero(b.im) && !b.im.v.isNeg()) return b;
          if (!containsZero(b.im)) return b;
          updated = true;
          return { re: b.re, im: ZERO, ...(b.key !== undefined ? { key: b.key } : {}) };
        });
        if (updated) {
          cur = next;
          changed = true;
        }
      }

      // Rule I: imaginary-axis preservation (Re = 0).
      let imagOutput = false;
      if (argImag && !argImagAllNeg) {
        switch (m.fn) {
          case "sin":
          case "sinh":
          case "tan":
          case "tanh":
          case "asin":
          case "atanh":
            imagOutput = true;
            break;
          case "asinh":
            imagOutput = argBalls.every((a) => absLeOne(a.im));
            break;
          case "atan":
            imagOutput = argBalls.every((a) => absLtOne(a.im));
            break;
          default:
            break;
        }
      } else if (argReal && m.fn === "sqrt" && argBalls.every((a) => strictlyNeg(a.re))) {
        imagOutput = true;
      }
      if (imagOutput) {
        let updated = false;
        const next = cur.map((b) => {
          if (isExactZero(b.re) && !b.re.v.isNeg()) return b;
          if (!containsZero(b.re)) return b;
          updated = true;
          return { re: ZERO, im: b.im, ...(b.key !== undefined ? { key: b.key } : {}) };
        });
        if (updated) {
          cur = next;
          changed = true;
        }
      }
    }
    return changed ? dedupBalls(cur) : cur;
  };
  const put = (n: Node, rawIn: Ball[]): void => {
    let raw = rawIn;
    const arith = ops.has(n) || rots.has(n);
    if (n.type === "eml") {
      if (arith && raw.some(hasAnyInf)) {
        const w = ops.get(n);
        if ((w && (w.op === "add" || w.op === "sub")) || (rots.has(n) && !rotFallback.has(n))) sumOfInf.add(n);
      }
      if (!arith && raw.some(isLnOfInfBall)) lnOfInf.add(n);
      // A loaded sum or difference note is the operation. Apply it before the
      // mixed-infinity check: a coincidental word match can decide a different
      // operation, and the gates of x + 1 at ∞i lose the finite part.
      const notedSum = sumOperandsOf(n);
      const notedSub = notedSum ? undefined : subOperandsOf(n);
      const notedArm = notedSum ?? notedSub;
      if (notedArm && notedArm.left !== n && notedArm.right !== n && !(notedSub && isNaiveSubOf(n, notedArm.left, notedArm.right))) {
        const left = memo.get(notedArm.left);
        const right = memo.get(notedArm.right);
        if (left?.length === 1 && right?.length === 1 && left[0] && right[0]) {
          const hit = componentwiseAddSub(left[0], right[0], notedSum !== undefined);
          if (hit) raw = [hit];
        }
      }
      const notedInfinite = raw !== rawIn && raw.some(hasAnyInf);
      if (!notedInfinite && (arith || (n.a.type !== "one" && n.b.type !== "one")) && raw.some(arith ? offAxisInf : isMixedNonArith)) {
        // The ln word's own gates (one on a side) hold angles of an infinity; arithmetic nodes do not.
        const word = ops.get(n);
        const decided = word !== undefined && !opFallback.has(n);
        // A subtraction's template also matches the div word, so a rotation decided directly is a sum.
        const rotated = rots.has(n) && !rotFallback.has(n);
        const limit = decided && !rotated && DIRECT_LIMIT_OPS.has(word.op);
        const sums = (decided && (word.op === "add" || word.op === "sub")) || rotated;
        // A decided add or sub is the componentwise limit, including ∞ + i.
        // The both-infinite exemption missed that sum and refused a proved ∞ + i.
        if (!limit && !sums) mixedInf.add(n);
      }
      // A domain add or sub whose magnitude is unknown is a rotation (lowering's
      // rotSub). Its lemmas need finite operands: an infinite one comes out with
      // the wrong sign (−∞i for −∞, −∞i for +∞). The add note covers only the
      // unknown-magnitude sum, and only when both operand nodes were stored.
      // Subtraction has no add note. subOfExp also drops an operand whose root
      // gate is E 1, so that node is never stored and the note cannot see it.
      const noted = precisionNoteOf(n);
      const sum = sumOperandsOf(n);
      const sub = subOperandsOf(n);
      if ((noted?.kind === "add" && noted.left !== n && noted.right !== n) || (sum && sum.left !== n && sum.right !== n) || (sub && sub.left !== n && sub.right !== n)) {
        const arms: { left: Node; right: Node; adding: boolean }[] = [];
        if (noted?.kind === "add" && noted.left !== n && noted.right !== n) arms.push({ left: noted.left, right: noted.right, adding: true });
        if (sum && sum.left !== n && sum.right !== n) arms.push({ ...sum, adding: true });
        // naiveSub (eml(ln x, exp y)) is not a rotation: its gate walk handles
        // exact real ±∞ operands directly (same-sign infinities fail inside gate()).
        if (sub && sub.left !== n && sub.right !== n && !isNaiveSubOf(n, sub.left, sub.right)) arms.push({ ...sub, adding: false });
        for (const arm of arms) {
          const left = memo.get(arm.left);
          const right = memo.get(arm.right);
          if (left?.length === 1 && right?.length === 1 && left[0] && right[0]) {
            const hit = componentwiseAddSub(left[0], right[0], arm.adding);
            if (hit) {
              raw = [hit];
              continue;
            }
          }
          if ((left && left.some(nonFiniteBall)) || (right && right.some(nonFiniteBall))) fail("nonfinite");
          if ((!left || !right) && raw.some(nonFiniteBall)) fail("nonfinite");
        }
        // A sum or difference of a carried huge integer (carriedLogs below) has gates that
        // hold only the bare power, so its gate ball can miss the operands' sum by the whole
        // small part: (1−10^400)+exp(−1000) came out as −10^400 ± 10^(−73), the 1 outside
        // the ball. The operands' own balls are sound, and so is their sum or difference.
        // Only a sum with no ball that meets it is replaced, and it is then clean.
        if (carriedLogs.size > 0) {
          for (const arm of arms) {
            const left = memo.get(arm.left);
            const right = memo.get(arm.right);
            if (!left || !right || left.length === 0 || right.length === 0) continue;
            if (!left.every(finiteBall) || !right.every(finiteBall) || !raw.every(finiteBall)) continue;
            if (left.length * right.length > MAX_BRANCHES) continue;
            const direct: Ball[] = [];
            try {
              for (const x of left) for (const y of right) direct.push(arm.adding ? addBall(x, y) : subBall(x, y));
            } catch (err) {
              if (err instanceof BallFail) continue;
              throw err;
            }
            if (!direct.every(finiteBall)) continue;
            if (raw.every((g) => direct.every((d) => !compMeets(g.re, d.re) || !compMeets(g.im, d.im)))) {
              raw = direct;
              replaced.add(n);
              break;
            }
          }
        }
      }
    }
    let balls = hullSeries(n, raw);
    const rem = remainderOf(n);
    if (rem) {
      // A non-shortcut arithmetic word that inherited seriesErrorExp from exact-real operands
      // keeps its exact-0 imaginary part: the operands already absorbed their real remainders.
      let keepRealIm = false;
      if (!isSeriesShortcut(n) && balls.every((b) => isExactZero(b.im))) {
        const op = ops.get(n);
        if (op && !opFallback.has(n)) {
          const xs = memo.get(op.x);
          const ys = op.y ? memo.get(op.y) : undefined;
          if (xs && xs.length > 0 && xs.every((c) => finiteBall(c) && isExactZero(c.im)) && (!op.y || (ys && ys.length > 0 && ys.every((c) => finiteBall(c) && isExactZero(c.im))))) {
            keepRealIm = true;
          }
        }
      }
      const candidates = balls.length;
      const shortcutNote = seriesShortcutText(n);
      const leadNote = shortcutNote === "series shortcut: the leading term z, for a small |z|" || shortcutNote === LEAD_SHORTCUT;
      const baseExtra = rem.exp !== undefined ? new DU(10).pow(rem.exp + 1) : zeroU;
      balls = balls.map((b) => {
        let extra = baseExtra;
        if (rem.cube) {
          const m = up(b.re.v).add(b.re.r).add(up(b.im.v)).add(b.im.r);
          extra = extra.add(m.mul(m).mul(m));
        }
        // A real leading-term shortcut (sinh, artanh, arcsin, or tinyRealArgument of a real) or proven real op stays real:
        // the dropped tail is real, so an exact 0 imag is not widened into a bound.
        const keepIm = keepRealIm || (leadNote && isExactZero(b.im));
        return { re: widenComp(b.re, extra), im: keepIm ? b.im : widenComp(b.im, extra), ...ownKey(`W${n.id}`, candidates) };
      });
    }
    // A leaf is its own exact value, zero signs included. A fact names an axis, not the
    // sign of a zero the gates rebuilt, so a fact-typed zero is not sure.
    const leafSure = n.type === "one" || n.type === "input" || n.type === "var";
    const afterMeanings = applyMeanings(n, balls);
    const taggedBalls: Ball[] = new Array(afterMeanings.length);
    let f: ReturnType<typeof factsOf> | undefined;
    for (let i = 0; i < afterMeanings.length; i += 1) {
      const b0 = afterMeanings[i]!;
      const b = leafSure && !b0.sure ? { ...b0, sure: true } : b0;
      if (b.kind) {
        taggedBalls[i] = b;
        continue;
      }
      if (f === undefined) f = factsOf(n);
      if (f.imaginaryUnit || f.imagRational) {
        taggedBalls[i] = { ...b, kind: "imag" };
        continue;
      }
      const realLeaf = f.real || f.integer !== undefined || !!f.rational || !!f.decimal || leafSure;
      taggedBalls[i] = realLeaf && isExactZero(b.im) && !b.im.v.isNeg() ? { ...b, kind: "real" } : b;
    }
    memo.set(n, taggedBalls);
    noteSign(n);
    if (laneOn && useWords && !underAbs.has(n)) {
      const cur = memo.get(n);
      const g0 = cur && circuitGaussian(n, laneMemo);
      if (cur && g0 && !gaussianBothZero(g0)) memo.set(n, tightenLane(n, cur, g0));
    }
    if (ballTrace) { const fmt = (c: Comp) => (c.exact && c.v.isZero() ? (c.v.isNeg() ? "-0" : "+0") : c.v.toString().slice(0, 8) + (c.exact ? "" : "~")); const o = ops.get(n); console.error("T", n.id, n.type, o ? o.op + (opFallback.has(n) ? "!fb" : "") + `(${o.x.id}${o.y ? "," + o.y.id : ""})` : "", (memo.get(n) ?? []).map((b) => `${fmt(b.re)},${fmt(b.im)}${b.kind ? ":" + b.kind : ""}${annexKept.has(b) ? "!" : ""}`).join(" | ")); }
    if (traceCut) cutOf.set(n, imFromCut(n));
  };
  const signKey = (b: Ball): number => (b.re.v.isNeg() ? 1 : 0) + (b.im.v.isNeg() ? 2 : 0);
  const unsettledZero = (bs: Ball[]): boolean =>
    bs.length > 0 && bs.every((b) => isExactZero(b.re) && isExactZero(b.im)) && bs.some((b) => signKey(b) !== signKey(bs[0] as Ball));
  /** A node below a div, inv or sqrt that read an unsigned zero. Its gates may hold the other sign. */
  const tainted = new Set<Node>();
  /**
   * Zeros made by an imaginary factor (i·0, πi·0), and zeros computed from one. Annex G
   * keeps i·0 imaginary; the ball keeps +0+0i, which a reader would take for a real +0.
   */
  const imagZero = new Set<Node>();
  const nonNegPart = (c: Comp): boolean => {
    if (!c.v.isFinite() || !c.r.isFinite()) return false;
    if (isExactZero(c)) return !c.v.isNeg();
    return c.v.gt(c.r);
  };
  /**
   * A product of non-negative parts, one factor an exact 0 and one not a real: i·0, πi·0.
   * Every part of it is +0, but bothSigns also emits −0. It is stored as one +0+0i so the
   * branch count stays finite, and marked imagZero so no reader takes it for a real +0.
   */
  const imagZeroProduct = (n: Node): boolean => {
    const op = ops.get(n);
    if (!op || op.op !== "mul" || !op.y) return false;
    const xs = memo.get(op.x);
    const ys = memo.get(op.y);
    if (!xs || !ys || xs.length === 0 || ys.length === 0) return false;
    const nonNeg = (b: Ball) => nonNegPart(b.re) && nonNegPart(b.im);
    if (!xs.every(nonNeg) || !ys.every(nonNeg)) return false;
    const zeroVec = (b: Ball) => isExactZero(b.re) && isExactZero(b.im);
    const imagFactor = (bs: Ball[]) => bs.some((b) => !isExactZero(b.im));
    return (xs.every(zeroVec) && imagFactor(ys)) || (ys.every(zeroVec) && imagFactor(xs));
  };
  /**
   * Zeros noteSign settled to a proved +0 from both signs, and nodes built on one.
   * The gates read +0 right, but a zero they make from it (0/(−∞)) has no proved sign.
   */
  const settled = new Set<Node>(), fromSettled = new Set<Node>();
  /** Nodes with no variable below them. Their exact-zero balls are the circuit's own sign. */
  const closedMemo = new Map<Node, boolean>();
  const closed = (n: Node): boolean => {
    const known = closedMemo.get(n);
    if (known !== undefined) return known;
    const todo: Node[] = [n];
    while (todo.length > 0) {
      const m = todo[todo.length - 1] as Node;
      if (closedMemo.has(m)) {
        todo.pop();
        continue;
      }
      if (m.type !== "eml") {
        todo.pop();
        closedMemo.set(m, m.type !== "var");
        continue;
      }
      const ka = closedMemo.get(m.a);
      const kb = closedMemo.get(m.b);
      if (ka === undefined) todo.push(m.a);
      if (kb === undefined) todo.push(m.b);
      if (ka !== undefined && kb !== undefined) {
        todo.pop();
        closedMemo.set(m, ka && kb);
      }
    }
    return closedMemo.get(n) as boolean;
  };
  /** The short subtraction word a − b (lowering's naiveSub), which is not one of OP_WORDS. */
  const naiveSubOp = (n: Node): { op: string; x: Node; y?: Node } | null => {
    if (n.type !== "eml") return null;
    const bind = matchShape(NAIVE_SUB_TMPL, n);
    return bind?.x && bind.y ? { op: "sub", x: bind.x, y: bind.y } : null;
  };
  /** Nothing unsettled, unsigned or misread went into this node. */
  const quiet = (n: Node): boolean => {
    if (read.has(n) || tainted.has(n) || bad.has(n) || signRead.has(n)) return false;
    const op = ops.get(n);
    const kids = op ? (op.y ? [op.x, op.y] : [op.x]) : n.type === "eml" ? [n.a, n.b] : [];
    return kids.every((k) => !bad.has(k) && !read.has(k) && !tainted.has(k));
  };
  const certMemo = new Map<Node, -1 | 1 | null>();
  /**
   * The IEEE sign of a real value, proved along its whole path, or null.
   * A finite nonzero real reads its sign off its ball, unless an unsettled or
   * unsigned zero went into it. An exact real 0 is signed only by its operation
   * on signed operands: a field or constant 0 is +0 (a −0 field is refused before
   * this), and ×, ÷, negation, sums and √ follow IEEE. Every operand must itself
   * be real, so an imaginary factor (Annex G keeps i·0 imaginary) signs nothing.
   */
  const certSign = (n: Node, depth = 0): -1 | 1 | null => {
    const cached = certMemo.get(n);
    if (cached !== undefined) return cached;
    if (depth > 400) return null;
    const bs = memo.get(n);
    if (!bs) return null;
    if (imagZero.has(n)) {
      certMemo.set(n, null);
      return null;
    }
    let sign: -1 | 1 | null = null;
    const realAxis = (b: Ball) => finiteBall(b) && isExactZero(b.im) && !b.im.v.isNeg();
    // An operation's exact 0 may carry both signs in both parts (bothSigns). Its
    // realness comes from its operands; a leaf's from its own +0 imaginary part.
    const zero = bs.length > 0 && bs.every((b) => isExactZero(b.re) && isExactZero(b.im));
    const off = bs.length > 0 && bs.every((b) => realAxis(b) && !isExactZero(b.re) && b.re.v.abs().gt(b.re.r));
    if (off) {
      const first = (bs[0] as Ball).re.v.isNeg() ? -1 : 1;
      if (!read.has(n) && !tainted.has(n) && bs.every((b) => (b.re.v.isNeg() ? -1 : 1) === first)) sign = first;
    } else if (zero) {
      if (useWords && ops.get(n)?.op === "abs" && !read.has(n) && !tainted.has(n)) {
        certMemo.set(n, 1);
        return 1;
      }
      const unanimous = bs.every((b) => b.re.v.isNeg() === (bs[0] as Ball).re.v.isNeg() && !b.im.v.isNeg() && b.kind !== "imag");
      const ballSign: -1 | 1 = (bs[0] as Ball).re.v.isNeg() ? -1 : 1;
      const isZero = (m: Node | undefined) => !!m && (memo.get(m) ?? []).length > 0 && (memo.get(m) as Ball[]).every((b) => isExactZero(b.re) && isExactZero(b.im));
      // rotSub lowers a ± b as ln(...)/(iπ); when complex operands cancel to 0 (e.g.
      // i + (−i) inside cos(π/2)), dividing 0 by iπ leaves bothSigns unsettled even
      // though the operand parts prove the IEEE sign componentwise.
      const sumOp = useWords ? sumOperandsOf(n) : undefined;
      const subOp = !sumOp && useWords ? subOperandsOf(n) : undefined;
      const rot = !sumOp && !subOp && useWords ? rots.get(n) : undefined;
      const bin = sumOp
        ? { a: sumOp.left, b: sumOp.right, sub: false }
        : subOp
          ? { a: subOp.left, b: subOp.right, sub: true }
          : rot && !rot.viaExp
            ? { a: rot.a, b: rot.b, sub: true }
            : null;
      if (
        bin &&
        bin.a !== n &&
        bin.b !== n &&
        !bad.has(bin.a) &&
        !read.has(bin.a) &&
        !tainted.has(bin.a) &&
        !imagZero.has(bin.a) &&
        !fromSettled.has(bin.a) &&
        !bad.has(bin.b) &&
        !read.has(bin.b) &&
        !tainted.has(bin.b) &&
        !imagZero.has(bin.b) &&
        !fromSettled.has(bin.b) &&
        (!isZero(bin.a) || certSign(bin.a, depth + 1) !== null) &&
        (!isZero(bin.b) || certSign(bin.b, depth + 1) !== null)
      ) {
        const as = memo.get(bin.a);
        const bsBin = memo.get(bin.b);
        if (as && bsBin && as.length > 0 && bsBin.length > 0 && as.every(finiteBall) && bsBin.every(finiteBall)) {
          const binPartSign = (xs: Comp[], ys: Comp[]): -1 | 1 | null => {
            const allNonZero = (cs: Comp[]) => cs.every((c) => !isExactZero(c) && c.v.abs().gt(c.r));
            if (allNonZero(xs) && allNonZero(ys)) return 1;
            const exactZeroSign = (cs: Comp[]): -1 | 1 | null =>
              cs.every((c) => isExactZero(c) && c.v.isNeg() === (cs[0] as Comp).v.isNeg()) ? ((cs[0] as Comp).v.isNeg() ? -1 : 1) : null;
            const sx = exactZeroSign(xs);
            const sy = exactZeroSign(ys);
            if (sx === null || sy === null) return null;
            const right = bin.sub ? (sy === 1 ? -1 : 1) : sy;
            return sx === -1 && right === -1 ? -1 : 1;
          };
          const reSign = binPartSign(as.map((b) => b.re), bsBin.map((b) => b.re));
          const imSign = binPartSign(as.map((b) => b.im), bsBin.map((b) => b.im));
          if (reSign !== null && imSign === 1) sign = reSign;
        }
      }
      const op = sign === null && useWords ? (matchNamed(n, "neg") ?? ops.get(n) ?? naiveSubOp(n)) : null;
      const sx = op ? certSign(op.x, depth + 1) : null;
      const sy = op?.y ? certSign(op.y, depth + 1) : null;
      if (op) {
        switch (op.op) {
          case "neg":
            sign = sx === null ? null : sx === 1 ? -1 : 1;
            break;
          case "mul":
            sign = sx !== null && sy !== null && (isZero(op.x) || isZero(op.y)) ? (sx === sy ? 1 : -1) : null;
            break;
          case "div":
            sign = sx !== null && sy !== null && isZero(op.x) && !isZero(op.y) ? (sx === sy ? 1 : -1) : null;
            break;
          case "mulTwo":
          case "divTwo":
          case "twoMul":
          case "sqrt":
            sign = sx;
            break;
          case "sq":
            sign = sx === null ? null : 1;
            break;
          case "add":
          case "sub":
            if (sx !== null && sy !== null) {
              const right = op.op === "sub" ? (sy === 1 ? -1 : 1) : sy;
              // Two zeros: −0 only for (−0) + (−0). Two nonzero reals that cancel: +0.
              if (isZero(op.x) && isZero(op.y)) sign = sx === -1 && right === -1 ? -1 : 1;
              else if (!isZero(op.x) && !isZero(op.y)) sign = 1;
            }
            break;
        }
      } else if (sign === null && unanimous && (n.type === "var" || n.type === "input" || n.type === "one" || provenInteger(n) === B0 || (closed(n) && quiet(n)))) {
        sign = ballSign;
      }
    }
    certMemo.set(n, sign);
    return sign;
  };
  /** Negative real, or |Re|>1, with an exact 0 imag: a cut the zero's sign would select. */
  const axisBall = (b: Ball): boolean => {
    if (!isExactZero(b.im) || !b.re.v.isFinite()) return false;
    if (!(b.re.exact || b.re.v.abs().gt(b.re.r))) return false;
    return b.re.v.isNeg() || b.re.v.abs().gt(1);
  };
  const noteSign = (n: Node): void => {
    const stored = memo.get(n);
    if (!stored) return;
    if (imagRecip.size > 0 && imagRecip.has(n)) return;
    const allZero = stored.every(zeroVector);
    const unsettled = allZero && unsettledZero(stored);
    const rot = rots.size > 0 && rots.has(n) && !rotFallback.has(n) ? rots.get(n) : undefined;
    const op = ops.size > 0 ? ops.get(n) : undefined;
    const needAddSubMix = !!(rot || (op && (op.op === "add" || op.op === "sub")));
    const needKids =
      carriedLogs.size > 0 ||
      infGate.size > 0 ||
      mixedInf.size > 0 ||
      needAddSubMix ||
      (lnOfInf.size > 0 && belowSumOfInf.size > 0) ||
      belowLnOfInf.size > 0 ||
      sumOfInf.size > 0 ||
      belowSumOfInf.size > 0 ||
      signRead.size > 0 ||
      tainted.size > 0 ||
      settled.size > 0 ||
      fromSettled.size > 0 ||
      (allZero && imagZero.size > 0) ||
      unsettled ||
      bad.size > 0 ||
      read.size > 0;
    if (!needKids) {
      if (allZero) {
        if (stored.some((b) => b.kind === "imag")) imagZero.add(n);
        if (!internal.has(n)) {
          const sign = certSign(n);
          if (sign !== null) {
            const same = stored.every((b) => b.re.v.isNeg() === (sign === -1) && !b.im.v.isNeg());
            if (!same && sign === -1) bad.add(n);
          }
        }
      }
      return;
    }
    const beside = n.type === "eml" ? besideSumOf(n) : undefined;
    const twoScaled = isTwoScaled(n);
    if (twoScaled && !carryZero) signedDiff = true;
    const scaled = carryZero && twoScaled ? (sumOperandsOf(n) ?? subOperandsOf(n)) : undefined;
    const kids = rot
      ? [rot.a, rot.b]
      : op
        ? op.y ? [op.x, op.y] : [op.x]
        : beside
          ? [beside.huge, beside.other]
          : scaled
            ? [scaled.left, scaled.right]
            : n.type === "eml"
              ? [n.a, n.b]
              : [];
    if (carriedLogs.size > 0) {
      const reads = [...kids];
      // A word that fell back to its gates reads the gates' children, not its operands.
      if (n.type === "eml" && (opFallback.has(n) || rotFallback.has(n))) reads.push(n.a, n.b);
      for (const m of meaningsOf(n)) reads.push(m.arg, ...(m.y ? [m.y] : []));
      for (const m of seriesMeaningsOf(n)) reads.push(m.arg);
      for (const m of invMeaningsOf(n)) reads.push(m.arg);
      if (replaced.has(n)) lossy.delete(n);
      else if (carriedLogs.has(n) || reads.some((k) => k !== n && lossy.has(k))) lossy.add(n);
    }
    if (infGate.size > 0 && (infGate.has(n) || kids.some((k) => infGate.has(k)))) infGate.add(n);
    if (mixedInf.size > 0 && (mixedInf.has(n) || kids.some((k) => mixedInf.has(k)))) mixedInf.add(n);
    // A sum or difference whose operand holds an infinity beside a finite non-zero part: the rotation
    // and the gates keep the real direction and drop that part ((ln 0 + πi) − 1 read −∞).
    if (needAddSubMix) {
      const fallback = rot ? rotFallback.has(n) : opFallback.has(n);
      if (!fallback && kids.some((k) => memo.get(k)?.some(offAxisInf))) mixedInf.add(n);
    }
    if (((lnOfInf.size > 0 && belowSumOfInf.size > 0) || belowLnOfInf.size > 0) && kids.some((k) => (lnOfInf.has(k) && belowSumOfInf.has(k)) || belowLnOfInf.has(k))) belowLnOfInf.add(n);
    if ((sumOfInf.size > 0 || belowSumOfInf.size > 0) && kids.some((k) => sumOfInf.has(k) || belowSumOfInf.has(k))) belowSumOfInf.add(n);
    if ((signRead.size > 0 && signRead.has(n)) || (tainted.size > 0 && kids.some((k) => tainted.has(k)))) tainted.add(n);
    if ((settled.size > 0 || fromSettled.size > 0) && kids.some((k) => settled.has(k) || fromSettled.has(k))) fromSettled.add(n);
    if (allZero && (stored.some((b) => b.kind === "imag") || (imagZero.size > 0 && kids.some((k) => imagZero.has(k))))) imagZero.add(n);
    if (unsettled && !internal.has(n) && !((bad.size > 0 || read.size > 0) && kids.some((k) => bad.has(k) || read.has(k))) && imagZeroProduct(n)) {
      memo.set(n, [{ ...zeroBall(ZERO, ZERO), kind: "imag", sure: true }]);
      imagZero.add(n);
      return;
    }
    // A real zero whose sign is proved along its whole path is that signed zero, whatever
    // the gates left: bothSigns forgets it, and a div's gates rebuild a −0 as +0.
    // Internal OP_WORDS gates and −0 intermediates keep their multi-sign stored zero
    // so direct arithmetic (+, −) does not fall back to gates; the root replaces out.
    if (!internal.has(n) && allZero) {
      const sign = certSign(n);
      if (sign !== null) {
        const same = stored.every((b) => b.re.v.isNeg() === (sign === -1) && !b.im.v.isNeg());
        if (!same && sign === -1) bad.add(n);
        return;
      }
    }
    // A known −0 went in and bothSigns forgot which sign came out. The source product
    // of a +0 and a negative real is not this: its factors are not themselves −0.
    const lost = unsettled && kids.some((k) => (memo.get(k) ?? []).some(negZeroPart));
    if (((bad.size > 0 || read.size > 0) && kids.some((k) => bad.has(k) || read.has(k))) || lost) {
      read.add(n);
      if (!internal.has(n) && stored.every(axisBall)) axis.add(n);
    } else if (unsettled) bad.add(n);
  };
  /** Nodes whose imaginary part comes from the lower-cut convention (filled only under `cut`). */
  const cutOf = new Map<Node, boolean>();
  /**
   * The point engine's rule (exact.ts exactEml, passState.gateCutIm) read from balls. A gate
   * eml(a, b) with a nonzero imaginary part carries the cut when it takes ln of a negative
   * real (an exact 0 imaginary part, or one that is itself from the cut and whose ball
   * cannot be told from 0), or when a already carries it into exp.
   */
  const imFromCut = (n: Node): boolean => {
    if (n.type !== "eml" || isMarkedExactInt(n)) return false;
    const beside = besideSumOf(n);
    if (beside) return cutOf.get(beside.huge) === true || cutOf.get(beside.other) === true;
    const value = memo.get(n);
    const y = memo.get(n.b);
    if (!value || !y || !value.every((v) => v.im.v.isFinite() && !isExactZero(v.im))) return false;
    const negativeReal = (c: Ball): boolean => {
      const negative = c.re.v.isNeg() && (c.re.exact || c.re.v.abs().gt(c.re.r));
      return negative && (isExactZero(c.im) || (cutOf.get(n.b) === true && c.im.v.abs().lte(c.im.r)));
    };
    return y.every(negativeReal) || cutOf.get(n.a) === true;
  };
  const fromInv = (p: InvPart): Comp => {
    if (p.q) return fromQ({ n: p.q.n, d: p.q.d });
    if (p.exact && (p.negZero || p.v === "-0")) return NEG_ZERO;
    if (p.exact && p.v === "0") return ZERO;
    if (p.exact) {
      const v = new B(p.v);
      return v.sd() <= P ? { v, r: zeroU, exact: true } : { v, r: ulp(v), exact: false };
    }
    return { v: new B(p.v), r: new DU(p.r).add(zeroU), exact: false };
  };
  /** A real whose imag sign is +0: a decimal, a rational, an integer, or a word on the real axis. */
  const realPositiveZero = (n: Node, balls: Ball[]): boolean => {
    if (n.type === "input" || n.type === "var") return false;
    const stamp = cutImagOf(n);
    if (stamp === -1 || stamp === 0) return false;
    if (provenInteger(n) !== undefined) return true;
    const f = factsOf(n);
    if (f.integer !== undefined || f.decimal != null || f.rational != null || f.real === true) return true;
    // A word-built real (exp, a power) is not one of those facts. Its balls sit
    // on the axis, and a −0 among them is the negation of +0, not the other bank.
    return balls.length > 0 && balls.every((b) => b.im.exact && b.im.v.isZero() && b.re.v.isFinite());
  };
  /**
   * acosh of an exact real x < −1 follows the sign of an imaginary zero. Unary
   * minus leaves Im −0, whose value is the lower bank. That argument's ball is
   * Im +0, the same ball as a constructed +0, so neither bank can be certified.
   * A float Im +0, as in 2−4, keeps the upper bank. An inexact real, such as
   * −1 − 10^−320, is left to the template.
   */
  const acoshImagNegZero = (arg: Node, args: Ball[]): boolean => {
    const onCut = args.some((a) => a.re.exact && a.re.v.lt(-1) && a.im.exact && a.im.v.isZero());
    if (!onCut) return false;
    try {
      const floated = evaluateReport(arg);
      return !floated.unverified && Object.is(floated.value.im, -0) && floated.value.re < -1;
    } catch {
      return false;
    }
  };
  /**
   * A parser stamp of Im −0, or of a zero whose sign was not followed, under
   * the argument (library.ts noteCutImag). The stamped node is a fresh 1 times
   * the real, so its ball and its float are the promotion +0: acoshImagNegZero
   * cannot see that sign. A field x = −2 − 0i reaches acosh(x − y) this way.
   */
  const stampedSign = (arg: Node): boolean => {
    const seen = new Set<Node>();
    const stack: Node[] = [arg];
    while (stack.length && seen.size < 20_000) {
      const n = stack.pop();
      if (!n || seen.has(n)) continue;
      seen.add(n);
      const stamp = cutImagOf(n);
      if (stamp === -1 || stamp === 0) return true;
      if (n.type === "eml") stack.push(n.a, n.b);
    }
    return stack.length > 0;
  };
  /** The template ball of a marked inverse, or null to walk the lowering instead. */
  const invOf = (m: InvMeaning): Ball[] | "refuse" | null => {
    let args = memo.get(m.arg);
    if (!args) return null;
    const acoshStamp = m.fn === "acosh" ? cutImagOf(m.arg) : null;
    if (m.fn === "acosh" && acoshStamp === null && acoshImagNegZero(m.arg, args)) fail("acosh-sign");
    // A stamped −0 or unknown zero under an unstamped real-axis argument on the cut
    // x <= 1 (e.g. a field x = −2 − 0i inside acosh(x − y)) is not carried by the ball.
    if (m.fn === "acosh" && acoshStamp === null && args.some((a) => a.im.exact && a.im.v.isZero() && a.re.v.lte(1)) && stampedSign(m.arg)) fail("acosh-sign");
    // A real is Im +0. Its word carries both imag zeros, including a word that
    // is not a decimal, a rational, or an integer. Certifying both banks hulls
    // them, and keeping only −0 is the lower bank. A lone −0 stays: that
    // operand is the other bank. An input or a variable keeps the sign it was
    // given. A real minus an imaginary +0 is stamped −0: the ball's +0 is the
    // promotion, not that sign.
    // G.7: acos of a real is the real function, so its template's Im −0 (the limit of acos(x + 0i))
    // is the promotion +0 when a later inverse reads it. An explicit complex argument has no such
    // promotion, and the parser refuses its zero sign before it reaches here.
    const realAcos = (n: Node): boolean => {
      const inner = invMeaningsOf(n).find((k) => k.fn === "acos" && k.arg !== n);
      if (!inner || cutImagOf(n) !== null) return false;
      const innerArgs = memo.get(inner.arg);
      return !!innerArgs && cutImagOf(inner.arg) !== -1 && cutImagOf(inner.arg) !== 0 && realPositiveZero(inner.arg, innerArgs);
    };
    if (realAcos(m.arg) && (m.fn === "asin" || m.fn === "acos" || m.fn === "atanh" || m.fn === "acosh")) {
      args = args.map((b) => (b.im.exact && b.im.v.isZero() && b.im.v.isNeg() ? { ...b, im: ZERO } : b));
    }
    // arctan(±i) = ±∞i. The enclosure below is finite, and the gates of the loaded
    // word lose the direction, so the pole is read from the argument itself.
    if (m.fn === "atan") {
      const poles: Ball[] = [];
      let pole = args.length > 0;
      for (const a of args) {
        const re0 = a.re.exact && a.re.r.isZero() && a.re.v.isZero();
        const im1 = a.im.exact && a.im.r.isZero() && a.im.v.abs().eq(1);
        if (!re0 || !im1) {
          pole = false;
          break;
        }
        poles.push({ re: signedZero(false), im: infinite(a.im.v.isNeg()), key: atom(`Iatan:${m.arg.id}:${poles.length}`) });
      }
      if (pole) return poles;
    }
    if (m.fn === "asin" || m.fn === "acos" || m.fn === "atanh" || m.fn === "acosh") {
      const negZero = (b: Ball) => b.im.exact && b.im.v.isZero() && b.im.v.isNeg();
      const stamp = cutImagOf(m.arg);
      if (stamp === 0 && args.some((a) => isExactZero(a.im) && (m.fn === "acosh" ? a.re.v.lte(1) : a.re.v.abs().gte(1)))) fail("cut-sign");
      if (stamp === -1) {
        args = args.map((b) => (isExactZero(b.im) ? { ...b, im: NEG_ZERO } : b));
      } else if (stamp === 1 || realPositiveZero(m.arg, args)) {
        const upper = args.filter((b) => !negZero(b));
        if (upper.length > 0 && upper.length < args.length) args = upper;
      }
    }
    const out: Ball[] = [];
    for (const a of args) {
      const ans = encloseInv(m.fn, a.re.v, a.im.v, a.re.r, a.im.r, a.re.exact, a.im.exact, P, pi);
      if (ans.kind === "refuse") return "refuse";
      if (ans.kind === "fallback") return null;
      // The key names the function as well as the argument: acos(z) and acosh(z) share an
      // argument node, and one key for both made acos(−i) − acosh(−i) an exact 0.
      for (const b of ans.balls) out.push({ re: fromInv(b.re), im: fromInv(b.im), key: atom(`I${m.fn}:${m.arg.id}:${out.length}`) });
    }
    if (out.length === 0 || out.length > MAX_BRANCHES) return null;
    return out;
  };
  /** The RPN word of each small pure subtree, for the recognized words above. */
  const words = new Map<Node, string>();
  let out: Ball[] | undefined;
  // A ball read from the inside of an abs word is ±z. Taint follows it. The
  // root's own direct reading is the modulus and is not tainted.
  const absTainted = new WeakSet<Node>();
  /** A direct rule looked at this node and left it on the ordinary gates. */
  const directFell = new WeakSet<Node>();
  const isOneNode = (node: Node): boolean => node.type === "one" || provenInteger(node) === BigInt(1);
  const tanhArgOf = (node: Node): Node | null => {
    for (const m of meaningsOf(node)) if (m.fn === "tanh" && m.arg !== node) return m.arg;
    return null;
  };
  /** (1+u)^v or (1−u)^v, from the base's onePlus / oneMinus note or its recorded sum. */
  const log1pOf = (n: Node): { u: Node; v: Node; neg: boolean } | null => {
    if (isSeriesShortcut(n) || internal.has(n)) return null;
    for (const m of meaningsOf(n)) {
      if (m.fn !== "pow" || !m.y || m.arg === n || m.y === n) continue;
      const base = m.arg;
      const built = factsOf(base).builtFrom;
      if (built?.onePlus && built.onePlus !== n && built.onePlus !== base) return { u: built.onePlus, v: m.y, neg: false };
      if (built?.oneMinus && built.oneMinus !== n && built.oneMinus !== base) return { u: built.oneMinus, v: m.y, neg: true };
      const sum = sumOperandsOf(base);
      if (sum && sum.left !== n && sum.right !== n) {
        if (isOneNode(sum.left) && sum.right !== base) return { u: sum.right, v: m.y, neg: false };
        if (isOneNode(sum.right) && sum.left !== base) return { u: sum.left, v: m.y, neg: false };
      }
      const sub = subOperandsOf(base);
      if (sub && isOneNode(sub.left) && sub.right !== n && sub.right !== base) return { u: sub.right, v: m.y, neg: true };
    }
    return null;
  };
  /** sub(1, tanh t) or add(1, tanh t). The identity is applied only once t's ball is known. */
  const tanhPairOf = (n: Node): { t: Node; kind: "sub" | "add" } | null => {
    if (isSeriesShortcut(n) || internal.has(n)) return null;
    const sub = subOperandsOf(n);
    if (sub && isOneNode(sub.left) && sub.right !== n) {
      const t = tanhArgOf(sub.right);
      if (t && t !== n) return { t, kind: "sub" };
    }
    const sum = sumOperandsOf(n);
    if (sum && sum.left !== n && sum.right !== n) {
      const other = isOneNode(sum.left) ? sum.right : isOneNode(sum.right) ? sum.left : null;
      const t = other ? tanhArgOf(other) : null;
      if (t && t !== n) return { t, kind: "add" };
    }
    return null;
  };
  const realPos0 = (b: Ball): boolean => isExactZero(b.im) && !b.im.v.isNeg() && b.re.v.isFinite() && b.re.r.isFinite();
  const diskFrom = (b: Ball, neg: boolean): LogDisk => {
    const im0 = isExactZero(b.im);
    return {
      re: neg ? b.re.v.neg() : b.re.v,
      im: im0 ? new B(0) : neg ? b.im.v.neg() : b.im.v,
      reR: b.re.r,
      imR: im0 ? zeroU : b.im.r,
    };
  };
  /**
   * v·ln(1+u) by the Taylor disk, then the ordinary exp ball.
   * An exact 0 summand stays on the 1^v gates. A tiny u the gates would add
   * away, and whose series cannot be closed, is a refusal rather than 1.
   */
  const finishLog1p = (n: Node): "put" | "fall" | "fail" => {
    const ops = log1pOf(n);
    if (!ops) return "fall";
    const ub = memo.get(ops.u);
    const vb = memo.get(ops.v);
    if (!ub || !vb || ub.length !== 1 || vb.length !== 1 || !ub[0] || !vb[0] || !finiteBall(ub[0]) || !finiteBall(vb[0])) {
      const lost =
        !!ub &&
        ub.length > 0 &&
        ub.every((b) => up(b.re.v).add(b.re.r).add(up(b.im.v)).add(b.im.r).lte(new DU(10).pow(1 - P)));
      const nonzero = !!ub && ub.some((b) => !(isExactZero(b.re) && isExactZero(b.im) && b.re.r.isZero() && b.im.r.isZero()));
      return lost && nonzero ? "fail" : "fall";
    }
    const got = log1pPowT(diskFrom(ub[0], ops.neg), diskFrom(vb[0], false), P);
    if (got.kind === "skip") return "fall";
    if (got.kind === "refuse") return "fail";
    const tBall: Ball = {
      re: { v: new B(got.re), r: new DU(got.reR), exact: false },
      im: got.real ? ZERO : { v: new B(got.im), r: new DU(got.imR), exact: false },
    };
    try {
      const exp = expBalls(tBall);
      if (exp.length === 0 || exp.length > MAX_BRANCHES || !exp.every(finiteBall)) return "fail";
      put(
        n,
        got.real ? exp.map((b) => ({ re: { v: b.re.v, r: b.re.r, exact: false }, im: ZERO })) : exp,
      );
    } catch (err) {
      if (err instanceof BallFail) return "fail";
      throw err;
    }
    return "put";
  };
  /**
   * 1 − tanh(t) = 2q/(1+q) for real t > 0, q = exp(−2t), and the mirror
   * 1 + tanh(t) for t < 0. The whole ball has to lie in (100, 1.036×10^16)
   * or (−1.036×10^16, −100): closer to 0 the gates are already right, and past
   * the limit q underflows, which must stay a refusal rather than 0.
   */
  const finishTanh = (n: Node): "put" | "fall" | "fail" => {
    const pair = tanhPairOf(n);
    if (!pair) return "fall";
    const bs = memo.get(pair.t);
    if (!bs || bs.length === 0 || bs.length > MAX_BRANCHES || !bs.every(finiteBall)) return "fall";
    if (!bs.every(realPos0)) return bs.some((b) => up(b.re.v).gt(100)) ? "fail" : "fall";
    const outs: Ball[] = [];
    try {
      for (const b of bs) {
        const low = new DD(b.re.v).sub(new DU(b.re.r));
        const high = new DU(b.re.v).add(new DU(b.re.r));
        if (!up(b.re.v).add(b.re.r).lt("1.036e16")) return "fail";
        if (!(pair.kind === "sub" ? low.gt(100) : high.lt(-100))) return "fall";
        const arg = mulBall(leaf(pair.kind === "sub" ? -2 : 2, 0), b);
        for (const q of expBalls(arg)) {
          const quot = divBall(mulBall(leaf(2, 0), q), addBall(leaf(1, 0), q));
          if (!quot || !finiteBall(quot)) return "fail";
          outs.push({ re: { v: quot.re.v, r: quot.re.r, exact: false }, im: ZERO });
          if (outs.length > MAX_BRANCHES) return "fail";
        }
      }
    } catch (err) {
      if (err instanceof BallFail) return "fail";
      throw err;
    }
    if (outs.length === 0) return "fail";
    put(n, outs);
    return "put";
  };
  /** tanh of a proved real |t| > 100. Its gates round to ±1; that is not a value. */
  const largeRealTanh = (n: Node): boolean => {
    for (const m of meaningsOf(n)) {
      if (m.fn !== "tanh" || m.arg === n) continue;
      const bs = memo.get(m.arg);
      if (!bs || bs.length === 0 || !bs.every(finiteBall)) continue;
      // Either sign of an exact zero imag is real. The gate walk duplicates the
      // argument as +0 and −0; refusing only the +0 copy let the −0 copy print ±1.
      const realEither = (b: Ball): boolean => b.im.exact && b.im.v.isZero() && b.re.v.isFinite();
      if (bs.some((b) => realEither(b) && new DD(b.re.v).abs().sub(new DU(b.re.r)).gt(100))) return true;
    }
    return false;
  };
  // Hoisted helpers used inside walk() — avoids per-node closure allocation.
  const settleOp = (owner: Node, node: Node | undefined, bs: Ball[] | undefined): [Ball[] | undefined, boolean] => {
    if (!node || !bs || internal.has(owner) || !unsettledZero(bs) || certSign(node) !== 1) return [bs, false];
    settled.add(node);
    return [[zeroBall(ZERO, ZERO)], true];
  };
  const realTimesZero = (a: Ball[] | undefined, b: Ball[] | undefined): boolean =>
    !!a && !!b && a.length > 0 && b.length > 0 && b.every(zeroVector) &&
    a.every((c) => c.im.v.abs().lte(c.im.r) && c.re.v.isFinite() && c.re.r.isFinite() && c.re.v.abs().gt(c.re.r));
  const operandInfinite = (bs: Ball[] | undefined): boolean => !!bs?.some(nonFiniteBall);
  const imagInfinite = (bs: Ball[] | undefined): boolean => !!bs?.some((b) => !b.im.v.isFinite() || !b.im.r.isFinite());
  const signlessZero = (node: Node | undefined, bs: Ball[] | undefined): boolean =>
    !!node &&
    !!bs &&
    bs.length > 0 &&
    bs.every(zeroVector) &&
    (bs.some(negZeroPart) || certSign(node) === -1 || imagZero.has(node));
  const typedZero = (bs: Ball[] | undefined): boolean =>
    !!bs && bs.some((b) => b.sure === true && (b.kind === "real" ? isExactZero(b.re) : b.kind === "imag" ? isExactZero(b.im) : false));
  let steps = 0;
  /** Walk `start` into memo. A result means the walk gave up. */

  function walk(start: Node): BallEncloseResult | undefined {
    const stack: { n: Node; seen: boolean; args?: boolean; invArgs?: boolean; scaled?: boolean; direct?: "log1p" | "tanh"; off?: boolean }[] = [{ n: start, seen: false }];
    // ln(−∞) − 2πi is +∞ − πi. The sub word's gates rebuild the infinity and lose the
    // angle (inf-sign). An exact infinity minus a finite value is componentwise.
    const offAxisSub = (n: Node, pushed: boolean): boolean => {
      if (n.type !== "eml") return false;
      const sub = subOperandsOf(n);
      // A naive subtraction is ln(x)−ln(y). Its gates rebuild a real infinity and
      // copy the imaginary part with the wrong sign: 1−(−∞+πi) printed +∞+πi.
      // One exact infinity and one finite value is still the componentwise difference.
      if (!sub || sub.left === n || sub.right === n) return false;
      const left = memo.get(sub.left);
      const right = memo.get(sub.right);
      if (!left || !right) {
        if (pushed) return false;
        stack.push({ n, seen: false, off: true });
        stack.push({ n: sub.right, seen: false });
        stack.push({ n: sub.left, seen: false });
        return true;
      }
      if (left.length !== 1 || right.length !== 1 || !left[0] || !right[0]) return false;
      const a = left[0];
      const b = right[0];
      const infSide = (b0: Ball) => (isInf(b0.re) && b0.re.exact) || (isInf(b0.im) && b0.im.exact);
      if (infSide(a) === infSide(b)) return false;
      if (!(infSide(a) ? finiteBall(b) : finiteBall(a))) return false;
      try {
        put(n, [subBall(a, b)]);
      } catch (err) {
        if (err instanceof BallFail) return false;
        throw err;
      }
      return true;
    };
    while (stack.length) {
      const frame = stack.pop();
      if (!frame) break;
      const n = frame.n;
      if (memo.has(n)) continue;
      if (!directFell.has(n)) {
        const kind = frame.direct ?? (log1pOf(n) ? "log1p" : tanhPairOf(n) ? "tanh" : null);
        if (kind && !frame.direct) {
          const ops = kind === "log1p" ? log1pOf(n) : null;
          const pair = kind === "tanh" ? tanhPairOf(n) : null;
          const need = ops ? [ops.u, ops.v] : pair ? [pair.t] : [];
          const pendingDirect = need.filter((c) => c !== n && !memo.has(c));
          if (pendingDirect.length) {
            stack.push({ n, seen: false, direct: kind });
            for (const c of pendingDirect) stack.push({ n: c, seen: false });
            continue;
          }
        }
        if (kind) {
          const done = kind === "log1p" ? finishLog1p(n) : finishTanh(n);
          if (done === "fail") fail(kind === "tanh" ? "structural:exact-unsure" : "fail");
          if (done === "put") continue;
          directFell.add(n);
        }
      }
      // An inverse-trig template is decided directly from its marked argument without
      // walking its gates (or library meanings that are not on the wire), so check it
      // before pulling other meanings.
      const invs = traceCut ? [] : invMeaningsOf(n);
      if (invs.length) {
        const invPending = invs.filter((m) => m.arg !== n && !memo.has(m.arg));
        if (invPending.length) {
          if (frame.invArgs) return { ok: false, reason: "missingChild" };
          stack.push({ n, seen: frame.seen, args: frame.args, invArgs: true });
          for (const m of invPending) stack.push({ n: m.arg, seen: false });
          continue;
        }
        const templ = invOf(invs[0] as InvMeaning);
        // atanh and acosh refuse Im exactly −0 on a cut and fall through to the
        // gate walk. asin and acos certify that sign (Annex G). The walk is the
        // round-10 enclosure, which had no wrong certificate.
        if (Array.isArray(templ)) {
          put(n, templ);
          continue;
        }
      }
      // A series meaning's argument is not always under the circuit: evaluate it first.
      // A library meaning (facts.ts noteMeaning) is the same kind of fact, keyed by this
      // node's structural id. Its arg is evaluated first so a later image rule can read
      // the arg's balls in put. No image rule runs yet: the lookup does not change a ball.
      // A marked integer or a beside-sum is decided without its gates, so pulling the arg
      // would walk a subtree that shortcut skips.
      const pending: Node[] = [];
      for (const m of seriesMeaningsOf(n)) if (m.arg !== n && !memo.has(m.arg)) pending.push(m.arg);
      if (!isMarkedExactInt(n) && !(n.type === "eml" && besideSumOf(n))) {
        for (const m of meaningsOf(n)) {
          if (m.arg !== n && !memo.has(m.arg)) pending.push(m.arg);
          if (m.y && m.y !== n && !memo.has(m.y)) pending.push(m.y);
        }
      }
      // A carried huge integer is not under the gates of a sum built on it: its leaf ball is
      // what the sum is checked against in put.
      if (carriedLogs.size > 0 && n.type === "eml") {
        for (const op of [sumOperandsOf(n), subOperandsOf(n)]) {
          if (!op) continue;
          for (const o of [op.left, op.right]) if (o !== n && isMarkedExactInt(o) && !memo.has(o)) pending.push(o);
        }
      }
      if (pending.length) {
        if (frame.args) return { ok: false, reason: "missingChild" };
        stack.push({ n, seen: frame.seen, args: true, invArgs: frame.invArgs });
        for (const arg of pending) stack.push({ n: arg, seen: false });
        continue;
      }
      if (largeRealTanh(n)) fail("structural:exact-unsure");
      if (++steps > maxNodes * 2) return { ok: false, reason: "maxNodes" };
      // Running out of time is not "the enclosure could not confirm": a caller that
      // reads ok: false as a refusal would turn a timeout into "could not verify",
      // and the answer would depend on the clock (fuzz seed 74).
      if ((steps & 63) === 0 && deadline && performance.now() > deadline) {
        throw new EmlLimitError("Exact evaluation timed out.");
      }
      // A marked exact integer: the gates (or `int:` leaf) under it only carry it.
      const big = isMarkedExactInt(n) ? provenInteger(n) : undefined;
      const beside = n.type === "eml" ? besideSumOf(n) : undefined;
      // A power-of-ten lift (lowering's scaledTiny / scaledTinySub). The gates are
      // (a·10^k ± b·10^k)/10^k, and a −0 factor makes that walk log −0 and overflow.
      // The node's value is the recorded sum or difference. The operands sit outside
      // the shell, the same way a beside-sum's small term does.
      const twoScaled = isTwoScaled(n);
    if (twoScaled && !carryZero) signedDiff = true;
    const scaled = carryZero && twoScaled ? (sumOperandsOf(n) ?? subOperandsOf(n)) : undefined;
      if (big !== undefined) put(n, [leaf(big.toString(), 0)]);
      else if (scaled) {
        const left = memo.get(scaled.left);
        const right = memo.get(scaled.right);
        if (!left || !right) {
          if (frame.scaled) return { ok: false, reason: "missingChild" };
          stack.push({ n, seen: frame.seen, scaled: true });
          stack.push({ n: scaled.right, seen: false });
          stack.push({ n: scaled.left, seen: false });
          continue;
        }
        const adding = sumOperandsOf(n) !== undefined;
        // addBall and subBall need finite operands. An infinite one is refused,
        // not handed to the rotation, which certifies the wrong sign.
        if (left.some(nonFiniteBall) || right.some(nonFiniteBall)) fail("nonfinite");
        const out2: Ball[] = [];
        for (const x of left) for (const y of right) out2.push(adding ? addBall(x, y) : subBall(x, y));
        if (out2.length === 0 || out2.length > MAX_BRANCHES) fail();
        put(n, out2);
      }
      else if (n.type === "eml" && offAxisSub(n, frame.off === true)) {
        /* The difference was stored, or its operands were pushed. */
      }
      else if (beside) {
        // A huge integer kept beside a small term: the gates hold only the integer.
        const h = memo.get(beside.huge);
        const w = memo.get(beside.other);
        if (!h || !w) {
          if (frame.seen) return { ok: false, reason: "missingChild" };
          stack.push({ n, seen: true });
          stack.push({ n: beside.other, seen: false });
          stack.push({ n: beside.huge, seen: false });
          continue;
        }
        const out2: Ball[] = [];
        for (const x of h) for (const y of w) out2.push(beside.op === "add" ? addBall(x, y) : subBall(x, y));
        if (out2.length > MAX_BRANCHES) fail();
        put(n, out2);
      }
      else if (n.type === "one") {
        put(n, [leaf(1, 0)]);
        signExact.add(n);
        words.set(n, "1");
      }
      else if (n.type === "input") {
        if (n.label.startsWith("beside:") || n.label.startsWith("unverified")) fail("structural:beside");
        const { re: ire, im: iim } = n.value;
        // The literal inf is the exact real point +∞ (or −∞) with an exact zero imaginary part (rule 7).
        // A finite imaginary part, or an imaginary infinity, keeps its sign (Annex G clog/csqrt).
        if (!Number.isNaN(ire) && !Number.isFinite(ire) && Number.isFinite(iim)) {
          const im = iim === 0 ? signedZero(Object.is(iim, -0)) : leafComp(iim);
          put(n, [{ re: infinite(ire < 0), im, key: atom(`Linf${ire < 0 ? "-" : "+"}${Object.is(iim, -0) ? "m" : ""}`) }]);
        } else if (Number.isFinite(ire) && !Number.isNaN(iim) && !Number.isFinite(iim)) {
          const re = ire === 0 ? signedZero(Object.is(ire, -0)) : leafComp(ire);
          put(n, [{ re, im: infinite(iim < 0), key: atom(`Lim${iim < 0 ? "-" : "+"}`) }]);
        } else if (!Number.isNaN(ire) && !Number.isFinite(ire) && !Number.isNaN(iim) && !Number.isFinite(iim)) {
          put(n, [{ re: infinite(ire < 0), im: infinite(iim < 0), key: atom(`Lboth${ire < 0 ? "-" : "+"}${iim < 0 ? "-" : "+"}`) }]);
        } else if (!Number.isFinite(ire) || !Number.isFinite(iim)) fail("structural:placeholder");
        else {
          put(n, [leaf(ire, iim)]);
          signExact.add(n);
        }
      }
      else if (n.type === "var") {
        const v = env[n.name];
        if (!v) return { ok: false, reason: "missingVar" };
        // (−0).toString() is "0", so a bound −0 was read as +0 and ln(−0) lost +iπ.
        const part = (p: Decimal | number): Decimal.Value => {
          if (typeof p === "number") return Object.is(p, -0) ? -0 : p;
          return p.isZero() && p.isNeg() ? -0 : p;
        };
        put(n, [leaf(part(v.re), part(v.im))]);
        signExact.add(n);
      } else if (!frame.seen) {
        stack.push({ n, seen: true });
        // A recognized word needs only its operands; its own gates are not walked.
        const matched = useWords ? matchOp(n) : null;
        // A template that binds its hole inside an abs word reads ±z. An interior
        // one can still be a real operation of the modulus, so its children are
        // walked. The root cannot: its gates would certify the value inside the
        // abs word, and that certificate is the one that would be printed.
        const pierced = matched && matched.op !== "abs" && (holeInAbs(n, matched.x) || (matched.y !== undefined && holeInAbs(n, matched.y)));
        if (pierced && n === root) fail("abs");
        const op = pierced ? null : matched;
        // The abs word's outer negation is also a plain subtraction. The axis rule
        // on it reads the ±z inside, so abs(∞i) printed ∞i. The abs word, a pierced
        // match, and a subtraction whose operand sits inside an abs word all skip it.
        const rotMatch = useWords && !pierced && matched?.op !== "abs" && !isAbsShape(n) ? plainSubOf(n) : null;
        const rot = rotMatch && !holeInAbs(n, rotMatch.a) && !holeInAbs(n, rotMatch.b) ? rotMatch : null;
        if (rot) {
          rots.set(n, rot);
          if (op) ops.set(n, op);
          stack.push({ n: rot.b, seen: false });
          stack.push({ n: rot.a, seen: false });
        } else if (op) {
          ops.set(n, op);
          if (op.y) stack.push({ n: op.y, seen: false });
          stack.push({ n: op.x, seen: false });
        } else {
          stack.push({ n: n.b, seen: false });
          stack.push({ n: n.a, seen: false });
        }
      } else if (rots.has(n) && !rotFallback.has(n)) {
        const rot = rots.get(n) as { a: Node; b: Node; viaExp: boolean };
        const as = memo.get(rot.a);
        const bs = memo.get(rot.b);
        const direct = as && bs ? axisMinusReal(rot, as, bs) : null;
        if (direct && direct.length > 0 && direct.length <= MAX_BRANCHES) {
          // An operand built from the inside of an abs word is ±z; the result is too.
          if (absTainted.has(rot.a) || absTainted.has(rot.b)) absTainted.add(n);
          put(n, direct);
        } else {
          rotFallback.add(n);
          const op = ops.get(n);
          stack.push({ n, seen: true });
          if (op) {
            if (op.y && !memo.has(op.y)) stack.push({ n: op.y, seen: false });
            if (!memo.has(op.x)) stack.push({ n: op.x, seen: false });
          } else {
            stack.push({ n: n.b, seen: false });
            stack.push({ n: n.a, seen: false });
          }
        }
      } else if (ops.has(n) && !opFallback.has(n)) {
        const op = ops.get(n) as { op: string; x: Node; y?: Node };
        const xsRaw = memo.get(op.x);
        const ysRaw = op.y ? memo.get(op.y) : undefined;
        // A proved +0 operand keeps its unsettled multi-sign zero in memo for raw EML
        // templates, and is settled to +0 only when an OP_WORDS operation consumes it.
        const [xs, settledX] = settleOp(n, op.x, xsRaw);
        const [ys, settledY] = settleOp(n, op.y, ysRaw);
        if (settledX || settledY) fromSettled.add(n);
        const operandsSigned = signedOperand(op.x) && (!op.y || signedOperand(op.y));
        const ix = xs ? posIntOf(op.x, xs) : null;
        const iy = op.y && ys ? posIntOf(op.y, ys) : null;
        // A div, inv or sqrt of an imaginary zero is not the real +0's reciprocal or root.
        const readsImagZero = (op.op === "div" || op.op === "inv" || op.op === "sqrt") && (imagZero.has(op.x) || (!!op.y && imagZero.has(op.y)));
        if (op.op === "sqrt" && (axis.has(op.x) || (!!op.y && axis.has(op.y)))) cutLater = true;
        const cleanZero = !bad.has(op.x) && !read.has(op.x) && (!op.y || (!bad.has(op.y) && !read.has(op.y)));
        const hasAbs = subtreeHasAbs(op.x) || (op.y !== undefined && subtreeHasAbs(op.y));
        opInternal = internal.has(n);
        // A loaded word is evaluated after the build isolate ends, so the i program
        // no longer carries its imaginary-unit fact. The shape is still WORD_I.
        // 0 − (−i) is a different circuit and stays C(NaN, +∞).
        let numBalls = xs;
        if (op.op === "div" && xs && xs.some((b) => b.kind !== "imag")) {
          // i, −i, and −(−i). Dividing one by a real zero is ±∞i. 0−(−i) is a
          // longer circuit and stays C(NaN, ±∞).
          const sid = nodeSid(op.x);
          if (sid !== 0 && IMAG_UNIT_SIDS.has(sid)) numBalls = xs.map((b) => (b.kind === "imag" ? b : { ...b, kind: "imag" }));
        }
        let direct = numBalls && (!op.y || ys) && !readsImagZero ? directOp(op.op, numBalls, ys, n === root, ix, iy, cleanZero, operandsSigned, hasAbs) : null;
        opInternal = false;
        if (laneOn && !underAbs.has(n) && (!direct || direct.length === 0 || direct.length > MAX_BRANCHES)) {
          const g = circuitGaussian(n, laneMemo);
          if (g && !gaussianBothZero(g)) direct = [laneBall(g)];
        }
        if (direct && cutImagOf(n) === 1) {
          const posIm = direct.filter((b) => !(isExactZero(b.im) && b.im.v.isNeg()));
          if (posIm.length > 0) direct = posIm;
        }
        // 0 times a real whose imaginary 0 is unsigned, unless one signed product was
        // kept: the product's real 0 has either sign (−2·0 is −0 for −2 + 0i, +0 for
        // −2 − 0i). A later infinity reads it, and the gates keep one sign: a loaded
        // (x·y)^(−1) at (−2, 0) printed ∞ for −∞.
        if (op.op === "mul" && !(direct && direct.length === 1) && (realTimesZero(xs, ys) || realTimesZero(ys, xs))) zeroProducts.add(n);
        if (direct && direct.length > 0 && direct.length <= MAX_BRANCHES) {
          if (absTainted.has(op.x) || (op.y !== undefined && absTainted.has(op.y))) absTainted.add(n);
          // 0 times a finite value whose imaginary part is −0. The screen would
          // print that as +0, and so would the sign collapse. Refuse only if the
          // root reads the sign. 2^(0·z) is 1 and stands.
          if (op.op === "mul" && !(direct.length === 1 && direct[0]?.sure) && xs && ys && xs.length === 1 && ys.length === 1 && xs[0] && ys[0] && finiteBall(xs[0]) && finiteBall(ys[0])) {
            const hidden = mulBall(xs[0], ys[0]);
            if (isExactZero(hidden.re) && isExactZero(hidden.im) && hidden.im.v.isNeg()) signRead.add(n);
          }
          // The one ball keeps true signs: a finite value with no zero part, or the
          // product of two finite signed operands (sign(0·a) is decided above).
          const one = direct.length === 1 ? direct[0] : undefined;
          if (operandsSigned && one && finiteBall(one)) {
            const finiteOperands = !!xs && xs.every(finiteBall) && (!ys || ys.every(finiteBall));
            if (!isExactZero(one.re) && !isExactZero(one.im)) signExact.add(n);
            else if (op.op === "mul" && finiteOperands) signExact.add(n);
          }
          const keyed = direct.length === 1 && direct[0] && direct[0].key === undefined ? [{ ...(direct[0] as Ball), key: atom(`D${n.id}`) }] : direct;
          put(n, keyed);
        } else {
          if (settledX && xs) memo.set(op.x, xs);
          if (settledY && op.y && ys) memo.set(op.y, ys);
          // The gates of a word that has an abs operand are ±z, not |z|. A direct
          // reading already failed, so walking those gates would certify the wrong value.
          if (op.op !== "abs" && hasAbs) fail("abs");
          const imag = imaginaryReciprocal(op.op, op.x, op.y, xs, ys);
          if (imag) {
            sawLn0 = true;
            imagRecip.add(n);
            put(n, [{ ...imag, key: atom(`I${n.id}`) }]);
            continue;
          }
          // The signed enclosure's add and sub lemmas need finite operands. An
          // infinite operand must not reach this word's rotation gates: they
          // certify the wrong sign (ln(0) + a tiny prints +∞).
          if ((op.op === "add" || op.op === "sub") && (operandInfinite(xs) || operandInfinite(ys))) {
            if (carryZero) fail("nonfinite");
            else signedDiff = true;
          }
          // An arithmetic word the limits above did not decide, on an infinite operand.
          // Its gates rebuild the direction from ln and exp and can turn it: a loaded
          // −(−∞i) read −∞, and (−∞i)/(1 + i) read ∞ − ∞i. An infinite root built on
          // one is not decided (inf-sign below; ball-report.ts reads it as final).
          // The negation word is matched as mul, by a constant operand that is itself
          // infinite, so only its x is read.
          const negWord = matchNamed(n, "neg");
          const infiniteIn = negWord ? operandInfinite(memo.get(negWord.x)) : operandInfinite(xs) || operandInfinite(ys);
          if (ARITH_WORDS.has(op.op) && infiniteIn && !internal.has(n)) infGate.add(n);
          // A product with an infinity the limit above did not decide. The gates take
          // ln of it and keep only the magnitude's real direction: (x/0)·1 at x = i
          // printed ∞ for ∞i. At the root that product is the printed value. Below
          // it, an infinite imaginary part is what the gates lose; ln(0)·(−1) in a
          // power's gates has a finite one and its exp reads back right.
          if (
            (op.op === "mul" || op.op === "twoMul" || op.op === "mulTwo") &&
            (n === root ? operandInfinite(xs) || operandInfinite(ys) : imagInfinite(xs) || imagInfinite(ys) || (!negWord && (!!xs?.some(offAxisRealInf) || !!ys?.some(offAxisRealInf))))
          ) {
            fail("infinite-product");
          }
          // div, inv and sqrt are proved only up to the sign of a zero. The gate
          // walk subtracts ln of that zero from an exponential and rebuilds it as
          // +0: ln drops the branch once the value is +∞, and exp(−∞) is +0.
          // The gates compute with +0. That is right only for a zero that is +0: a −0,
          // a mix, or a +0 proved to be −0 is marked. A +0 not proved either way is
          // read as the circuit's own +0, as before.
          if ((op.op === "div" || op.op === "inv" || op.op === "sqrt") && (signlessZero(op.x, xs) || signlessZero(op.y, ys))) signRead.add(n);
          // 0 times a finite value whose imaginary part is −0. The screen would
          // print that as +0. The gates rebuild the same +0, so refuse when the
          // root reads the sign and let a finite non-zero (2^(0·z) = 1) stand.
          if (op.op === "mul" && xs && ys && xs.length === 1 && ys.length === 1 && xs[0] && ys[0] && finiteBall(xs[0]) && finiteBall(ys[0])) {
            const prod = mulBall(xs[0], ys[0]);
            if (isExactZero(prod.re) && isExactZero(prod.im) && prod.im.v.isNeg()) signRead.add(n);
          }
          // A G.5-typed zero (one candidate, sign certain) is read promoted by the gates:
          // 1/(i·0) walks as 1/(0+0i), a real ∞. Any word that walks one reads its type.
          if (typedZero(xs) || typedZero(ys)) signRead.add(n);
          // Not decidable directly: walk the word's own gates.
          opFallback.add(n);
          const body: Node[] = [n.a, n.b];
          while (body.length > 0) {
            const m = body.pop() as Node;
            if (m === op.x || m === op.y || m.type !== "eml" || internal.has(m)) continue;
            internal.add(m);
            body.push(m.a, m.b);
          }
          stack.push({ n, seen: true });
          stack.push({ n: n.b, seen: false });
          stack.push({ n: n.a, seen: false });
        }
      } else {
        const a = memo.get(n.a);
        const b = memo.get(n.b);
        if (!a || !b) return { ok: false, reason: "missingChild" };
        const wa = words.get(n.a);
        const wb = words.get(n.b);
        const word = wa !== undefined && wb !== undefined && wa.length + wb.length + 1 <= WORD_MAX ? wa + wb + "E" : undefined;
        if (word !== undefined) words.set(n, word);
        const known = word === WORD_I ? { ...leaf(0, 1), kind: "imag" as const, sure: true } : word === WORD_PI ? { re: fromQ(QONE), im: ZERO, key: atom("Areal:1/1") } : word === WORD_IPI ? { re: ZERO, im: fromQ(QONE), key: atom("Aimag:1/1") } : word === WORD_HALF ? leaf("0.5", 0) : null;
        if (known) {
          put(n, [known]);
          continue;
        }
        if (useWords && (underAbs.has(n.a) || underAbs.has(n.b) || absTainted.has(n.a) || absTainted.has(n.b))) absTainted.add(n);
        if (laneOn && !underAbs.has(n) && !internal.has(n) && !opFallback.has(n)) {
          const g = circuitGaussian(n, laneMemo);
          if (g && !gaussianBothZero(g)) {
            put(n, [laneBall(g)]);
            continue;
          }
        }
        const res = gate(a, b);
        if (!internal.has(n) && axis.has(n.b)) cutLater = true;
        // x^(−1) is not an operation word. Its gates read an imaginary zero as
        // real +0 and certify a real ∞. The base is already in memo.
        if (useWords) {
          const pow = matchPowMinusOne(n);
          if (pow) {
            const imag = imaginaryReciprocal("pow", pow.x, pow.y, memo.get(pow.x), memo.get(pow.y));
            if (imag) {
              sawLn0 = true;
              imagRecip.add(n);
              put(n, [{ ...imag, key: atom(`I${n.id}`) }]);
              continue;
            }
            if (imagZero.has(pow.x)) signRead.add(n);
          }
        }
        if (res.length === 1 && res[0] && res[0].key === undefined && res[0].re.v.isFinite() && res[0].im.v.isFinite()) {
          res[0] = { ...res[0], key: atom(`D${n.id}`) };
        }
        put(n, res);
      }
    }
    return undefined;
  }
  /**
   * The gates alone can leave −0 where a real argument has +0: π/(−1) is exp(ln π − iπ), and
   * arccos of it then read the far side of its cut. A function on such an argument keeps its gate
   * value only when the parser stamped the argument, or the operation words read the same value.
   */
  function gatesReadUnprovedZero(): boolean {
    const near = (x: Comp, y: Comp): boolean =>
      x.v.isFinite() && y.v.isFinite()
        ? x.v.minus(y.v).abs().lte(x.v.abs().plus(y.v.abs()).times("1e-30").plus(x.r.toString()).plus(y.r.toString()))
        : x.v.toString() === y.v.toString();
    for (const [n, balls] of memo) {
      if (!balls) continue;
      for (const m of [...invMeaningsOf(n), ...meaningsOf(n)]) {
        if (m.arg === n || cutImagOf(m.arg) !== null) continue;
        const onCut =
          m.fn === "asin" || m.fn === "acos" || m.fn === "atanh" ? (re: Decimal) => re.abs().gt(1)
          : m.fn === "acosh" ? (re: Decimal) => re.lt(1)
          : null;
        if (!onCut) continue;
        const below = (b: Ball) => isExactZero(b.im) && b.im.v.isNeg() && b.re.v.isFinite() && onCut(b.re.v);
        if (!memo.get(m.arg)?.some(below)) continue;
        const words = engineEnclose(n, env, precision, { maxNodes: budget.maxNodes, deadline: budget.deadline, words: true });
        if (!words.ok || !balls.every((g) => words.balls.some((w) => near(g.re, w.re) && near(g.im, w.im)))) return true;
      }
    }
    return false;
  }
  const signedTag = (): { signedDiff?: boolean } => (useWords && !carryZero ? { signedDiff } : {});
  try {
    if (budget.keyProbe) {
      const part = (center: string, radius: string): Comp => ({ v: new B(center), r: new DU(radius), exact: false });
      const planted = (spec: KeyProbeBall): Ball => ({
        re: part(spec.re[0], spec.re[1]),
        im: part(spec.im[0], spec.im[1]),
        key: atom("Kshared"),
      });
      const left = planted(budget.keyProbe.a);
      const right = planted(budget.keyProbe.b);
      if (budget.keyProbe.op === "sub") subBall(left, right);
      else unite(left, right);
      return { ok: true, balls: [], ln0: false };
    }
    if (useWords) {
      subtreeHasAbs(root);
      rootGaussian = circuitGaussian(root, laneMemo);
      laneOn = rootGaussian !== null && !gaussianBothZero(rootGaussian);
    }
    const gaveUp = walk(root);
    if (gaveUp) return gaveUp;
    if (!useWords && !traceCut && gatesReadUnprovedZero()) fail("zero-sign");
    // The root was built from the inside of an abs word, so it is ±z rather than
    // the modulus. A lone abs word is exempt: its own gates are |x| for a real.
    if (useWords && absTainted.has(root) && !isAbsShape(root)) fail("abs");
    if (lossy.has(root)) fail("carried");
    out = memo.get(root);
  } catch (err) {
    if (err instanceof KeyCheckTripwire) throw err;
    // A pure Gaussian rational whose gates cannot be walked (a cancellation past the
    // working digits) still has an exact value. The gate failure is not that value.
    const laneReady = (q: Rational): boolean => partIsZero(q) || roundGaussianPart(q, P).exact || P >= 480;
    if (err instanceof BallFail && err.message === "fail" && laneOn && rootGaussian && laneReady(rootGaussian.re) && laneReady(rootGaussian.im)) {
      try {
        out = tightenLane(root, [laneBall(rootGaussian)], rootGaussian);
      } catch (err2) {
        if (err2 instanceof BallFail) return { ok: false, reason: err2.message, ...signedTag() };
        throw err2;
      }
    } else if (err instanceof BallFail) {
      if (typeof process !== "undefined" && process.env?.BALL_DEBUG) console.error(err.stack);
      return { ok: false, reason: err.message, ...signedTag() };
    } else if (err instanceof Error && /DecimalError/.test(err.message)) {
      // decimal.js refuses a trig argument past its π table, among others.
      return { ok: false, reason: err.message, ...signedTag() };
    } else throw err;
  }
  if (!out || out.length === 0) return { ok: false, reason: "empty", ...signedTag() };
  // A real zero at the root whose sign is proved along its whole path (certSign) is
  // already that signed zero in memo: noteSign replaced whatever the gates left.
  // Anything else keeps the old rule: a reader of a zero the word does not sign
  // refuses. div/inv/sqrt rebuild it as +0, so an infinity or a zero at the root
  // would be the opposite sign, and a later ln/sqrt/atanh of a cut built from that
  // zero certifies the upper bank (Im=+0). sqrt(10^(−240) + (−0)) stays 10^(−120):
  // that −0 is one sign.
  const zeroOut = out.every((b) => isExactZero(b.re) && isExactZero(b.im));
  const rootSign = zeroOut && useWords ? certSign(root) : null;
  let provedZero = rootSign !== null;
  if (rootSign !== null) {
    out = [zeroBall(rootSign === -1 ? NEG_ZERO : ZERO, ZERO)];
  }
  // A proved real zero times an exact pure imaginary b·i is imaginary in Annex G
  // (G.5.1): (s·0)(b·i) is the imaginary zero with sign s·sign(b), real part +0.
  // Root only: no gate reads this sign.
  const rootMul = zeroOut && useWords && !provedZero ? ops.get(root) : undefined;
  if (rootMul?.op === "mul" && rootMul.y) {
    const imagZeroPart = (zero: Node, imag: Node): -1 | 1 | null => {
      const zs = memo.get(zero);
      const is = memo.get(imag);
      if (!zs || !is || !zs.every((b) => isExactZero(b.re) && isExactZero(b.im))) return null;
      if (read.has(imag) || tainted.has(imag)) return null;
      const s = certSign(zero);
      const t = imagAxisSign(is);
      return s === null || t === null ? null : s === t ? 1 : -1;
    };
    const sign = imagZeroPart(rootMul.x, rootMul.y) ?? imagZeroPart(rootMul.y, rootMul.x);
    // The screen prints an imaginary −0 as 0, so only the +0 is certified.
    if (sign === 1) {
      out = [zeroBall(ZERO, ZERO)];
      provedZero = true;
    }
  }
  const readsZeroSign = out.some(nonFiniteBall) || zeroOut;
  if (mixedInf.has(root)) return { ok: false, reason: "inf-sign" };
  if (belowSumOfInf.has(root) && out.some((b) => b.re.v.isFinite() && b.im.v.isFinite() && (isExactZero(b.re) || isExactZero(b.im)))) return { ok: false, reason: "inf-sign" };
  if (belowLnOfInf.has(root) && out.some((b) => !b.re.v.isFinite() || !b.im.v.isFinite())) return { ok: false, reason: "inf-sign" };
  if (infGate.has(root) && out.some((b) => !b.re.v.isFinite() || !b.im.v.isFinite())) return { ok: false, reason: "inf-sign" };
  if (!provedZero && ((signRead.size > 0 && readsZeroSign) || (read.has(root) && (readsZeroSign || cutLater)))) {
    return { ok: false, reason: "zero-sign" };
  }
  // A product carried with both zero signs (zeroProducts), read by an infinite root.
  // One inside another word's gate walk does not reach the root: that word is decided
  // on its own operands, as x/y with y = 0 is.
  if (zeroProducts.size > 0 && out.some(nonFiniteBall)) {
    // The word's own operands are not its gates: (x·y)^(−1) walks the power's
    // gates, and x·y under them is still the value the power reads.
    const underGates = new Set<Node>();
    for (const f of opFallback) {
      const word = ops.get(f);
      if (f.type !== "eml" || !word) continue;
      const walk: Node[] = [f.a, f.b];
      while (walk.length) {
        const m = walk.pop() as Node;
        if (m === word.x || m === word.y || underGates.has(m)) continue;
        underGates.add(m);
        if (m.type === "eml") walk.push(m.a, m.b);
      }
    }
    for (const z of zeroProducts) if (certSign(z) !== 1 && !underGates.has(z)) return { ok: false, reason: "zero-sign" };
  }
  // An exact 0 at the root that still carries both signs, or that was made from a
  // settled +0 by an operation certSign does not name, and whose sign no path proves,
  // is a sign-unknown zero. The screen would print it as +0, so this walk does not
  // decide it. Unlike zero-sign it is not final: a finer rung or the gate walk may
  // show the value is not 0 at all (except when the circuit contains an abs word,
  // whose raw gates are ±z rather than |z|).
  if (!provedZero && zeroOut && (unsettledZero(out) || fromSettled.has(root))) {
    return { ok: false, reason: useWords && subtreeHasAbs(root) ? "abs-gate" : "zero-unknown" };
  }
  // A part whose ball still contains 0 without being that point: ask for a proof. Only the
  // words walk: the gates of an abs word are ±z, which its meaning does not describe.
  const bounded = (c: Comp) => !c.exact && c.v.isFinite() && c.r.isFinite() && c.v.abs().lte(c.r);
  const wantRe = useWords && out.some((b) => bounded(b.re));
  const wantIm = useWords && out.some((b) => bounded(b.im));
  let zero: { re?: true; im?: true } | undefined;
  if (wantRe || wantIm) {
    const bounds = new Map<Node, NodeBound | null>();
    const boundOf = (n: Node): NodeBound | null => {
      let b = bounds.get(n);
      if (b === undefined) bounds.set(n, (b = nodeBound(n)));
      return b;
    };
    const known = knownParts(root, boundOf, zeroSources);
    const proved = (part: "re" | "im") => known[part]?.size === 0 && out.every((b) => b[part].v.isFinite() && b[part].v.abs().lte(b[part].r));
    const re = wantRe && proved("re");
    const im = wantIm && proved("im");
    if (re || im) zero = { ...(re ? { re: true as const } : {}), ...(im ? { im: true as const } : {}) };
  }
  if (laneOn && rootGaussian && !gaussianBothZero(rootGaussian)) {
    const re0 = partIsZero(rootGaussian.re);
    const im0 = partIsZero(rootGaussian.im);
    const stillBound = (c: Comp) => !c.exact && c.v.isFinite() && c.r.isFinite() && c.v.abs().lte(c.r);
    const re = zero?.re === true || (re0 && !im0 && out.some((b) => stillBound(b.re)));
    const im = zero?.im === true || (im0 && !re0 && out.some((b) => stillBound(b.im)));
    if (re || im) zero = { ...(re ? { re: true as const } : {}), ...(im ? { im: true as const } : {}) };
  }
  for (const b of out) delete b.g;
  return { ok: true, balls: out, ln0: sawLn0, ...(traceCut ? { cutIm: cutOf.get(root) === true } : {}), ...(zero ? { zero } : {}), ...signedTag() };

  /** What the walk's balls prove about a node, or null when it has none or one is not finite. */
  function nodeBound(n: Node): NodeBound | null {
    // A sum's operand is not always under its circuit (exp(ln a) is dropped): walk it now.
    // The root's balls and every sign refusal are already decided.
    if (!memo.has(n)) {
      try {
        walk(n);
      } catch (err) {
        if (!(err instanceof BallFail || err instanceof EmlLimitError || (err instanceof Error && /DecimalError/.test(err.message)))) throw err;
      }
    }
    const balls = memo.get(n);
    if (!balls || balls.length === 0 || !balls.every(finiteBall)) return null;
    // A shortcut node stands for its gates plus a dropped tail. The tail of each series the
    // library shortcuts is real where its argument is, so only "the imaginary part is 0"
    // carries over. The large-argument asin is not such a series.
    const shortcut = isSeriesShortcut(n) || seriesShortcutText(n) !== undefined || seriesErrorExp(n) !== undefined || seriesMeaningsOf(n).length > 0;
    if (shortcut && seriesMeaningsOf(n).some((m) => m.fn === "asinAsym")) return null;
    const part = (cs: Comp[]): PartBound => {
      const first = cs[0] as Comp;
      const point = !shortcut && cs.every((c) => c.exact && c.q === undefined && c.v.eq(first.v)) && Math.abs(first.v.e || 0) < 2000;
      const sign = cs.every((c) => c.v.gt(c.r)) ? 1 : cs.every((c) => c.v.isNeg() && c.v.abs().gt(c.r)) ? -1 : 0;
      const reach = (c: Comp) => up(c.v).add(c.r);
      return {
        exact: point ? (first.v.isZero() ? Q0 : qOfDecimal(first.v)) : null,
        sign,
        mayBeZero: cs.every((c) => c.v.abs().lte(c.r)),
        leOne: cs.every((c) => reach(c).lte(oneU)),
        ltOne: cs.every((c) => reach(c).lt(oneU)),
        gtOne: cs.every((c) => new DD(dn(c.v)).sub(new DU(c.r)).gt(oneD)),
      };
    };
    const out: NodeBound = { re: part(balls.map((b) => b.re)), im: part(balls.map((b) => b.im)) };
    if (shortcut) {
      // The walk's exact 0 imaginary part stays, as the walk's own rule for a real shortcut says.
      if (balls.every((b) => isExactZero(b.im))) out.im.exact = Q0;
      return { ...out, imOnly: true };
    }
    // A recorded integer or multiple of π (facts.ts), which a fold leaves with no gates to read.
    const int = provenInteger(n);
    const angle = factsOf(n).angle;
    if (int !== undefined && out.im.mayBeZero && balls.every((b) => b.re.r.lt("0.5") && !b.re.v.sub(int.toString()).abs().gt(b.re.r))) {
      out.re.exact ??= { n: int, d: B1 };
      out.im.exact ??= Q0;
    }
    if (angle?.unit === "real" && out.im.mayBeZero) out.im.exact ??= Q0;
    if (angle?.unit === "imag" && out.re.mayBeZero) out.re.exact ??= Q0;
    return out;
  }

  /** True statements about a node's value, for knownParts. */
  function zeroSources(n: Node): { src: Source; args: Node[] }[] {
    const list: { src: Source; args: Node[] }[] = [];
    const two = (op: "add" | "sub" | "mul" | "div", a: Node, b: Node) => {
      if (a !== n && b !== n) list.push({ src: { op, a: 0, b: 1 }, args: [a, b] });
    };
    const one = (op: Exclude<Source["op"], "add" | "sub" | "mul" | "div" | "pow">, a: Node) => {
      if (a !== n) list.push({ src: { op, a: 0 }, args: [a] });
    };
    if (n.type !== "eml") return list;
    // The abs word's gates are ±z, so only that |z| is real is said of it.
    const abs = matchNamed(n, "abs");
    if (abs) {
      one("abs", abs.x);
      return list;
    }
    const beside = besideSumOf(n);
    // The gates of a beside-sum hold only the huge operand.
    if (beside) {
      two(beside.op, beside.huge, beside.other);
      return list;
    }
    const sum = sumOperandsOf(n);
    if (sum) two("add", sum.left, sum.right);
    const sub = subOperandsOf(n);
    if (sub) two("sub", sub.left, sub.right);
    const rot = plainSubOf(n);
    if (rot && !rot.viaExp) two("sub", rot.a, rot.b);
    // Rule A1. The divisor, the numerator, and both subtraction operands need a finite ball.
    const turned = ipiRotSubShape(n);
    const arm = turned ? divWordOf(n) : null;
    if (turned && arm && nodeBound(n) && nodeBound(arm.x) && nodeBound(arm.y) && nodeBound(turned.a) && nodeBound(turned.b)) {
      two("sub", turned.a, turned.b);
    }
    // The two shapes of lowering's subtraction that carry no note on a loaded word.
    // k·rot(a/k, b/k), and the short eml(ln a, exp b), which is a − b only while Im b stays inside (−π, π).
    const scale = matchNamed(n, "mul");
    const inner = scale?.y ? plainSubOf(scale.y) : null;
    if (scale && inner && !inner.viaExp) {
      const a = matchNamed(inner.a, "div");
      const b = matchNamed(inner.b, "div");
      if (a && b && a.y === scale.x && b.y === scale.x) two("sub", a.x, b.x);
    }
    const short = matchShape(NAIVE_SUB_TMPL, n);
    if (short?.x && short.y && nodeBound(short.y)?.im.leOne) two("sub", short.x, short.y);
    // The 7-token ln word is ln x wherever x is a positive real, which is all the ln rule claims.
    const log = matchShape(LN_TMPL, n);
    if (log?.x) one("ln", log.x);
    const word = matchNamed(n, "neg") ?? matchOp(n);
    if (word) {
      const { op, x, y } = word;
      if ((op === "add" || op === "sub" || op === "mul" || op === "div") && y) two(op, x, y);
      else if (op === "neg" || op === "sq" || op === "inv" || op === "sqrt") one(op, x);
      else if (op === "mulTwo" || op === "twoMul") one("double", x);
      else if (op === "divTwo") one("half", x);
    }
    for (const m of meaningsOf(n)) {
      if (m.fn === "pow") {
        if (m.y && m.arg !== n && m.y !== n) list.push({ src: { op: "pow", a: 0, b: 1 }, args: [m.arg, m.y] });
      } else one(m.fn, m.arg);
    }
    for (const m of invMeaningsOf(n)) one(m.fn, m.arg);
    // The gate eml(a, 1) is e^a. A word or a note already says what a gate like that is for.
    if (list.length === 0 && n.b.type === "one") one("exp", n.a);
    return list;
  }
}
