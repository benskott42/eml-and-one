import type { Node } from "./node";

/**
 * What is known about a node from how it was built, in one record per node.
 * A builder calls derive(op, out, a, b) once, and the rules below say which facts
 * the result has. A fact added here needs a rule for every operation in this file,
 * so a missing one can be seen. See docs/architecture-plan.md, step 1.
 */
export type Rational = { n: bigint; d: bigint };

/** An exact Gaussian rational re + im·i. */
export type Gaussian = { re: Rational; im: Rational };

/** Widest reduced numerator or denominator a Gaussian fact keeps. (10^300 + i)·(10^300 − i) needs 601. */
export const GAUSSIAN_DIGITS_MAX = 1200;

/** The value is q·π ("real") or q·π·i ("imag"): a recorded multiple, not a float near one. */
export type Angle = { q: Rational; unit: "real" | "imag" };

/** What is known about a node's infinity/overflow status (replaces directedInfinity, poleSign, nonfiniteNode, maybeInfinite). */
export type InfinityFact = {
  /** Built from a ln 0, pole, or division by 0; an ∞ − ∞ here can be the value. Crosses the wire as `inf`. */
  maybe?: boolean;
  /** Float-nonfinite classification: a real pole (`sign`), a float overflow (finite exact value), or a directed infinity (`quarter`, `magnitude`). */
  kind?: "pole" | "overflow" | "directed";
  /** Sign of a real pole (`noteNonfinite`). */
  sign?: -1 | 1;
  /** Quarter turn (0: +∞, 1: +∞i, 2: −∞, 3: −∞i) for a directed infinity. */
  quarter?: number;
  /** Positive real infinity magnitude node for a directed infinity. */
  magnitude?: Node;
};

/** An exact terminating decimal n·10^(−s), with s >= 0. */
export type ExactDecimal = { n: bigint; s: number };

export const DECIMAL_SCALE_MAX = 1000;
export const RATIONAL_DIGITS_MAX = 200;

/**
 * Exact integer value known for a node (replaces provenBig, markedExactInt, Range.int).
 * When `marked` is true, exact evaluation reads `value` directly.
 */
export type IntegerFact = {
  value: bigint;
  marked?: boolean;
};

/**
 * Refused-node marks (replaces unverifiedNodes, exactUnsureNodes, dependsCache in node.ts).
 * `dependsUnverified` is propagated at E(a, b) build time so dependsOnUnverified is O(1).
 */
export type RefusedFact = {
  /** A result that dropped a term; refused in both exact and float modes. Crosses the wire as `unver`. */
  unverified?: boolean;
  /** Exact mode cannot certify this value; float keeps its own. Crosses the wire as `xu`. */
  exactUnsure?: boolean;
  /** Built on an unverified descendant. */
  dependsUnverified?: boolean;
};

/**
 * Scale and series-shortcut facts (replaces seriesShortcuts, seriesErrorExps in node.ts
 * and lostTiny, decades, twoScaled, scaledShell, liftedCombines in lowering.ts).
 */
export type ScaleFact = {
  /** Series shortcut note; a vanished result that still holds one is not a certified 0. Crosses the wire as `lead`. */
  seriesShortcut?: string;
  /** Base-10 exponent of the dropped error term on a crude linear series shortcut. Crosses the wire as `se`. */
  seriesErrorExp?: number;
  /** A past-cap tiny term the 480-digit pass cannot recover. Crosses the wire as `cap`. */
  lostTiny?: boolean;
  /** Signed power-of-ten exponent of a known real, including values float64 cannot hold. Crosses the wire as `dec`. */
  decade?: number;
  /** A sum or difference lifted by a power of ten. Crosses the wire as `lift`. */
  twoScaled?: boolean;
  /** Gates built only to lift a tiny pair by a power of ten and bring it back. Crosses the wire as `shell`. */
  scaledShell?: boolean;
  /** The add or sub gate between a 10^k lift and its drop. Crosses the wire as `lc`. */
  liftedCombine?: boolean;
};

/**
 * Structure memos recording how a node was built (replaces cosArg, expArg, sqrtArg,
 * onePlus, oneMinus in library.ts and realSum, realSub, negationOf, negOf in lowering.ts).
 */
export type BuiltFromFact = {
  cosArg?: Node;
  coshArg?: Node;
  expArg?: Node;
  lnArg?: Node;
  sqrtArg?: Node;
  onePlus?: Node;
  oneMinus?: Node;
  realSum?: { left: Node; right: Node; gen: number };
  realSub?: { left: Node; right: Node; gen: number };
  negationOf?: Node;
  negOf?: Node;
};

export type Facts = {
  angle?: Angle;
  /** The node is i (1) or −i (−1). */
  imaginaryUnit?: 1 | -1;
  /** The node is q·i for an exact rational q (e.g. 3*i, (1/2)*i), used to derive (q·i)·π angles. */
  imagRational?: Rational;
  infinity?: InfinityFact;
  /** Exact terminating decimal n·10^(−s); null means poisoned by conflicting values on the same node. */
  decimal?: ExactDecimal | null;
  /** Exact reduced rational n/d (d > 0); null means poisoned by conflicting values on the same node. */
  rational?: Rational | null;
  /** Exact Gaussian rational re + im·i, recorded only when a part was complex; null means poisoned. */
  gaussian?: Gaussian | null;
  /** Exact integer value; `marked: true` means exact evaluation reads it directly. */
  integer?: IntegerFact;
  /** Refusal marks for exact and float certification. */
  refused?: RefusedFact;
  /** Scale, decade, lift, and series-shortcut facts. */
  scale?: ScaleFact;
  /** True when an exact recognition returned a short program in place of the full circuit. */
  recognized?: boolean;
  /** How this node was built, for structural rewrites and cancellations. */
  builtFrom?: BuiltFromFact;
  /**
   * The value is a real number, proven from the expression the user wrote (parse.ts
   * realAst) on a real expression that holds a tan, and carried by derive through
   * an Op whose operands are all real.
   * Crosses the wire as `rl`.
   */
  real?: boolean;
  /**
   * A zero built from a non-real factor, such as i·0 (parse.ts guardComplexZero). Its
   * signed parts are not tracked, so the mark follows the node into a later expression:
   * the x field, a stack key, or a program word. Crosses the wire as `cz`.
   */
  complexZero?: boolean;
  /**
   * The sign of a refused zero product whose value is still certain as a final value:
   * 0·10^400, 0·10^309 or 0·(3π)/2 (library.ts tMulBuild). The node stays refused,
   * so every builder, key and word that reads it refuses as before; a word reading a
   * signed zero has the paths a plain 0 has, and some print the wrong sign. Only the
   * report of that node itself as the root prints the zero (ball-report.ts).
   * Crosses the wire as `tz`.
   */
  terminalZero?: -1 | 1;
  /**
   * A complex-typed value with a real value: the sign of its imaginary zero,
   * which the ball would promote to +0. −1 is Im −0 (a real minus an imaginary
   * +0), 1 is Im +0, and 0 is a zero whose sign the parser could not follow.
   * Only the parser stamps it, on a fresh node (library.ts noteCutImag).
   * Crosses the wire as `iz`.
   */
  cutImag?: -1 | 0 | 1;
};

export type WireFacts = {
  inf?: 1;
  int?: string;
  pint?: string;
  iu?: 1 | -1;
  ang?: [string, string, "r" | "i"];
  ed?: [string, number];
  er?: [string, string];
  gq?: [string, string, string, string];
  /** A multiple of i with a known rational size (imagRational), zero included: i − i is the imaginary 0. */
  ir?: [string, string];
  unver?: 1;
  xu?: 1;
  lead?: 1 | string;
  se?: number;
  cap?: 1;
  dec?: number;
  lift?: 1;
  shell?: 1;
  lc?: 1;
  rl?: 1;
  cz?: 1;
  tz?: -1 | 1;
  iz?: -1 | 0 | 1;
};

export type Op = "add" | "sub" | "mul" | "div" | "neg";

const NONE: Facts = Object.freeze({});
const table = new WeakMap<Node, Facts>();
let expressionGen = 0;

/** Advance the expression generation so per-expression realSum/realSub memos expire on isolateCircuit. */
export function resetExpressionFacts(): void {
  expressionGen += 1;
}

export function factsOf(node: Node): Facts {
  return table.get(node) ?? NONE;
}

/** Fast O(n) check for whether |v| has more than `maxDigits` base-10 digits without O(n^2) toString(10). */
function exceedsDigits(v: bigint, maxDigits: number): boolean {
  const abs = v < BigInt(0) ? -v : v;
  const hexLen = abs.toString(16).length;
  if ((hexLen - 1) * 1204 > maxDigits * 1000) return true;
  if (hexLen * 1205 <= maxDigits * 1000) return false;
  return abs.toString().length > maxDigits;
}

function normalizeDecimal(value: ExactDecimal): ExactDecimal | null {
  let { n, s } = value;
  if (s < 0) return null;
  if (n === BigInt(0)) return { n: BigInt(0), s: 0 };
  if (s > DECIMAL_SCALE_MAX) return null;
  if (exceedsDigits(n, DECIMAL_SCALE_MAX + 20 + s)) return null;
  while (s > 0 && n % BigInt(10) === BigInt(0)) {
    n /= BigInt(10);
    s -= 1;
  }
  if (s > DECIMAL_SCALE_MAX) return null;
  // Cap mantissa width so repeated products/powers cannot build huge BigInts.
  if (exceedsDigits(n, DECIMAL_SCALE_MAX + 20)) return null;
  return { n, s };
}

function sameDecimal(a: ExactDecimal, b: ExactDecimal): boolean {
  const s = Math.max(a.s, b.s);
  return a.n * BigInt(10) ** BigInt(s - a.s) === b.n * BigInt(10) ** BigInt(s - b.s);
}

function normalizeRational(value: Rational): Rational | null {
  if (value.d === BigInt(0)) return null;
  if (exceedsDigits(value.n, RATIONAL_DIGITS_MAX * 2) || exceedsDigits(value.d, RATIONAL_DIGITS_MAX * 2)) {
    return null;
  }
  const q = rational(value.n, value.d);
  if (!q) return null;
  if (exceedsDigits(q.n, RATIONAL_DIGITS_MAX) || exceedsDigits(q.d, RATIONAL_DIGITS_MAX)) return null;
  return q;
}

/** Record facts on a node. Shared finite input leaves and proven integers carry no derived angle/unit/decimal facts. */
export function learn(node: Node, facts: Facts): Node {
  const prev = table.get(node);
  const next: Facts = { ...prev };
  if (node.type !== "input") {
    if (facts.angle && provenInteger(node) === undefined && facts.integer === undefined) next.angle = facts.angle;
    if (facts.imaginaryUnit) next.imaginaryUnit = facts.imaginaryUnit;
    if (facts.imagRational) next.imagRational = facts.imagRational;
    if (facts.decimal !== undefined && !isUnverified(node) && !isExactUnsure(node)) {
      if (facts.decimal === null || prev?.decimal === null) {
        next.decimal = null;
      } else {
        const norm = normalizeDecimal(facts.decimal);
        if (norm) {
          if (prev?.decimal !== undefined && !sameDecimal(prev.decimal, norm)) next.decimal = null;
          else next.decimal = norm;
        }
      }
    }
    if (facts.rational !== undefined && !isUnverified(node) && !isExactUnsure(node)) {
      if (facts.rational === null || prev?.rational === null) {
        next.rational = null;
      } else {
        const norm = normalizeRational(facts.rational);
        if (norm) {
          if (prev?.rational !== undefined && (prev.rational.n !== norm.n || prev.rational.d !== norm.d)) next.rational = null;
          else next.rational = norm;
        }
      }
    }
    if (facts.gaussian !== undefined && !isUnverified(node) && !isExactUnsure(node)) {
      if (facts.gaussian === null || prev?.gaussian === null) {
        next.gaussian = null;
      } else {
        const norm = normalizeGaussian(facts.gaussian);
        if (norm) {
          if (prev?.gaussian !== undefined && !sameGaussian(prev.gaussian, norm)) next.gaussian = null;
          else next.gaussian = norm;
        }
      }
    }
  }
  if (facts.infinity) {
    next.infinity = { ...prev?.infinity, ...facts.infinity };
  }
  if (facts.integer) {
    next.integer = {
      value: facts.integer.value,
      ...(prev?.integer?.marked || facts.integer.marked ? { marked: true } : {}),
    };
  }
  if (facts.refused) {
    next.refused = { ...prev?.refused, ...facts.refused };
  }
  if (facts.scale) {
    const prevErr = prev?.scale?.seriesErrorExp;
    const nextErr = facts.scale.seriesErrorExp;
    const mergedErr = prevErr !== undefined && nextErr !== undefined ? Math.max(prevErr, nextErr) : (nextErr ?? prevErr);
    next.scale = {
      ...prev?.scale,
      ...facts.scale,
      ...(mergedErr !== undefined ? { seriesErrorExp: mergedErr } : {}),
    };
  }
  if (facts.recognized) {
    next.recognized = true;
  }
  if (facts.builtFrom) {
    next.builtFrom = { ...prev?.builtFrom, ...facts.builtFrom };
  }
  if (facts.real) next.real = true;
  if (facts.complexZero) next.complexZero = true;
  if (facts.terminalZero) next.terminalZero = facts.terminalZero;
  if (facts.cutImag === -1 || facts.cutImag === 0 || facts.cutImag === 1) next.cutImag = facts.cutImag;
  if (
    next.angle ||
    next.imaginaryUnit ||
    next.imagRational ||
    next.infinity ||
    next.decimal !== undefined ||
    next.rational !== undefined ||
    next.gaussian !== undefined ||
    next.integer ||
    next.refused ||
    next.scale ||
    next.recognized ||
    next.builtFrom ||
    next.real ||
    next.complexZero ||
    next.terminalZero ||
    next.cutImag !== undefined
  ) {
    table.set(node, next);
  }
  return node;
}

export function noteBuiltFrom(node: Node, built: Omit<BuiltFromFact, "realSum" | "realSub">): Node {
  return learn(node, { builtFrom: built });
}

export function noteBuiltSum(node: Node, left: Node, right: Node): Node {
  return learn(node, { builtFrom: { realSum: { left, right, gen: expressionGen } } });
}

export function noteBuiltSub(node: Node, left: Node, right: Node): Node {
  return learn(node, { builtFrom: { realSub: { left, right, gen: expressionGen } } });
}

/**
 * The operands of a real sum or difference this node was built as, however long ago.
 * For evaluators (the ball engine, the worker wire). The note is a statement about the
 * node's own gates, so it stays true after later compiles. builtSumOf / builtSubOf
 * expire so that a builder cannot pick up another expression's notes; when evaluators
 * read through them, a node evaluated after any other compile lost its notes, and
 * (1/0)−(π/3+3π/2) was certified −∞i.
 */
export function sumOperandsOf(node: Node): { left: Node; right: Node } | undefined {
  return factsOf(node).builtFrom?.realSum;
}

export function subOperandsOf(node: Node): { left: Node; right: Node } | undefined {
  return factsOf(node).builtFrom?.realSub;
}

export function builtSumOf(node: Node): { left: Node; right: Node } | undefined {
  const s = factsOf(node).builtFrom?.realSum;
  return s && s.gen === expressionGen ? s : undefined;
}

/**
 * A huge integer kept beside a finite non-integer (lowering's rememberHugeReal).
 * The node's gates hold only the integer, so exact mode evaluates the sum itself.
 * The node is a product by a leaf labelled with `other`'s id and the op, so the
 * same node always means the same operands, and this needs no expression generation.
 */
export type BesideSum = { huge: Node; other: Node; op: "add" | "sub" };
const besideTable = new WeakMap<Node, BesideSum>();

export function noteBesideSum(node: Node, huge: Node, other: Node, op: "add" | "sub"): void {
  recordFactEdge(node, huge);
  recordFactEdge(node, other);
  besideTable.set(node, { huge, other, op });
}

export function besideSumOf(node: Node): BesideSum | undefined {
  return besideTable.get(node);
}

export function builtSubOf(node: Node): { left: Node; right: Node } | undefined {
  const s = factsOf(node).builtFrom?.realSub;
  return s && s.gen === expressionGen ? s : undefined;
}

/** Mark a node as produced by an exact recognition shortcut (see docs/shortcuts.md). */
export function markRecognized(node: Node): Node {
  return learn(node, { recognized: true });
}

export function isRecognized(node: Node): boolean {
  return factsOf(node).recognized === true;
}

/** "recognized exactly" when the circuit uses an exact recognition shortcut, or null. */
export function recognizedNoteFrom(root: Node): string | null {
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  while (stack.length) {
    const node = stack.pop();
    if (!node || seen.has(node)) continue;
    seen.add(node);
    if (factsOf(node).recognized) return "recognized exactly";
    if (node.type === "eml") {
      if (node.a) stack.push(node.a);
      if (node.b) stack.push(node.b);
    }
  }
  return null;
}

export function markSeriesShortcut(node: Node, note = "series shortcut"): Node {
  return learn(node, { scale: { seriesShortcut: note } });
}

/** Record the exponent (base 10) of the dropped error term for a crude linear series shortcut. */
export function markSeriesError(node: Node, errExp: number): Node {
  return learn(node, { scale: { seriesErrorExp: errExp } });
}

export function seriesErrorExp(node: Node): number | undefined {
  return factsOf(node).scale?.seriesErrorExp;
}

/** Largest dropped-term exponent among crude series shortcuts reachable from `root`, if any. */
export function maxSeriesErrorExp(root: Node): number | undefined {
  let max: number | undefined;
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  while (stack.length) {
    const node = stack.pop();
    if (!node || seen.has(node)) continue;
    seen.add(node);
    const err = factsOf(node).scale?.seriesErrorExp;
    if (err !== undefined && (max === undefined || err > max)) max = err;
    if (node.type === "eml") {
      if (node.a) stack.push(node.a);
      if (node.b) stack.push(node.b);
    }
  }
  return max;
}

export function isSeriesShortcut(node: Node): boolean {
  return factsOf(node).scale?.seriesShortcut !== undefined;
}

export function seriesShortcutText(node: Node): string | undefined {
  return factsOf(node).scale?.seriesShortcut;
}

export function seriesShortcutNoteFrom(root: Node): string | null {
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  while (stack.length) {
    const node = stack.pop();
    if (!node || seen.has(node)) continue;
    seen.add(node);
    const note = factsOf(node).scale?.seriesShortcut;
    if (note) return note;
    if (node.type === "eml") {
      if (node.a) stack.push(node.a);
      if (node.b) stack.push(node.b);
    }
  }
  return null;
}

export function usesSeriesShortcut(root: Node): boolean {
  return seriesShortcutNoteFrom(root) !== null;
}

export function noteLostTiny(node: Node): Node {
  return learn(node, { scale: { lostTiny: true } });
}

export function isLostTiny(node: Node): boolean {
  return factsOf(node).scale?.lostTiny === true;
}

/** Signed power-of-ten exponent of a known real, including values float64 cannot hold. */
export function noteDecade(node: Node, exp: number): Node {
  if (Number.isFinite(exp)) learn(node, { scale: { decade: Math.trunc(exp) } });
  return node;
}

export function decadeOf(node: Node): number | undefined {
  return factsOf(node).scale?.decade;
}

/** A sum or difference lifted by a power of ten. Its small component is the value, not dust. */
export function markTwoScaled(node: Node): Node {
  return learn(node, { scale: { twoScaled: true } });
}

export function isTwoScaled(node: Node): boolean {
  return factsOf(node).scale?.twoScaled === true;
}

export function inScaledShell(node: Node): boolean {
  return factsOf(node).scale?.scaledShell === true;
}

export function noteScaledShell(node: Node): void {
  learn(node, { scale: { scaledShell: true } });
}

export function isLiftedCombine(node: Node): boolean {
  return factsOf(node).scale?.liftedCombine === true;
}

/** The worker rebuilds the circuit from the wire, so the mark travels with it. */
export function noteLiftedCombine(node: Node): void {
  learn(node, { scale: { liftedCombine: true } });
}

/** A result that dropped a term. The screen says it could not verify, in either mode. */
export function markUnverified(node: Node): Node {
  return learn(node, { refused: { unverified: true, dependsUnverified: true } });
}

export function isUnverified(node: Node): boolean {
  return factsOf(node).refused?.unverified === true;
}

/** Record that `node` has an unverified descendant (propagated at E(a, b) build time). */
export function noteDependsUnverified(node: Node): Node {
  return learn(node, { refused: { dependsUnverified: true } });
}

/**
 * True when the circuit uses a node marked unverified anywhere, not only at its root.
 * Propagated at build time in E(a, b) so this check is O(1).
 */
export function dependsOnUnverified(node: Node): boolean {
  const r = factsOf(node).refused;
  return r?.unverified === true || r?.dependsUnverified === true;
}

/** Exact mode cannot certify this node's value; float mode still shows its own. */
export function markExactUnsure(node: Node): Node {
  return learn(node, { refused: { exactUnsure: true } });
}

/**
 * 1.036×10^16, strictly below 9×10^15 · ln(10) / 2. Past it, exp(−2|x|) leaves
 * the ball's exponent range and tanh's distance from ±1 must stay refused.
 */
const TANH_ABS_LIMIT = BigInt("10360000000000000");

/** Absolute value of a proved real literal, or null when the sign is not a fact. */
function provedRealAbs(arg: Node): bigint | null {
  if (arg.type === "var") return null;
  const f = factsOf(arg);
  if (f.refused?.exactUnsure || f.refused?.unverified || f.scale?.seriesShortcut !== undefined) return null;
  if (arg.type === "one") return BigInt(1);
  if (f.integer) return f.integer.value < BigInt(0) ? -f.integer.value : f.integer.value;
  const dec = f.decimal;
  if (dec && dec.s >= 0 && dec.s < 18) {
    const n = dec.n < BigInt(0) ? -dec.n : dec.n;
    return dec.s === 0 ? n : n / BigInt(10) ** BigInt(dec.s);
  }
  if (arg.type === "input" && (arg.value.im === 0 || Object.is(arg.value.im, -0)) && Number.isFinite(arg.value.re)) {
    const mag = Math.abs(arg.value.re);
    if (Number.isSafeInteger(mag)) return BigInt(mag);
  }
  return null;
}

/**
 * tanh of a proved real whose absolute value sits in (100, 1.036×10^16).
 * The quotient (e^{2t}−1)/(e^{2t}+1) rounds to ±1 there, but 2e^{−2|t|}/(1+e^{−2|t|})
 * still fits in a Decimal, so the mark must not refuse 1−tanh(t) before that ball.
 * Past the limit the mark stays: an underflow would certify 0.
 */
function tanhWithinExp(node: Node): boolean {
  for (const m of meaningsOf(node)) {
    if (m.fn !== "tanh") continue;
    const mag = provedRealAbs(m.arg);
    if (mag !== null && mag > BigInt(100) && mag < TANH_ABS_LIMIT) return true;
  }
  return false;
}

/**
 * tanh of a proved real |t| > 100. The gates round to ±1, which is not the value.
 * The ball engine encloses 1 − tanh only; a bare tanh stays refused, including on
 * the point engine, where clearing the exact-unsure mark would otherwise print 1.
 */
export function saturatedRealTanh(node: Node): boolean {
  for (const m of meaningsOf(node)) {
    if (m.fn !== "tanh") continue;
    const mag = provedRealAbs(m.arg);
    if (mag !== null && mag > BigInt(100)) return true;
  }
  return false;
}

export function isExactUnsure(node: Node): boolean {
  if (factsOf(node).refused?.exactUnsure !== true) return false;
  return !tanhWithinExp(node);
}

/** The integer a node was built as. `ONE` is always 1. */
export function provenInteger(node: Node): bigint | undefined {
  if (node.type === "one") return BigInt(1);
  return factsOf(node).integer?.value;
}

/** Record that `node` was built as the exact integer `value`. */
export function noteProvenInt(node: Node, value: bigint): Node {
  return learn(node, { integer: { value } });
}

/** Remove any recorded integer fact from `node` (e.g. when a wider incompatible range is attached). */
export function clearProvenInt(node: Node): void {
  const prev = table.get(node);
  if (!prev || prev.integer === undefined) return;
  const next: Facts = { ...prev };
  delete next.integer;
  if (Object.keys(next).length > 0) table.set(node, next);
  else table.delete(node);
}

/** Exact evaluation reads this integer directly. The float value stays the rounded one. */
export function isMarkedExactInt(node: Node): boolean {
  return factsOf(node).integer?.marked === true;
}

/** Record an exact integer that exact evaluation reads directly. */
export function noteMarkedExactInt(node: Node, value: bigint): Node {
  return learn(node, { integer: { value, marked: true } });
}

/** Exact terminating decimal of a node, or null if unknown, poisoned, or a series shortcut. */
export function exactDecimalOf(node: Node): ExactDecimal | null {
  if (isSeriesShortcut(node)) return null;
  const known = factsOf(node).decimal;
  if (known !== undefined) return known;
  if (isUnverified(node) || isExactUnsure(node)) return null;
  const int = provenInteger(node);
  if (int === undefined || exceedsDigits(int, DECIMAL_SCALE_MAX + 20)) return null;
  return { n: int, s: 0 };
}

/** Record an exact decimal on `node`, poisoning if a conflicting value was already recorded. */
export function noteExactDecimal(node: Node, value: ExactDecimal): Node {
  return learn(node, { decimal: value });
}

/** Exact reduced rational of a node (including exact decimals and proven integers), or null if unknown, poisoned, or a series shortcut. */
export function exactRationalOf(node: Node): Rational | null {
  if (isSeriesShortcut(node)) return null;
  const f = factsOf(node);
  if (f.rational !== undefined) return f.rational;
  if (isUnverified(node) || isExactUnsure(node)) return null;
  const dec = exactDecimalOf(node);
  if (!dec || dec.s > RATIONAL_DIGITS_MAX) return null;
  return normalizeRational({ n: dec.n, d: BigInt(10) ** BigInt(dec.s) });
}

/** Pack facts that cross the worker wire onto a wire token. */
export function packFacts(node: Node, target: WireFacts): void {
  const f = factsOf(node);
  if (f.infinity?.maybe) target.inf = 1;
  if (f.integer?.marked) target.int = f.integer.value.toString();
  else if (node.type !== "one" && f.integer !== undefined) target.pint = f.integer.value.toString();
  if (f.imaginaryUnit !== undefined) target.iu = f.imaginaryUnit;
  if (f.angle) target.ang = [f.angle.q.n.toString(), f.angle.q.d.toString(), f.angle.unit === "real" ? "r" : "i"];
  if (f.decimal) target.ed = [f.decimal.n.toString(), f.decimal.s];
  if (f.rational) target.er = [f.rational.n.toString(), f.rational.d.toString()];
  if (f.imagRational) target.ir = [f.imagRational.n.toString(), f.imagRational.d.toString()];
  if (f.gaussian) target.gq = [f.gaussian.re.n.toString(), f.gaussian.re.d.toString(), f.gaussian.im.n.toString(), f.gaussian.im.d.toString()];
  if (f.refused?.unverified) target.unver = 1;
  if (f.refused?.exactUnsure) target.xu = 1;
  if (f.real) target.rl = 1;
  if (f.complexZero) target.cz = 1;
  if (f.terminalZero) target.tz = f.terminalZero;
  if (f.cutImag === -1 || f.cutImag === 0 || f.cutImag === 1) target.iz = f.cutImag;
  const s = f.scale;
  if (s) {
    if (node.type === "eml") {
      if (s.twoScaled) target.lift = 1;
      if (s.scaledShell) target.shell = 1;
      if (s.liftedCombine) target.lc = 1;
    }
    if (s.seriesShortcut !== undefined) target.lead = s.seriesShortcut;
    if (s.seriesErrorExp !== undefined) target.se = s.seriesErrorExp;
    if (s.lostTiny) target.cap = 1;
    if (s.decade !== undefined) target.dec = s.decade;
  }
}

/** Restore facts that crossed the worker wire onto an unpacked node. */
export function unpackFacts(node: Node, source: WireFacts): void {
  if (source.inf) learn(node, { infinity: { maybe: true } });
  if (source.int !== undefined) learn(node, { integer: { value: BigInt(source.int), marked: true } });
  else if (source.pint !== undefined) learn(node, { integer: { value: BigInt(source.pint) } });
  if (source.iu !== undefined) learn(node, { imaginaryUnit: source.iu });
  if (source.ang) {
    learn(node, {
      angle: {
        q: { n: BigInt(source.ang[0]), d: BigInt(source.ang[1]) },
        unit: source.ang[2] === "r" ? "real" : "imag",
      },
    });
  }
  if (source.ed) learn(node, { decimal: { n: BigInt(source.ed[0]), s: source.ed[1] } });
  if (source.er) learn(node, { rational: { n: BigInt(source.er[0]), d: BigInt(source.er[1]) } });
  if (source.ir) learn(node, { imagRational: { n: BigInt(source.ir[0]), d: BigInt(source.ir[1]) } });
  if (source.gq) {
    const [rn, rd, imn, imd] = source.gq.map((t) => BigInt(t));
    learn(node, { gaussian: { re: { n: rn, d: rd }, im: { n: imn, d: imd } } });
  }
  if (source.unver) markUnverified(node);
  if (source.xu) markExactUnsure(node);
  if (source.lift) markTwoScaled(node);
  if (source.shell) noteScaledShell(node);
  if (source.lc) noteLiftedCombine(node);
  if (source.lead !== undefined) markSeriesShortcut(node, typeof source.lead === "string" ? source.lead : undefined);
  if (source.se !== undefined) markSeriesError(node, source.se);
  if (source.cap) noteLostTiny(node);
  if (source.dec !== undefined) noteDecade(node, source.dec);
  if (source.rl) markProvenReal(node);
  if (source.cz) markComplexZero(node);
  if (source.tz) markTerminalZero(node, source.tz);
  if (source.iz === -1 || source.iz === 0 || source.iz === 1) learn(node, { cutImag: source.iz });
}

/** Record that the node is a zero whose signed parts are not tracked (see Facts.complexZero). */
export function markComplexZero(node: Node): Node {
  return learn(node, { complexZero: true });
}

export function isComplexZero(node: Node): boolean {
  return factsOf(node).complexZero === true;
}

/** Record the sign of a refused zero product that is certain as a final value (see Facts.terminalZero). */
export function markTerminalZero(node: Node, sign: -1 | 1): Node {
  return learn(node, { terminalZero: sign });
}

/** The sign recorded by markTerminalZero, or null. */
export function terminalZeroSign(node: Node): -1 | 1 | null {
  return factsOf(node).terminalZero ?? null;
}

/** Imaginary-zero sign the parser stamped (Facts.cutImag), or null for no stamp. */
export function cutImagOf(node: Node): -1 | 0 | 1 | null {
  const sign = factsOf(node).cutImag;
  return sign === -1 || sign === 0 || sign === 1 ? sign : null;
}

/** Record that the parser proved this node's value real (see Facts.real). */
export function markProvenReal(node: Node): Node {
  return learn(node, { real: true });
}

export function isProvenReal(node: Node): boolean {
  return factsOf(node).real === true;
}

export function mayBeInfinite(node: Node): boolean {
  return factsOf(node).infinity?.maybe === true;
}

export function markInfiniteSource(node: Node): Node {
  return learn(node, { infinity: { maybe: true } });
}

export function markMaybeInfinite(out: Node, ...from: Node[]): Node {
  if (from.some((node) => mayBeInfinite(node))) learn(out, { infinity: { maybe: true } });
  return out;
}

/** A typed infinity. 0 · ∞ is indeterminate even when the infinity was not a division. */
export function noteNonfinite(node: Node, sign: -1 | 1 = 1): Node {
  return learn(node, { infinity: { kind: "pole", sign } });
}

/**
 * A finite overflow such as exp(800). The node is non-finite in float, but it is
 * not a pole: exp(800) − exp(800) is 0. exp of this node is a pole, because
 * exp(exp(800)) has already left any finite range.
 */
export function noteOverflow(node: Node): Node {
  return learn(node, { infinity: { kind: "overflow" } });
}

export function isNonfiniteNode(node: Node): boolean {
  const kind = factsOf(node).infinity?.kind;
  return kind === "pole" || kind === "overflow";
}

export function recordedPoleSign(node: Node): -1 | 1 | null {
  const inf = factsOf(node).infinity;
  return inf?.kind === "pole" ? (inf.sign ?? null) : null;
}

export function recordedDirection(node: Node): { magnitude: Node; quarter: number } | null {
  const inf = factsOf(node).infinity;
  if (inf?.kind === "directed" && inf.magnitude !== undefined && inf.quarter !== undefined) {
    return { magnitude: inf.magnitude, quarter: inf.quarter };
  }
  return null;
}

export function rational(n: bigint, d: bigint): Rational | null {
  if (d === BigInt(0)) return null;
  if (d < BigInt(0)) {
    n = -n;
    d = -d;
  }
  let x = n < BigInt(0) ? -n : n;
  let y = d;
  while (y !== BigInt(0)) {
    const next = x % y;
    x = y;
    y = next;
  }
  return { n: n / x, d: d / x };
}

/** The node's integer value, when it is a proven integer and not an angle. */
function integerOf(node: Node): bigint | null {
  if (factsOf(node).angle) return null;
  const n = provenInteger(node);
  return n === undefined ? null : n;
}

function scale(angle: Angle, n: bigint, d: bigint): Angle | null {
  const q = rational(angle.q.n * n, angle.q.d * d);
  return q ? { q, unit: angle.unit } : null;
}

function negate(angle: Angle): Angle {
  return { q: { n: -angle.q.n, d: angle.q.d }, unit: angle.unit };
}

/** q·π turned by ±i is ±q·π·i, and q·π·i turned by ±i is ∓q·π. */
function turn(angle: Angle, sign: 1 | -1): Angle {
  const flip = angle.unit === "imag" ? -sign : sign;
  const q = flip === 1 ? angle.q : { n: -angle.q.n, d: angle.q.d };
  return { q, unit: angle.unit === "imag" ? "real" : "imag" };
}

function angleOf(op: Op, a: Node, b: Node | undefined): Angle | null {
  const left = factsOf(a).angle;
  if (op === "neg") return left ? negate(left) : null;
  if (!b) return null;
  const right = factsOf(b).angle;
  if (op === "add" || op === "sub") {
    if (left && right) {
      if (left.unit !== right.unit) return null;
      const sign = op === "add" ? BigInt(1) : BigInt(-1);
      const q = rational(left.q.n * right.q.d + sign * right.q.n * left.q.d, left.q.d * right.q.d);
      return q ? { q, unit: left.unit } : null;
    }
    if (left && integerOf(b) === BigInt(0)) return left;
    if (right && integerOf(a) === BigInt(0)) return op === "add" ? right : negate(right);
    return null;
  }
  if (op === "mul") {
    const ia = integerOf(a);
    const ib = integerOf(b);
    if (left && ib !== null) return scale(left, ib, BigInt(1));
    if (right && ia !== null) return scale(right, ia, BigInt(1));
    const ra = !left ? exactRationalOf(a) : null;
    const rb = !right ? exactRationalOf(b) : null;
    if (left && rb && rb.d <= BigInt(1_000_000_000_000)) return scale(left, rb.n, rb.d);
    if (right && ra && ra.d <= BigInt(1_000_000_000_000)) return scale(right, ra.n, ra.d);
    const ua = factsOf(a).imaginaryUnit;
    const ub = factsOf(b).imaginaryUnit;
    if (left && ub) return turn(left, ub);
    if (right && ua) return turn(right, ua);
    const ira = !left ? factsOf(a).imagRational : undefined;
    const irb = !right ? factsOf(b).imagRational : undefined;
    if (left && irb && irb.d <= BigInt(1_000_000_000_000)) return scale(turn(left, 1), irb.n, irb.d);
    if (right && ira && ira.d <= BigInt(1_000_000_000_000)) return scale(turn(right, 1), ira.n, ira.d);
    return null;
  }
  const under = integerOf(b);
  if (left && under !== null && under !== BigInt(0)) return scale(left, BigInt(1), under);
  const rbDiv = left ? exactRationalOf(b) : null;
  if (left && rbDiv && rbDiv.n !== BigInt(0)) {
    const absN = rbDiv.n < BigInt(0) ? -rbDiv.n : rbDiv.n;
    if (absN <= BigInt(1_000_000_000_000)) return scale(left, rbDiv.d, rbDiv.n);
  }
  const ub = factsOf(b).imaginaryUnit;
  if (left && ub) return turn(left, ub === 1 ? -1 : 1);
  return null;
}

function unitOf(op: Op, a: Node, b: Node | undefined): 1 | -1 | undefined {
  const ua = factsOf(a).imaginaryUnit;
  if (op === "neg") return ua ? (ua === 1 ? -1 : 1) : undefined;
  if (!b) return undefined;
  const ub = factsOf(b).imaginaryUnit;
  const ia = integerOf(a);
  const ib = integerOf(b);
  if (op === "add") {
    if (ua && ib === BigInt(0)) return ua;
    if (ub && ia === BigInt(0)) return ub;
    return undefined;
  }
  if (op === "sub") {
    if (ua && ib === BigInt(0)) return ua;
    if (ub && ia === BigInt(0)) return ub === 1 ? -1 : 1;
    return undefined;
  }
  if (op === "mul") {
    if (ua && (ib === BigInt(1) || ib === BigInt(-1))) return ib === BigInt(1) ? ua : ua === 1 ? -1 : 1;
    if (ub && (ia === BigInt(1) || ia === BigInt(-1))) return ia === BigInt(1) ? ub : ub === 1 ? -1 : 1;
    return undefined;
  }
  if (ua && (ib === BigInt(1) || ib === BigInt(-1))) return ib === BigInt(1) ? ua : ua === 1 ? -1 : 1;
  return undefined;
}

function decimalDiv(a: ExactDecimal, b: ExactDecimal): ExactDecimal | null {
  if (b.n === BigInt(0)) return null;
  if (exceedsDigits(a.n, DECIMAL_SCALE_MAX + 20) || exceedsDigits(b.n, DECIMAL_SCALE_MAX + 20)) return null;
  // (a.n * 10^(-a.s)) / (b.n * 10^(-b.s)) = (a.n / b.n) * 10^(b.s - a.s).
  let num = a.n;
  let den = b.n;
  if (den < BigInt(0)) {
    num = -num;
    den = -den;
  }
  // Reduce num / den by gcd.
  let x = num < BigInt(0) ? -num : num;
  let y = den;
  while (y !== BigInt(0)) {
    const next = x % y;
    x = y;
    y = next;
  }
  num /= x;
  den /= x;
  // Terminating decimal iff reduced denominator is 2^twos * 5^fives.
  let twos = 0;
  let fives = 0;
  const factorCap = DECIMAL_SCALE_MAX + Math.max(0, b.s - a.s) + 1;
  while (den % BigInt(2) === BigInt(0)) {
    den /= BigInt(2);
    twos += 1;
    if (twos > factorCap) return null;
  }
  while (den % BigInt(5) === BigInt(0)) {
    den /= BigInt(5);
    fives += 1;
    if (fives > factorCap) return null;
  }
  if (den !== BigInt(1)) return null;
  const extra = Math.max(twos, fives);
  const scale = a.s - b.s + extra;
  const factor = twos >= fives ? BigInt(5) ** BigInt(twos - fives) : BigInt(2) ** BigInt(fives - twos);
  if (scale < 0) {
    if (-scale > DECIMAL_SCALE_MAX) return null;
    return normalizeDecimal({ n: num * factor * BigInt(10) ** BigInt(-scale), s: 0 });
  }
  if (scale > DECIMAL_SCALE_MAX) return null;
  return normalizeDecimal({ n: num * factor, s: scale });
}

function decimalOf(op: Op, a: Node, b: Node | undefined): ExactDecimal | null {
  const x = exactDecimalOf(a);
  if (op === "neg") return x ? normalizeDecimal({ n: -x.n, s: x.s }) : null;
  if (!b) return null;
  const y = exactDecimalOf(b);
  if (!x || !y) return null;
  if (op === "add" || op === "sub") {
    const s = Math.max(x.s, y.s);
    if (s > DECIMAL_SCALE_MAX) return null;
    const xn = x.n * BigInt(10) ** BigInt(s - x.s);
    const yn = y.n * BigInt(10) ** BigInt(s - y.s);
    return normalizeDecimal({ n: op === "sub" ? xn - yn : xn + yn, s });
  }
  if (op === "mul") {
    const s = x.s + y.s;
    if (s > DECIMAL_SCALE_MAX) return null;
    return normalizeDecimal({ n: x.n * y.n, s });
  }
  return decimalDiv(x, y);
}

function rationalOf(op: Op, a: Node, b: Node | undefined): Rational | null {
  const x = exactRationalOf(a);
  if (op === "neg") return x ? { n: -x.n, d: x.d } : null;
  if (!b) return null;
  const y = exactRationalOf(b);
  if (!x || !y) return null;
  if (op === "add") return normalizeRational({ n: x.n * y.d + y.n * x.d, d: x.d * y.d });
  if (op === "sub") return normalizeRational({ n: x.n * y.d - y.n * x.d, d: x.d * y.d });
  if (op === "mul") return normalizeRational({ n: x.n * y.n, d: x.d * y.d });
  if (y.n === BigInt(0)) return null;
  return normalizeRational({ n: x.n * y.d, d: x.d * y.n });
}

/** Exact non-negative k-th root of a non-negative bigint, or null if not an exact k-th power. */
export function exactNthRoot(v: bigint, k: number): bigint | null {
  if (v < BigInt(0) || !Number.isInteger(k) || k < 1) return null;
  if (k === 1 || v <= BigInt(1)) return v;
  const kBig = BigInt(k);
  const bits = v.toString(2).length;
  let lo = BigInt(1);
  let hi = BigInt(1) << BigInt(Math.ceil(bits / k) + 1);
  while (lo <= hi) {
    const mid = (lo + hi) >> BigInt(1);
    const pow = mid ** kBig;
    if (pow === v) return mid;
    if (pow < v) lo = mid + BigInt(1);
    else hi = mid - BigInt(1);
  }
  return null;
}

/** Record exact decimal/rational for a^b when a is an exact decimal/rational and b is a small integer or rational. */
export function derivePow(out: Node, a: Node, b: Node): Node {
  const p = integerOf(b);
  if (p !== null && p >= BigInt(-100) && p <= BigInt(100)) {
    let dec: ExactDecimal | null = null;
    const x = exactDecimalOf(a);
    if (x && p >= BigInt(0)) {
      const exp = Number(p);
      const digits = (x.n < BigInt(0) ? -x.n : x.n).toString().length;
      if (x.s * exp <= DECIMAL_SCALE_MAX && digits * exp <= DECIMAL_SCALE_MAX + 20) {
        dec = normalizeDecimal({ n: x.n ** p, s: x.s * exp });
      }
    }
    let rat: Rational | null = null;
    if (!dec) {
      const q = exactRationalOf(a);
      if (q) {
        const absP = p < BigInt(0) ? -p : p;
        const exp = Number(absP);
        const nDigits = (q.n < BigInt(0) ? -q.n : q.n).toString().length;
        const dDigits = q.d.toString().length;
        if (nDigits * exp <= RATIONAL_DIGITS_MAX && dDigits * exp <= RATIONAL_DIGITS_MAX) {
          if (p >= BigInt(0)) rat = normalizeRational({ n: q.n ** absP, d: q.d ** absP });
          else if (q.n !== BigInt(0)) rat = normalizeRational({ n: q.d ** absP, d: q.n ** absP });
        }
      }
    }
    if (!dec && !rat) return out;
    return learn(out, {
      ...(dec ? { decimal: dec } : {}),
      ...(rat ? { rational: rat } : {}),
    });
  }
  // Rational exponent p/q (2 <= q <= 6, |p| <= 12) of a non-negative exact rational (e.g. (8/27)^(1/3) = 2/3).
  const pb = exactRationalOf(b);
  const qa = exactRationalOf(a);
  if (!pb || !qa || qa.n < BigInt(0) || pb.d < BigInt(2) || pb.d > BigInt(6)) return out;
  const absN = pb.n < BigInt(0) ? -pb.n : pb.n;
  if (absN > BigInt(12)) return out;
  const root = Number(pb.d);
  const rn = exactNthRoot(qa.n, root);
  const rd = exactNthRoot(qa.d, root);
  if (rn === null || rd === null) return out;
  const pow = pb.n >= BigInt(0)
    ? normalizeRational({ n: rn ** absN, d: rd ** absN })
    : rn !== BigInt(0)
      ? normalizeRational({ n: rd ** absN, d: rn ** absN })
      : null;
  return pow ? learn(out, { rational: pow }) : out;
}

const PROVEN_INT_DIGITS_MAX = 12_000;

/**
 * The largest exact integer product or power a circuit keeps: twice the largest literal
 * (1e1000000), so a literal and its square stay exact and a chain of products or a huge
 * integer power stops before building multi-million-digit BigInts.
 */
export const CIRCUIT_INT_DIGITS_MAX = 2_100_000;

/**
 * Whether a product of two proven integers stays within `maxDigits` decimal digits,
 * judged from the hex lengths (linear time) before multiplying.
 */
export function intProductFits(ia: bigint, ib: bigint, maxDigits = PROVEN_INT_DIGITS_MAX): boolean {
  const ha = (ia < BigInt(0) ? -ia : ia).toString(16).length;
  const hb = (ib < BigInt(0) ? -ib : ib).toString(16).length;
  return (ha + hb - 2) * 1204 <= maxDigits * 1000;
}

/**
 * Whether `ia ** ib` (for `ib >= 0`) stays within `maxDigits` decimal digits,
 * judged from the bit length of `ia` (linear time) before exponentiating.
 */
export function intPowerFits(ia: bigint, ib: bigint, maxDigits = PROVEN_INT_DIGITS_MAX): boolean {
  if (ib <= BigInt(0)) return maxDigits >= 1;
  const abs = ia < BigInt(0) ? -ia : ia;
  if (abs <= BigInt(1)) return maxDigits >= 1;
  if (ib === BigInt(1)) return !exceedsDigits(abs, maxDigits);
  if (ib > BigInt(maxDigits) * BigInt(4)) return false;
  const hex = abs.toString(16);
  const lead = parseInt(hex[0] ?? "1", 16);
  const bits = (hex.length - 1) * 4 + Math.floor(Math.log2(lead)) + 1;
  return BigInt(bits) * ib * BigInt(30103) <= BigInt(maxDigits) * BigInt(100_000);
}

/**
 * floor(log10 n) for n > 0. Past about 1900 digits it reads the bit length and the
 * top 53 bits instead of a decimal conversion (a million-digit toString is ~90 ms,
 * and it ran on every product); only a value within ~10^(−8) of a power of 10 pays
 * for one exact comparison.
 */
export function intDecade(n: bigint): number {
  const hex = n.toString(16);
  if (hex.length <= 1600) return n.toString().length - 1;
  const lead = parseInt(hex[0] ?? "1", 16);
  const bits = (hex.length - 1) * 4 + Math.floor(Math.log2(lead)) + 1;
  const top = Number(n >> BigInt(bits - 53));
  const estimate = Math.log10(top) + (bits - 53) * Math.LOG10E * Math.LN2;
  const k = Math.floor(estimate);
  if (estimate - k > 1e-8 && k + 1 - estimate > 1e-8) return k;
  const near = Math.round(estimate);
  return n >= BigInt(10) ** BigInt(near) ? near : near - 1;
}

function intOf(op: Op, a: Node, b: Node | undefined): bigint | undefined {
  const ia = provenInteger(a);
  if (ia === undefined) return undefined;
  if (op === "neg") return ia === BigInt(0) ? undefined : -ia;
  if (!b || op === "div") return undefined;
  const ib = provenInteger(b);
  if (ib === undefined) return undefined;
  if (op === "add") {
    const out = ia + ib;
    return exceedsDigits(out, PROVEN_INT_DIGITS_MAX) ? undefined : out;
  }
  if (op === "sub") {
    const out = ia - ib;
    return exceedsDigits(out, PROVEN_INT_DIGITS_MAX) ? undefined : out;
  }
  if (!intProductFits(ia, ib)) return undefined;
  const out = ia * ib;
  return exceedsDigits(out, PROVEN_INT_DIGITS_MAX) ? undefined : out;
}

function imagRationalOf(op: Op, a: Node, b: Node | undefined): Rational | undefined {
  const irOf = (n: Node): Rational | undefined => {
    const f = factsOf(n);
    if (f.imagRational) return f.imagRational;
    if (f.imaginaryUnit !== undefined) return { n: BigInt(f.imaginaryUnit), d: BigInt(1) };
    return undefined;
  };
  const ia = irOf(a);
  if (op === "neg") return ia ? { n: -ia.n, d: ia.d } : undefined;
  if (!b) return undefined;
  const ib = irOf(b);
  if (op === "add" || op === "sub") {
    if (ia && ib) {
      const sign = op === "add" ? BigInt(1) : BigInt(-1);
      return normalizeRational({ n: ia.n * ib.d + sign * ib.n * ia.d, d: ia.d * ib.d }) ?? undefined;
    }
    return undefined;
  }
  if (op === "mul") {
    const ra = !ia ? exactRationalOf(a) : null;
    const rb = !ib ? exactRationalOf(b) : null;
    if (ia && rb) return normalizeRational({ n: ia.n * rb.n, d: ia.d * rb.d }) ?? undefined;
    if (ib && ra) return normalizeRational({ n: ib.n * ra.n, d: ib.d * ra.d }) ?? undefined;
    return undefined;
  }
  if (op === "div") {
    const rb = exactRationalOf(b);
    if (ia && rb && rb.n !== BigInt(0)) return normalizeRational({ n: ia.n * rb.d, d: ia.d * rb.n }) ?? undefined;
  }
  return undefined;
}

/** Record on `out` the facts that follow from the operation and its operands. Returns `out`. */
/**
 * A real operand: proven real by the parser, or an exact integer, rational or decimal.
 * Every Op of two reals is real (a division by 0 is an infinity, which stays as it is).
 */
function knownReal(node: Node): boolean {
  if (node.type === "one") return true;
  const f = factsOf(node);
  if (f.real) return true;
  if (f.refused?.unverified || f.refused?.exactUnsure) return false;
  return f.integer !== undefined || !!f.rational || !!f.decimal;
}

/**
 * The rule for Facts.real: it starts only at a parser mark, so a sum of two exact
 * rationals is not marked, and two reals give a real (tArcosh builds t − 1 and t + 1
 * from the tan's own gates, as tan(…) + 1 does).
 */
function realOf(a: Node, b?: Node): boolean {
  const marked = factsOf(a).real === true || (b !== undefined && factsOf(b).real === true);
  return marked && knownReal(a) && (b === undefined || knownReal(b));
}

export function derive(op: Op, out: Node, a: Node, b?: Node): Node {
  const angle = angleOf(op, a, b);
  const unit = unitOf(op, a, b);
  const imagRat = unit === undefined ? imagRationalOf(op, a, b) : undefined;
  const decimal = decimalOf(op, a, b);
  const rat = decimal ? null : rationalOf(op, a, b);
  const intVal = out.type !== "input" && !isUnverified(out) && !isExactUnsure(out) ? intOf(op, a, b) : undefined;
  const real = realOf(a, b);
  if (!angle && !unit && !imagRat && !decimal && !rat && intVal === undefined && !real) return out;
  return learn(out, {
    ...(real ? { real: true } : {}),
    ...(angle ? { angle } : {}),
    ...(unit ? { imaginaryUnit: unit } : {}),
    ...(imagRat ? { imagRational: imagRat } : {}),
    ...(decimal ? { decimal } : {}),
    ...(rat ? { rational: rat } : {}),
    ...(intVal !== undefined ? { integer: { value: intVal } } : {}),
  });
}

function normalizeGaussian(value: Gaussian): Gaussian | null {
  const part = (q: Rational): Rational | null => {
    if (exceedsDigits(q.n, 4 * GAUSSIAN_DIGITS_MAX) || exceedsDigits(q.d, 4 * GAUSSIAN_DIGITS_MAX)) return null;
    const r = rational(q.n, q.d);
    if (!r || exceedsDigits(r.n, GAUSSIAN_DIGITS_MAX) || exceedsDigits(r.d, GAUSSIAN_DIGITS_MAX)) return null;
    return r;
  };
  const re = part(value.re);
  const im = part(value.im);
  return re && im ? { re, im } : null;
}

function sameGaussian(a: Gaussian, b: Gaussian): boolean {
  return a.re.n === b.re.n && a.re.d === b.re.d && a.im.n === b.im.n && a.im.d === b.im.d;
}

/**
 * Exact arithmetic on Gaussian rationals, for the value the user wrote (see
 * parse.ts). Null when a part grows past GAUSSIAN_DIGITS_MAX or a division is by 0.
 */
export function gaussianArith(op: "add" | "sub" | "mul" | "div", x: Gaussian, y: Gaussian): Gaussian | null {
  const add = (p: Rational, q: Rational, sign: bigint): Rational => ({ n: p.n * q.d + sign * q.n * p.d, d: p.d * q.d });
  const mul = (p: Rational, q: Rational): Rational => ({ n: p.n * q.n, d: p.d * q.d });
  const one = BigInt(1);
  if (op === "add" || op === "sub") {
    const sign = op === "add" ? one : -one;
    return normalizeGaussian({ re: add(x.re, y.re, sign), im: add(x.im, y.im, sign) });
  }
  if (op === "mul") {
    return normalizeGaussian({ re: add(mul(x.re, y.re), mul(x.im, y.im), -one), im: add(mul(x.re, y.im), mul(x.im, y.re), one) });
  }
  if (y.re.n === BigInt(0) && y.im.n === BigInt(0)) return null;
  // A real divisor divides each part: (10^600 + 1)/10^600 needs no 10^1200.
  if (y.im.n === BigInt(0)) {
    const inv: Rational = { n: y.re.d, d: y.re.n };
    return normalizeGaussian({ re: mul(x.re, inv), im: mul(x.im, inv) });
  }
  // (a + bi)/(c + di) = ((ac + bd) + (bc − ad)i) / (c² + d²).
  const norm = add(mul(y.re, y.re), mul(y.im, y.im), one);
  if (exceedsDigits(norm.n, 4 * GAUSSIAN_DIGITS_MAX) || exceedsDigits(norm.d, 4 * GAUSSIAN_DIGITS_MAX)) return null;
  const inv: Rational = { n: norm.d, d: norm.n };
  const re = add(mul(x.re, y.re), mul(x.im, y.im), one);
  const im = add(mul(x.im, y.re), mul(x.re, y.im), -one);
  return normalizeGaussian({ re: mul(re, inv), im: mul(im, inv) });
}

/** x^p for an integer p, or null past GAUSSIAN_DIGITS_MAX. 0 to a power below 1 has none. */
export function gaussianPow(x: Gaussian, p: bigint): Gaussian | null {
  const one: Gaussian = { re: { n: BigInt(1), d: BigInt(1) }, im: { n: BigInt(0), d: BigInt(1) } };
  const negative = p < BigInt(0);
  let k = negative ? -p : p;
  if (x.re.n === BigInt(0) && x.im.n === BigInt(0)) return k === BigInt(0) || negative ? null : x;
  let base: Gaussian | null = x;
  let acc: Gaussian | null = one;
  while (k > BigInt(0)) {
    if (!base || !acc) return null;
    if (k & BigInt(1)) acc = gaussianArith("mul", acc, base);
    k >>= BigInt(1);
    if (k > BigInt(0)) base = gaussianArith("mul", base, base);
  }
  if (!acc) return null;
  return negative ? gaussianArith("div", one, acc) : acc;
}

/** The exact Gaussian rational recorded on a node, or null. */
export function exactGaussianOf(node: Node): Gaussian | null {
  if (isSeriesShortcut(node) || isUnverified(node) || isExactUnsure(node)) return null;
  return factsOf(node).gaussian ?? null;
}

/**
 * What a series-shortcut node stands for: f(arg), where the circuit is a truncated
 * Taylor polynomial of f (library.ts oddSeries, cosMinusOne, arcsinSeries). The ball
 * engine encloses f itself on arg's ball (ball-series.ts). A hash-consed node may also
 * be reached as its plain circuit, or carry two meanings, so every meaning is kept and
 * the ball takes the hull of the circuit and each of them. An exclusive meaning is the
 * tail f(z) − L_f(z) itself: the ball uses the Taylor enclosure alone (ball-engine.ts).
 * `exclusive` crosses the wire as `ex` (wire.ts WIRE_VERSION).
 */
export type SeriesMeaning = {
  fn:
    | "sin"
    | "sinh"
    | "tan"
    | "tanh"
    | "arctan"
    | "atanh"
    | "arcsin"
    | "cosm1"
    | "negcosm1"
    | "asinAsym"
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
    | "asin3";
  arg: Node;
  /** Theorem A side, re-checked on the ball. U is Im < 0 or the positive real axis; L is the other. */
  side?: "U" | "L";
  /** The node is exactly this tail. The ball does not hull it with the lead-term circuit. */
  exclusive?: boolean;
};
const seriesMeanings = new WeakMap<Node, SeriesMeaning[]>();

let maxUpwardTargetId = 0;

function recordFactEdge(node: Node, target: Node): void {
  if (target.id >= node.id && target.id > maxUpwardTargetId) {
    maxUpwardTargetId = target.id;
  }
}

/** True when `target` can already reach `node` through EML gates or recorded fact links. */
export function wouldCreateFactCycle(node: Node, target: Node): boolean {
  if (target === node) return true;
  if (node.id > target.id && node.id > maxUpwardTargetId) return false;
  const seen = new Set<Node>();
  const stack: Node[] = [target];
  while (stack.length) {
    const cur = stack.pop() as Node;
    if (cur === node) return true;
    if (seen.has(cur)) continue;
    seen.add(cur);
    if (cur.type === "eml" && cur.a && cur.b) {
      stack.push(cur.a, cur.b);
    }
    const beside = besideTable.get(cur);
    if (beside) stack.push(beside.huge, beside.other);
    for (const m of seriesMeaningsOf(cur)) if (m.arg !== cur) stack.push(m.arg);
    for (const m of invMeaningsOf(cur)) stack.push(m.arg);
    for (const m of meaningsOf(cur)) {
      stack.push(m.arg);
      if (m.y) stack.push(m.y);
    }
  }
  return false;
}

export function noteSeriesMeaning(node: Node, fn: SeriesMeaning["fn"], arg: Node, side?: "U" | "L", exclusive?: boolean): Node {
  // Direct self-loops (arg === node) are intentional on single-use series shortcuts;
  // ball-engine, ball-report, and wire handle m.arg === n, while multi-node cycles are forbidden.
  if (arg !== node) {
    if (wouldCreateFactCycle(node, arg)) return node;
    recordFactEdge(node, arg);
  }
  const list = seriesMeanings.get(node) ?? [];
  if (!list.some((m) => m.fn === fn && m.arg === arg && m.side === side && !!m.exclusive === !!exclusive)) {
    list.push({ fn, arg, ...(side ? { side } : {}), ...(exclusive ? { exclusive: true } : {}) });
  }
  seriesMeanings.set(node, list);
  return node;
}

export function seriesMeaningsOf(node: Node): readonly SeriesMeaning[] {
  return seriesMeanings.get(node) ?? [];
}

/**
 * An acos/asin/acosh/atanh/atan lowering is f(arg) (ball-inv.ts). The mark is not a
 * builder fact the point engine reads. It crosses the wire as `inv` / `invA` so the
 * ball worker encloses the same function. A hash-consed node keeps every meaning.
 */
export type InvFn = "asin" | "acos" | "acosh" | "atanh" | "atan";
export type InvMeaning = { fn: InvFn; arg: Node };
const invMeanings = new WeakMap<Node, InvMeaning[]>();

export function noteInvMeaning(node: Node, fn: InvFn, arg: Node): Node {
  if (wouldCreateFactCycle(node, arg)) return node;
  recordFactEdge(node, arg);
  const list = invMeanings.get(node) ?? [];
  if (!list.some((m) => m.fn === fn && m.arg === arg)) list.push({ fn, arg });
  invMeanings.set(node, list);
  return node;
}

export function invMeaningsOf(node: Node): readonly InvMeaning[] {
  return invMeanings.get(node) ?? [];
}

/**
 * What a library-built node denotes: f(arg), or x^y for pow (arg is the base, y the exponent).
 * Recorded by the library on the node it returns (noteMeaning). Looked up by that node's
 * structural id — the hash-consed node itself — and never by matching gate shapes. A circuit
 * the library did not build has no entry, so a hand-written circuit stays undecided.
 *
 * This generalises noteSeriesMeaning past series shortcuts. A hash-consed node can be the
 * circuit of more than one library function (atanh's root is a ln), so every claim is kept,
 * the same way a series node keeps every series meaning. Not on the wire.
 *
 * Open proof dependencies, named so a later image rule cannot pretend they are closed.
 * Assumption (M) for asin needs lemma C3c, which is on paper only (lean-handoff-2.md
 * summary item 4; C3a, √(1−z)√(1+z) = √(1−z²), is proved as Probe13). The ±0 add/sub
 * word needs Probe15 (add_correct_toC', sub_correct_toC'), which is not in this repo's Lean.
 */
export type MeaningFn =
  | "asin" | "acos" | "atan" | "atanh" | "asinh"
  | "sin" | "cos" | "tan" | "sinh" | "cosh" | "tanh"
  | "exp" | "ln" | "sqrt" | "pow";

export type Meaning = { fn: MeaningFn; arg: Node; y?: Node };

const meanings = new WeakMap<Node, Meaning[]>();

export function noteMeaning(node: Node, fn: MeaningFn, arg: Node, y?: Node): Node {
  if (wouldCreateFactCycle(node, arg) || (y && wouldCreateFactCycle(node, y))) return node;
  recordFactEdge(node, arg);
  if (y) recordFactEdge(node, y);
  const list = meanings.get(node) ?? [];
  if (!list.some((m) => m.fn === fn && m.arg === arg && m.y === y)) list.push(y ? { fn, arg, y } : { fn, arg });
  meanings.set(node, list);
  return node;
}

/** Library meanings of this node, looked up by its structural id. Empty when the library did not build it. */
export function meaningsOf(node: Node): readonly Meaning[] {
  return meanings.get(node) ?? [];
}

/**
 * Take the permission facts off one node: the exact integer, the recognized-word
 * mark, the decade hint, and the library meanings (including inverse meanings).
 * Other facts stay. `restore` puts the same objects back.
 */
export function suspendNodePermissionFacts(node: Node): {
  restore: () => void;
  integer: boolean;
  recognized: boolean;
  decade: boolean;
  meanings: number;
  invMeanings: number;
} {
  const prev = table.get(node);
  let integer = false;
  let recognized = false;
  let decade = false;
  if (prev && (prev.integer !== undefined || prev.recognized === true || prev.scale?.decade !== undefined)) {
    const next: Facts = { ...prev };
    if (next.integer !== undefined) {
      delete next.integer;
      integer = true;
    }
    if (next.recognized === true) {
      delete next.recognized;
      recognized = true;
    }
    if (next.scale?.decade !== undefined) {
      const scale = { ...next.scale };
      delete scale.decade;
      decade = true;
      if (Object.keys(scale).length === 0) delete next.scale;
      else next.scale = scale;
    }
    table.set(node, next);
  }
  const prevMeanings = meanings.get(node);
  if (prevMeanings) meanings.delete(node);
  const prevInv = invMeanings.get(node);
  if (prevInv) invMeanings.delete(node);
  return {
    integer,
    recognized,
    decade,
    meanings: prevMeanings?.length ?? 0,
    invMeanings: prevInv?.length ?? 0,
    restore() {
      if (prev) table.set(node, prev);
      else table.delete(node);
      if (prevMeanings) meanings.set(node, prevMeanings);
      else meanings.delete(node);
      if (prevInv) invMeanings.set(node, prevInv);
      else invMeanings.delete(node);
    },
  };
}

/** One recorded obligation the load-bearing report removes by itself. */
export type ObligationKind =
  | "beside-sum"
  | "built-real-sum"
  | "built-real-sub"
  | "built-cos-arg"
  | "built-cosh-arg"
  | "built-exp-arg"
  | "built-ln-arg"
  | "built-sqrt-arg"
  | "built-one-plus"
  | "built-one-minus"
  | "built-negation-of"
  | "built-neg-of"
  | "unverified"
  | "exact-unsure"
  | "depends-unverified"
  | "complex-zero"
  | "proven-real"
  | "series-shortcut"
  | "series-error"
  | "lost-tiny"
  | "two-scaled"
  | "scaled-shell"
  | "lifted-combine"
  | "infinity"
  | "imag-rational";

function dropKey<T extends object>(obj: T, key: keyof T): boolean {
  if (obj[key] === undefined) return false;
  delete obj[key];
  return true;
}

/**
 * Remove one obligation kind from this node. `restore` puts the same objects back.
 * A kind that is not on the node is a no-op.
 */
export function suspendNodeObligation(node: Node, kind: ObligationKind): { restore: () => void; stripped: boolean } {
  const restores: Array<() => void> = [];
  let stripped = false;
  if (kind === "beside-sum") {
    const prevBeside = besideTable.get(node);
    if (prevBeside) {
      besideTable.delete(node);
      stripped = true;
      restores.push(() => besideTable.set(node, prevBeside));
    }
  } else {
    const prev = table.get(node);
    if (prev) {
      const next: Facts = { ...prev };
      if (prev.scale) next.scale = { ...prev.scale };
      if (prev.refused) next.refused = { ...prev.refused };
      if (prev.builtFrom) next.builtFrom = { ...prev.builtFrom };
      if (kind === "built-real-sum" && next.builtFrom) stripped = dropKey(next.builtFrom, "realSum");
      else if (kind === "built-real-sub" && next.builtFrom) stripped = dropKey(next.builtFrom, "realSub");
      else if (kind === "built-cos-arg" && next.builtFrom) stripped = dropKey(next.builtFrom, "cosArg");
      else if (kind === "built-cosh-arg" && next.builtFrom) stripped = dropKey(next.builtFrom, "coshArg");
      else if (kind === "built-exp-arg" && next.builtFrom) stripped = dropKey(next.builtFrom, "expArg");
      else if (kind === "built-ln-arg" && next.builtFrom) stripped = dropKey(next.builtFrom, "lnArg");
      else if (kind === "built-sqrt-arg" && next.builtFrom) stripped = dropKey(next.builtFrom, "sqrtArg");
      else if (kind === "built-one-plus" && next.builtFrom) stripped = dropKey(next.builtFrom, "onePlus");
      else if (kind === "built-one-minus" && next.builtFrom) stripped = dropKey(next.builtFrom, "oneMinus");
      else if (kind === "built-negation-of" && next.builtFrom) stripped = dropKey(next.builtFrom, "negationOf");
      else if (kind === "built-neg-of" && next.builtFrom) stripped = dropKey(next.builtFrom, "negOf");
      else if (kind === "unverified" && next.refused) stripped = dropKey(next.refused, "unverified");
      else if (kind === "exact-unsure" && next.refused) stripped = dropKey(next.refused, "exactUnsure");
      else if (kind === "depends-unverified" && next.refused) stripped = dropKey(next.refused, "dependsUnverified");
      else if (kind === "series-shortcut" && next.scale) stripped = dropKey(next.scale, "seriesShortcut");
      else if (kind === "series-error" && next.scale) stripped = dropKey(next.scale, "seriesErrorExp");
      else if (kind === "lost-tiny" && next.scale) stripped = dropKey(next.scale, "lostTiny");
      else if (kind === "two-scaled" && next.scale) stripped = dropKey(next.scale, "twoScaled");
      else if (kind === "scaled-shell" && next.scale) stripped = dropKey(next.scale, "scaledShell");
      else if (kind === "lifted-combine" && next.scale) stripped = dropKey(next.scale, "liftedCombine");
      else if (kind === "complex-zero") stripped = dropKey(next, "complexZero");
      else if (kind === "proven-real") stripped = dropKey(next, "real");
      else if (kind === "infinity") stripped = dropKey(next, "infinity");
      else if (kind === "imag-rational") stripped = dropKey(next, "imagRational");
      if (stripped) {
        if (next.scale && Object.keys(next.scale).length === 0) delete next.scale;
        if (next.refused && Object.keys(next.refused).length === 0) delete next.refused;
        if (next.builtFrom && Object.keys(next.builtFrom).length === 0) delete next.builtFrom;
        table.set(node, next);
        restores.push(() => {
          if (prev) table.set(node, prev);
          else table.delete(node);
        });
      }
    }
  }
  return {
    stripped,
    restore() {
      for (const restore of restores) restore();
    },
  };
}
