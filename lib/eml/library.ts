import type { C } from "./complex";
import {
  beginInteger,
  buildingInteger,
  carryTinyScale,
  modulusBoundExp,
  carryModulusNeg,
  domainAdd,
  domainNeg,
  domainSub,
  endInteger,
  decadeOf,
  hiddenUnderflow,
  isMarkedAbs,
  markAbsModulus,
  integerQuotient,
  isLostTiny,
  isNegationPair,
  isNonfiniteNode,
  certifiedZeroSign,
  approxValue,
  knownValue,
  mayBeInfinite,
  markInfiniteSource,
  markMaybeInfinite,
  noteDecade,
  noteLostTiny,
  provenFinite,
  noteTinyReal,
  naiveSub,
  negativeZero,
  noteRealArctan,
  noteRealImage,
  shieldLift,
  noteExp,
  noteLn,
  noteNonfinite,
  noteOverflow,
  rangeOf,
  sumOfNegation,
  tagInteger,
  rawDiv,
  rawMul,
  realDivSign,
  tagReal,
  tagExact,
  tagNear,
  tinyImage,
  rangeProduct,
  type Range,
  installIntegerBuilder,
  markExactInt,
} from "./lowering";
import { E, EmlError, ONE, circuitStats, evaluateReport, freshInput, freshOne, isolateCircuit, onCircuitIsolate, substitute, type Node, V, input, notePrecision } from "./node";
import { SHORT_PROGRAMS, applyProgram, nodeFromCompact, programNode } from "./programs";
import { CIRCUIT_INT_DIGITS_MAX, DECIMAL_SCALE_MAX, type MeaningFn, type Rational, cutImagOf, derive, dependsOnUnverified, isRecognized, derivePow, exactDecimalOf, exactGaussianOf, exactNthRoot, exactRationalOf, factsOf, intPowerFits, isComplexZero, isExactUnsure, isUnverified, learn, markComplexZero, markExactUnsure, markRecognized, markSeriesError, markSeriesShortcut, markTerminalZero, markUnverified, noteInvMeaning, noteMeaning, noteSeriesMeaning, maxSeriesErrorExp, seriesErrorExp, noteBuiltFrom, noteExactDecimal, provenInteger, recognizedNoteFrom, recordedDirection, isSeriesShortcut, seriesMeaningsOf, seriesShortcutNoteFrom, meaningsOf, subOperandsOf, sumOperandsOf, wouldCreateFactCycle } from "./facts";
import { isNegImagComplexZero, markNegImagComplexZero } from "./field-sign";

/**
 * Every primitive of a scientific calculator, built only from 1 and eml.
 * The shapes follow the constructive reductions in arXiv:2603.21852:
 * exp, ln (equation 5), then subtraction, and the usual exp-log identities.
 *
 * Builders only assemble trees. They never evaluate, and they never replace
 * a subexpression with a stored float. Overflow is handled by the evaluator
 * (float64, or the wide-exponent exact mode), not by editing the program.
 * The only input nodes are numbers the user typed.
 */

export const X: Node = V("x");
export const Y: Node = V("y");

const memoResets: Array<() => void> = [];

function memo(build: () => Node): () => Node {
  let cached: Node | undefined;
  memoResets.push(() => {
    cached = undefined;
  });
  return () => (cached ??= build());
}

onCircuitIsolate(() => {
  hugeAngleBuilt = false;
  for (const reset of memoResets) reset();
  intCache.clear();
  unaryCache.clear();
  binaryCache.clear();
});

function imagZero(v: { re: number; im: number }): boolean {
  return v.im === 0 || Object.is(v.im, -0);
}

/** A zero whose imaginary sign is part of the value (0·i), not a real ±0. */
function trackedImagZero(node: Node): boolean {
  return isComplexZero(node) || isNegImagComplexZero(node) || cutImagOf(node) === -1;
}

/**
 * Real-zero sign of C(±0, ±0). Pure 0·i is not one of these: its real +0 is the
 * imaginary type's promotion, not an addend. Null means the real signs are not combined.
 */
function realSignOfComplexZero(node: Node): -1 | 1 | null {
  if (isImagAxisZero(node) || node.type !== "input") return null;
  const { re, im } = node.value;
  const zero = (part: number) => part === 0 || Object.is(part, -0);
  if (!zero(re) || !zero(im)) return null;
  if (!isComplexZero(node) && !isNegImagComplexZero(node)) return null;
  return Object.is(re, -0) ? -1 : 1;
}

/** Imaginary-zero sign of a complex zero: −1 for Im −0, +1 for Im +0. A real zero is null. */
function complexImagSign(node: Node): -1 | 1 | null {
  const inputImag = node.type === "input" && (node.value.re === 0 || Object.is(node.value.re, -0)) && (node.value.im === 0 || Object.is(node.value.im, -0));
  if (!isComplexZero(node) && !inputImag && cutImagOf(node) !== -1) return null;
  if (isNegImagComplexZero(node) || (node.type === "input" && Object.is(node.value.im, -0)) || cutImagOf(node) === -1) return -1;
  if (isComplexZero(node) || inputImag) return 1;
  return null;
}

/** A real infinity written with an explicit imaginary zero, including +0 (C(±∞, +0) is not R(±∞)). */
const explicitImagOnInf = new WeakSet<Node>();

/** True when this real infinity was written with an explicit imaginary zero. */
export function hasExplicitImagZero(node: Node): boolean {
  return explicitImagOnInf.has(node);
}

/** A real ±∞ carrying an explicit imaginary zero. Im +0 stays complex for quotients. */
export function realInfinityImag(node: Node, imNeg: boolean): Node {
  const sign = realInfinitySign(node);
  if (sign === null) return node;
  const leaf = freshInput({ re: sign < 0 ? -Infinity : Infinity, im: imNeg ? -0 : 0 }, sign < 0 ? "-inf" : "inf");
  explicitImagOnInf.add(leaf);
  return noteNonfinite(leaf, sign);
}

/**
 * A pure imaginary zero I(±0). Negation and scaling flip only the imaginary sign,
 * and a reciprocal stays off the real axis. A complex input of the same value
 * would negate the real +0 and turn 1/I(±0) into a real infinity.
 */
const imagAxisZeros = new WeakSet<Node>();

export function isImagAxisZero(node: Node): boolean {
  return imagAxisZeros.has(node);
}

function imagAxisZero(imNeg: boolean): Node {
  const leaf = freshInput({ re: 0, im: imNeg ? -0 : 0 }, imNeg ? "-0" : "0");
  markComplexZero(leaf);
  if (imNeg) markNegImagComplexZero(leaf);
  imagAxisZeros.add(leaf);
  return leaf;
}

/**
 * Exact complex zero with both signs. Im +0 stays complex: folding it to a real
 * ±0 drops the real addend, so a later sum reads C(±0, +0) as pure 0·i.
 * Im −0 is marked so a later cut reads the lower bank.
 */
export function signedComplexZero(reNeg: boolean, imNeg: boolean): Node {
  const leaf = freshInput({ re: reNeg ? -0 : 0, im: imNeg ? -0 : 0 }, reNeg ? "-0" : "0");
  markComplexZero(leaf);
  if (imNeg) markNegImagComplexZero(leaf);
  return leaf;
}

/** The recorded multiple of π on the real axis (q·π), or null. See facts.ts. */
function piOf(node: Node): Rational | null {
  const angle = factsOf(node).angle;
  return angle && angle.unit === "real" ? angle.q : null;
}

/** π/2 + kπ, written as an odd multiple of π/2. A nearby float is not this. */
function isSymbolicTanPole(arg: Node): boolean {
  const coeff = piOf(arg);
  if (!coeff) return false;
  const twice = BigInt(2) * coeff.n;
  if (twice % coeff.d !== BigInt(0)) return false;
  return (twice / coeff.d) % BigInt(2) !== BigInt(0);
}

/** Positive finite real numerator over a symbolic real tan pole (π/2 + kπ), independent of float64 π rounding. */
export function isSymbolicTanPoleReciprocal(a: Node, b: Node): boolean {
  return (
    meaningsOf(b).some((m) => m.fn === "tan" && isSymbolicTanPole(m.arg)) &&
    !isUnverified(a) &&
    !isExactUnsure(a) &&
    !dependsOnUnverified(a) &&
    (a.type === "one" || (provenFinite(a) && !mayBeInfinite(a) && factorIsReal(a) && nonzeroRealSign(a) === 1))
  );
}

/** The coefficient of π in twelfths, mod 24 (one full turn), when it is a whole number of them. */
function piTwelfths(arg: Node): number | null {
  const coeff = piOf(arg);
  if (!coeff) return null;
  const scaled = BigInt(12) * coeff.n;
  if (scaled % coeff.d !== BigInt(0)) return null;
  const k = (scaled / coeff.d) % BigInt(24);
  return Number(k < BigInt(0) ? k + BigInt(24) : k);
}

/**
 * sin at a multiple of π/6 where the value is 0, ±1/2 or ±1. The gates leave a
 * residue near 10^(−16) there, which exact mode refuses: sin(π), cos(π/2) and
 * sin(π/6) − 1/2 said "couldn't verify". The angle is the recorded multiple of π,
 * not a float near it. ±√3/2 keeps its circuit.
 */
/** Mark an exact-recognition result without mutating the shared `ONE` singleton or interned input leaves. */
function recognized(node: Node): Node {
  if (node === ONE) return markRecognized(freshOne());
  if (node.type === "input") return markRecognized(freshInput(node.value, node.label));
  return markRecognized(node);
}

function sinAtPiMultiple(twelfths: number | null): Node | null {
  if (twelfths === null || twelfths % 2 !== 0) return null;
  const sixths = (twelfths / 2) % 12;
  if (sixths === 0 || sixths === 6) return recognized(tZero());
  if (sixths === 3) return recognized(ONE);
  if (sixths === 9) return recognized(tMinusOne());
  if (sixths === 1 || sixths === 5) return recognized(tHalf());
  if (sixths === 7 || sixths === 11) return recognized(tNeg(tHalf()));
  return null;
}

/** The recorded multiple of π on the imaginary axis (q·π·i), or null: exp(iπ) is −1 from this. */
function imagPiOf(node: Node): Rational | null {
  const angle = factsOf(node).angle;
  return angle && angle.unit === "imag" ? angle.q : null;
}

/** i^n for an integer n. */
function unitPower(quarter: number): Node {
  const q = ((quarter % 4) + 4) % 4;
  if (q === 0) return recognized(ONE);
  if (q === 1) return recognized(tI());
  if (q === 2) return recognized(tMinusOne());
  return recognized(tNeg(tI()));
}

/**
 * A known point, or the center of an interval only a few ulps wide.
 * Negation widens ±i, and a sum widens 2+10^(−18)i, so neither is a point.
 */
function tightValue(t: Node): { re: number; im: number } | null {
  const known = approxValue(t);
  if (known) return known;
  const range = rangeOf(t);
  if (!range.re || !range.im) return null;
  const re = (range.re.lo + range.re.hi) / 2;
  const im = (range.im.lo + range.im.hi) / 2;
  if (!Number.isFinite(re) || !Number.isFinite(im)) return null;
  const scale = Math.max(1, Math.abs(re), Math.abs(im));
  if (range.re.hi - range.re.lo > 1e-12 * scale) return null;
  if (range.im.hi - range.im.lo > 1e-12 * scale) return null;
  return { re, im };
}

export function tExp(t: Node): Node {
  // exp(i·kπ/2) is i^k.
  const turn = imagPiOf(t);
  if (turn && (BigInt(2) * turn.n) % turn.d === BigInt(0)) return unitPower(Number(((BigInt(2) * turn.n) / turn.d) % BigInt(4)));
  const out = expGates(t);
  // exp of the ln of an infinity other than +∞ is ∞ times cis of its angle: exp(ln(−∞)) = exp(∞ + πi) is −∞ + ∞i in Annex G
  // (π is a float there), not the −∞ the gates read off an exact π. The value is not certified.
  const lnOf = factsOf(t).builtFrom?.lnArg;
  if (lnOf && !isUnverified(t) && !isExactUnsure(t) && !hasVar(lnOf) && (mayBeInfinite(lnOf) || directionOf(lnOf) !== null || realInfinitySign(lnOf) !== null || factsOf(lnOf).infinity?.kind === "pole") && realInfinitySign(lnOf) !== 1) return refusedForSign(markUnverified(out));
  return out;
}

/** exp as its gate, with no value recognized. The tan pole is built from these gates. */
function expGates(t: Node): Node {
  const node = noteFn(noteExp(E(t, ONE), t), "exp", t);
  // A crude series-shortcut error of magnitude >= 10^(-14) in the exponent
  // multiplies exp(t) by exp(±10^err), contaminating its 12 displayed digits.
  const argErr = maxSeriesErrorExp(t);
  if (argErr !== undefined && argErr >= -14) return markUnverified(node);
  noteBuiltFrom(node, { expArg: t });
  const lnArg = factsOf(t).builtFrom?.lnArg;
  if (lnArg && !isUnverified(t) && !isExactUnsure(t)) {
    const q = exactRationalOf(lnArg);
    if (q && q.n > BigInt(0)) learn(node, { rational: q });
  }
  // exp(+∞) is a pole, so exp(+∞) − exp(+∞) is the indeterminate subtraction.
  // exp(−∞) stays a zero: exp(−∞) − exp(−∞) is 0.
  // A finite real past about 709 overflows float to +∞. Mark it as overflow,
  // not a pole, so exp(800) − exp(800) folds to 0. exp of that overflow is a
  // pole, or exp(exp(800)) − itself would also fold to 0.
  if (t.type === "input" && t.value.re === Infinity && imagZero(t.value)) return noteNonfinite(node, 1);
  const known = approxValue(t);
  if (known && known.re === Infinity && imagZero(known)) return noteNonfinite(node, 1);
  if (known && known.re < 0 && !Number.isFinite(known.re)) return node;
  if (known && Number.isFinite(known.re) && imagZero(known) && known.re < -709) {
    const im = rangeOf(t).im;
    if (im && im.lo === 0 && im.hi === 0) noteRealSign(node, 1);
    const decade = Math.floor(known.re / Math.LN10);
    if (Number.isFinite(decade) && -decade + 48 <= 480) noteDecade(node, decade);
    else if (Number.isFinite(decade)) noteLostTiny(node);
    return node;
  }
  if (known && Number.isFinite(known.re) && known.re > 709 && Math.abs(known.im) < 1e-6) return noteOverflow(node);
  // A real +∞. A finite nonzero angle is not that pole: exp(+∞ − iπ) = −∞,
  // and stamping +∞ certified exp(−ln(−0)) + 0 as +∞.
  if (isNonfiniteNode(t) && !(known && known.re < 0)) {
    if (known && Number.isFinite(known.im) && !imagZero(known)) return node;
    return noteNonfinite(node, 1);
  }
  return node;
}

/**
 * A real stamped Im −0 (x − 0·i, library noteCutImag) that may be negative sits on
 * the lower bank of the ln / sqrt / power cut: Annex G gives sqrt(−3 − 0i) = −1.732i
 * and ln(−3 − 0i) = 1.0986 − πi. The gates take the upper bank, so it is refused.
 */
function lowerBankCut(t: Node): boolean {
  if (cutImagOf(t) !== -1) return false;
  const re = realBounds(t);
  if (re) return re.lo < 0;
  const v = approxValue(t);
  return !v || !(v.re >= 0);
}

/**
 * Results built on a bank in gates (arsinhRight, arctanRight, below the cut of ln,
 * sqrt and powers). Their zero signs are in the construction, not in the type the next
 * function reads: sqrt(sqrt(−2 − 0i)^2) read the upper bank. So a later cut on one is
 * read only where the value is certified off that cut.
 */
const bankBuilt = new WeakSet<Node>();
const holdsBank = new WeakMap<Node, boolean>();
let anyBankBuilt = false;

/** `node` on a fresh 1, marked as built on a bank. */
function onBank(node: Node): Node {
  const fresh = rawMul(freshOne(), node);
  const kv = knownValue(node);
  if (kv) tagExact(fresh, kv);
  else {
    const approx = approxValue(node);
    const range = rangeOf(node);
    if (approx && range.re && range.im) tagNear(fresh, approx, range);
  }
  bankBuilt.add(fresh);
  anyBankBuilt = true;
  return fresh;
}

/** True when the circuit holds a result built on a bank. */
export function readsBankBuilt(root: Node): boolean {
  if (!anyBankBuilt) return false;
  const stack: Node[] = [root];
  while (stack.length) {
    const n = stack[stack.length - 1] as Node;
    if (holdsBank.has(n)) stack.pop();
    else if (bankBuilt.has(n) || n.type !== "eml") holdsBank.set(stack.pop() as Node, bankBuilt.has(n));
    else {
      const a = holdsBank.get(n.a);
      const b = holdsBank.get(n.b);
      if (a === undefined) stack.push(n.a);
      if (b === undefined) stack.push(n.b);
      if (a !== undefined && b !== undefined) holdsBank.set(stack.pop() as Node, a || b);
    }
  }
  return holdsBank.get(root) === true;
}

/**
 * A refusal where `t` holds a bank-built result and is not certified off the cut:
 * "negative" is ln's and sqrt's, "real" arcsin's, "imag" arsinh's and arctan's.
 */
function hiddenBank(t: Node, cut: "negative" | "real" | "imag"): Node | null {
  if (!readsBankBuilt(t)) return null;
  const range = rangeOf(t);
  const off = (iv: { lo: number; hi: number } | null | undefined) => !!iv && (iv.lo > 0 || iv.hi < 0);
  const safe = cut === "imag" ? off(range.re) : off(range.im) || (cut === "negative" && !!range.re && range.re.lo > 0);
  return safe ? null : refusedForSign(markUnverified(rawMul(freshOne(), t)));
}

/** Arguments the parser typed with an imaginary part that is the zero −0, not merely unknown. */
const knownLower = new WeakSet<Node>();

/** `real` read from below the cut: its imaginary part is a followed −0. */
export function noteLowerBank(real: Node): Node {
  const node = noteCutImag(real, -1);
  knownLower.add(node);
  return node;
}

/**
 * −t for a certified negative real t with a followed −0 imaginary part, else null.
 * Then ln t = ln(−t) − iπ, √t = −i·√(−t) and t^b = (−t)^b·e^(−iπb). The right sides
 * read −t, which is positive, so no gate is near a cut and a sum reads the same bank.
 */
function belowCutMagnitude(t: Node): Node | null {
  if (!knownLower.has(t) || isUnverified(t) || isExactUnsure(t) || dependsOnUnverified(t) || mayBeInfinite(t)) return null;
  const base = cutUnwrapped.get(t) ?? t;
  const re = realBounds(base);
  if (!re || !(re.hi < 0) || !Number.isFinite(re.lo)) return null;
  return tNeg(base);
}

export function tLn(t: Node): Node {
  // A +0 carrying the complex-zero mark is a copy of the 0 circuit (parse.ts
  // keepComplexZero), and ln of the copy is not the −∞ program: a stack row's
  // ln(i·0) had no pole sign, and 1/ln(i·0) printed 0 for −0.
  if (isComplexZero(t) && certifiedZeroSign(t) === 1 && !(t.type === "input" && Object.is(t.value.im, -0))) return tLn(tZero());
  // exp(−∞) is +0 (exp(−∞ + 0i) = +0 + 0i), so its ln is ln(+0) with the pole sign
  // 1/ln(e^(−∞)) needs: it is −0, and the bare quotient read +0 for the sign it never saw.
  const expArg = factsOf(t).builtFrom?.expArg;
  if (expArg && !isUnverified(t) && !isExactUnsure(t) && realInfinitySign(expArg) === -1) return tLn(tZero());
  const hidden = hiddenBank(t, "negative");
  if (hidden) return hidden;
  // An infinity off the real axis: both parts infinite with no recorded direction ((1−i)/0 is ∞ − ∞i), or an imaginary one
  // ((−i)/0). Its ln is ∞ plus an angle the gates drop (ln((1−i)/0) read ∞ for ∞ − 0.785i, ln(−i/0) read ∞ for ∞ − 1.57i),
  // so the ln is refused. A real infinity keeps its ln (ln(−∞) = ∞ + πi).
  if (!hasVar(t) && !isUnverified(t) && !isExactUnsure(t) && !dependsOnUnverified(t) && (mayBeInfinite(t) || directionOf(t) !== null) && realInfinitySign(t) === null) {
    const dirT = directionOf(t);
    let offAxis = dirT !== null && ((dirT.quarter % 2) + 2) % 2 === 1;
    if (!offAxis && !dirT) {
      let vt: { re: number; im: number } | null = null;
      try {
        vt = evaluateReport(t).value;
      } catch {
        vt = null;
      }
      offAxis = !!vt && ((!Number.isFinite(vt.re) && !Number.isFinite(vt.im)) || (Number.isFinite(vt.re) && vt.re === 0 && !Number.isFinite(vt.im)));
    }
    if (offAxis) return refusedForSign(markUnverified(noteLn(E(ONE, E(E(ONE, t), ONE)), t)));
  }
  const node = tLnBuild(t);
  // A zero whose sign is not a proven +0, or −∞: the logarithm is ∞ with an angle.
  const kv = knownValue(t);
  const zero = (kv && kv.re === 0 && kv.im === 0) || isComplexZero(t) || unsignedZeros.has(t);
  if ((zero && certifiedZeroSign(t) !== 1) || realInfinitySign(t) === -1) angledLn.add(node);
  return node;
}

/** A computed zero of either sign (−sqrt(0)), which certifiedZeroSign does not name. */
function isKnownZero(t: Node): boolean {
  const kv = knownValue(t);
  return !!kv && kv.re === 0 && kv.im === 0 && !isComplexZero(t) && !unsignedZeros.has(t);
}

/** ln(−∞) − 2πi = +∞ − πi. The ln word of a negative infinity flips a lower bank up. */
function lowerNegInfLog(): Node {
  const plain = noteNonfinite(freshInput({ re: -Infinity, im: 0 }, "-inf"), -1);
  return tSub(tLn(plain), tMul(tTwo(), tMul(tI(), tPi())));
}

/** ln(−0) − 2πi = −∞ − πi. ln(−0 − 0i) is the lower bank of ln(−0). */
function lowerNegZeroLog(): Node {
  return tSub(tLn(freshInput({ re: -0, im: 0 }, "-0")), tMul(tTwo(), tMul(tI(), tPi())));
}

/**
 * clog of a signed infinity or a signed zero, where the ln word drops the bank.
 * −∞ with Im ≤ 0 is +∞ − πi. +∞ − 0i stays +∞ − 0i. +0 − 0i is −∞ − 0i.
 */
function annexInfinityLn(t: Node): Node | null {
  const v = t.type === "input" ? t.value : null;
  if (!v || Number.isNaN(v.re) || Number.isNaN(v.im)) return null;
  if (v.re === -Infinity && Number.isFinite(v.im) && (Object.is(v.im, -0) || v.im < 0)) return lowerNegInfLog();
  if (v.re === -Infinity && Number.isFinite(v.im) && v.im > 0) return tLn(noteNonfinite(freshInput({ re: -Infinity, im: 0 }, "-inf"), -1));
  if (v.re === Infinity && Object.is(v.im, -0)) return realInfinityImag(t, true);
  if (v.re === 0 && !Object.is(v.re, -0) && Object.is(v.im, -0)) return realInfinityImag(noteNonfinite(freshInput({ re: -Infinity, im: 0 }, "-inf"), -1), true);
  if (Object.is(v.re, -0) && Object.is(v.im, -0)) return lowerNegZeroLog();
  return null;
}

function tLnBuild(t: Node): Node {
  const annexLn = annexInfinityLn(t);
  if (annexLn) return annexLn;
  if (unsignedZeros.has(t)) return markMaybeInfinite(refuseUnsignedZero(), t);
  if (lowerBankCut(t)) {
    const m = belowCutMagnitude(t);
    // ln(−1 − 0i) is −iπ, with no ln 1 left to bound.
    if (m && provenInteger(m) === BigInt(1)) return onBank(tNeg(tLn(tMinusOne())));
    return m ? onBank(tSub(tLn(m), tMul(tI(), tPi()))) : markUnverified(noteLn(E(ONE, E(E(ONE, t), ONE)), t));
  }
  const plus = factsOf(t).builtFrom?.onePlus;
  const minus = factsOf(t).builtFrom?.oneMinus;
  // ln(1+x) = x − x²/2 + … . Keep the leading term once the next term is past 478 digits (decade ≤ −479).
  const plusScale = plus ? tinyScale(plus, SERIES_REL) : null;
  if (plus && plusScale !== null) {
    return markSeriesError(markSeries(noteDecade(rawMul(ONE, plus), plusScale), "series shortcut: the leading term, for |x| < 10^(−478)"), 2 * plusScale + 2);
  }
  const minusScale = minus ? tinyScale(minus, SERIES_REL) : null;
  if (minus && minusScale !== null) {
    return markSeriesError(markSeries(rawMul(tNeg(ONE), minus), "series shortcut: the leading term, for |x| < 10^(−478)"), 2 * minusScale + 2);
  }
  const node = noteLn(E(ONE, E(E(ONE, t), ONE)), t);
  const argErr = maxSeriesErrorExp(t);
  if (argErr !== undefined) {
    const expT = magnitudeExp(t);
    if (expT === null || expT <= argErr + 12) return markUnverified(node);
  }
  noteBuiltFrom(node, { lnArg: t });
  if (!isUnverified(t) && !isExactUnsure(t)) {
    const expArg = factsOf(t).builtFrom?.expArg;
    const eq = expArg ? exactRationalOf(expArg) : null;
    if (eq) learn(node, { rational: eq });
  }
  if (provenInteger(t) === BigInt(0)) {
    markInfiniteSource(node);
    bareSafe.add(node);
  } else if (certifiedZeroSign(t) !== null || isKnownZero(t)) {
    markInfiniteSource(node);
  }
  // ln of an imaginary infinity is not the real infinity the log word prints.
  if (oddDirection(t)) return markUnverified(markMaybeInfinite(node, t));
  const inner = plus ?? minus;
  if (inner) {
    const decade = decadeOf(inner);
    // ln(1±x) shares x's decade when that decade still fits. Past the cap, or an
    // underflow with no decade, the circuit prints 0 and that 0 is not certified.
    if (decade !== undefined && decade <= -8 && -decade + 48 <= 480) noteDecade(node, decade);
    else if (decade === undefined && (isLostTiny(inner) || hiddenUnderflow(inner))) noteLostTiny(node);
  }
  const logged = markMaybeInfinite(node, t);
  const argRange = rangeOf(t).re;
  const lip = argRange && argRange.lo > 0 ? 1 / argRange.lo : 0;
  if (!(lip > 0) || !Number.isFinite(lip)) return noteFn(logged, "ln", t);
  return noteFn(noteRealImage(logged, t, Math.log, lip, "negative"), "ln", t);
}

export const tE = memo(() => tagReal(programNode("e"), Math.E));

export const tZero = memo(() => tagReal(programNode("0"), 0));

/**
 * An exact 0 circuit without a certified real sign (`exp(−∞) − ln 1 = 0`).
 * Used for finite / (±∞i) and non-real / (±∞) so exact mode certifies 0 while
 * multiplying by −1 or negating does not certify a real −0.
 */
const unsignedZeros = new WeakSet<Node>();
const unsignedZero = memo(() => {
  const node = E(programNode("-inf"), ONE);
  unsignedZeros.add(node);
  return node;
});
export function isUnsignedZero(node: Node): boolean {
  return unsignedZeros.has(node);
}
export function refuseUnsignedZero(other?: Node): Node {
  const indet = naiveIndeterminate(programNode("-inf"));
  return markUnverified(other && hasVar(other) ? rawMul(indet, other) : indet);
}

/**
 * Odd functions and cos(x)−1 drop a relative x². That term is past 480 digits
 * only once |x| ≤ 10^(−241). exp(x)−1, ln(1+x), and sqrt(1+x)−1 drop a relative
 * x; at decade ≤ −479 (|x| < 10^(−478)) the dropped x²/2 term is marked via
 * markSeriesError so any cancellation exposing it stays refused. A larger argument
 * keeps the real circuit.
 */
const SERIES_ODD = -241;
/**
 * Sin keeps at most four odd powers. |x| ≤ 10^(−61) is the widest argument
 * whose next term is past 480 digits with those three corrections.
 */
const SERIES_POLY = -61;
/**
 * tan, tanh, arctan, and cos(x)−1 carry enough terms for about |x| ≤ 10^(−20).
 * A wider argument stays on the circuit rather than a truncated polynomial.
 */
const SERIES_WIDE = -20;
const SERIES_REL = -479;
/**
 * The odd tails (f(z) − z for sin, sinh, tan, tanh, asin, asinh, atan, atanh) are a ball over the
 * Taylor series of f with its own proved remainder for |z| ≤ 1/2 (ball-series.ts), so they apply from
 * |z| ≤ 10^(−8), not only from 10^(−20). The linear sinh and atanh shortcuts start at 10^(−6); the golden rows at 10^(−7) and
 * 5·10^(−7) keep their recorded bounds until that range is taken up.
 */
const SERIES_ODD_TAIL = -8;
const ODD_TAIL_FNS: ReadonlySet<string> = new Set(["sin3", "sinh3", "tan3", "tanh3", "atan3", "atanh3", "asin3", "asinh3"]);
const LEAD_NOTE = "series shortcut: the leading term, for |x| ≤ 10^(−241)";
const POLY_NOTE = "series shortcut: odd powers kept until the remainder is past the 480-digit cap";
const SMALL_NOTE = "series shortcut: the leading term z, for a small |z|";
const TAIL_NOTE = "series shortcut: tail";
function markSeries(node: Node, note: string): Node {
  return markSeriesShortcut(node, note);
}

/**
 * Record that `node` is the library's circuit for f(arg) (or x^y). Skips a node that
 * is the argument itself: a small-z shortcut returns its argument, and stamping f on
 * that node would make every other use of it decide as f. Skips leaves. A recognized
 * constant (0, π/2, ±1, ln 0) is not passed here.
 */
function noteFn(node: Node, fn: MeaningFn, arg: Node, y?: Node): Node {
  if (node === arg || node === y || node.type !== "eml") return node;
  return noteMeaning(node, fn, arg, y);
}

/** The note for a result whose circuit used a series shortcut. Null when it did not. */
export function seriesShortcutNote(root: Node): string | null {
  return seriesShortcutNoteFrom(root);
}

/** "recognized exactly" when the circuit used an exact recognition shortcut (see docs/shortcuts.md). */
export function recognizedNote(root: Node): string | null {
  return recognizedNoteFrom(root);
}

/** Decade of a real known to sit in one power of ten, or null when it might not. */
function tinyScale(node: Node, limit: number): number | null {
  const decade = decadeOf(node);
  if (decade !== undefined && decade <= limit) return decade;
  const dec = exactDecimalOf(node);
  if (dec && dec.n !== BigInt(0)) {
    const absN = dec.n < BigInt(0) ? -dec.n : dec.n;
    const decExp = absN.toString().length - 1 - dec.s;
    if (decExp <= limit) return decExp;
  }
  const known = approxValue(node);
  if (known && known.im === 0 && Number.isFinite(known.re) && known.re !== 0) {
    const decadeKnown = Math.floor(Math.log10(Math.abs(known.re)));
    if (decadeKnown > limit) return null;
    return decadeKnown;
  }
  // 3·10^(−45) is a product, so its range is a few ulps wide and not a point.
  const range = rangeOf(node);
  if (!range.re || !range.im || range.im.lo !== 0 || range.im.hi !== 0) return null;
  const lo = range.re.lo;
  const hi = range.re.hi;
  if (!Number.isFinite(lo) || !Number.isFinite(hi) || lo === 0 || hi === 0 || Math.sign(lo) !== Math.sign(hi)) return null;
  const dLo = Math.floor(Math.log10(Math.abs(lo)));
  const dHi = Math.floor(Math.log10(Math.abs(hi)));
  if (dLo !== dHi || dLo > limit) return null;
  return dLo;
}

function isOneNode(node: Node): boolean {
  if (provenInteger(node) === BigInt(1)) return true;
  const v = knownValue(node);
  return !!v && v.im === 0 && v.re === 1;
}

/**
 * cos(x) − 1 = −x²/2 + x⁴/24 − … . One term is past the 480-digit cap only for
 * |x| ≤ 10^(−241). Up to |x| ≤ 10^(−20) the even powers continue until the next
 * one is past that cap. A larger argument stays on the exp circuit.
 */
/** (2k)! for k = 1..13. 26! is 27 digits, inside the 40-digit integer builder. */
const COS_FACTORIAL = [
  "2",
  "24",
  "720",
  "40320",
  "3628800",
  "479001600",
  "87178291200",
  "20922789888000",
  "6402373705728000",
  "2432902008176640000",
  "1124000727777607680000",
  "620448401733239439360000",
  "403291461126605635584000000",
];

function cosMinusOne(a: Node, b: Node): Node | null {
  let arg: Node | undefined;
  let sign = 1;
  const cosA = factsOf(a).builtFrom?.cosArg;
  const cosB = factsOf(b).builtFrom?.cosArg;
  if (cosA && isOneNode(b)) {
    arg = cosA;
    sign = 1;
  } else if (cosB && isOneNode(a)) {
    arg = cosB;
    sign = -1;
  }
  const scale = arg ? tinyScale(arg, SERIES_WIDE) : null;
  if (!arg || scale === null) return null;
  const count = termCount(scale, COS_FACTORIAL.length);
  if (count === null) return null;
  // Negation of a float-sized 0 would become the −0 leaf. 10^(−400) is 0 in
  // float64 and a real decimal, so scale the square by −1 with the raw product.
  if (count === 1) {
    const halfSquare = tHalfOf(tMul(arg, arg));
    const series = sign > 0 ? rawMul(tNeg(ONE), halfSquare) : halfSquare;
    return noteSeriesMeaning(markSeries(noteDecade(series, scale * 2), "series shortcut: −x²/2, for |x| ≤ 10^(−241)"), sign > 0 ? "cosm1" : "negcosm1", arg);
  }
  let power = rawMul(arg, arg);
  let acc: Node | null = null;
  for (let k = 1; k <= count; k += 1) {
    const den = COS_FACTORIAL[k - 1];
    if (!den) return null;
    // Dividing the power by the factorial collapses once the power underflows
    // in the float range. Multiply by the reciprocal instead.
    const mag = rawMul(power, tInv(digitsToInteger(1, den)));
    // cos(x)−1 has sign (−1)^k. 1−cos flips that.
    const negative = sign > 0 ? k % 2 === 1 : k % 2 === 0;
    if (acc === null) acc = negative ? rawMul(tNeg(ONE), mag) : mag;
    else acc = retainSum(acc, mag, scale * 2, negative);
    if (k < count) power = rawMul(power, rawMul(arg, arg));
  }
  if (!acc) return null;
  // The powers and the lift are not the expression's cancellation.
  // cos(x)−1 leads with −x²/2. 1−cos leads with the opposite sign.
  const out = markSeries(
    noteTinyReal(shieldLift(acc, [arg]), scale * 2, tinyImage(arg, sign > 0 ? "minus-half-square" : "half-square")),
    "series shortcut: even powers kept until the remainder is past the 480-digit cap",
  );
  return noteSeriesMeaning(out, sign > 0 ? "cosm1" : "negcosm1", arg);
}

/** The circuit is chosen from the structural range of a and b. */
function expMinusOne(a: Node, b: Node): Node | null {
  const expA = factsOf(a).builtFrom?.expArg;
  if (expA && isOneNode(b)) {
    const scale = tinyScale(expA, SERIES_REL);
    if (scale !== null) {
      return markSeriesError(markSeries(noteDecade(rawMul(ONE, expA), scale), "series shortcut: the leading term, for |x| < 10^(−478)"), 2 * scale + 2);
    }
  }
  const expB = factsOf(b).builtFrom?.expArg;
  if (expB && isOneNode(a)) {
    const scale = tinyScale(expB, SERIES_REL);
    if (scale !== null) {
      return markSeriesError(markSeries(rawMul(tNeg(ONE), expB), "series shortcut: the leading term, for |x| < 10^(−478)"), 2 * scale + 2);
    }
  }
  return null;
}

function sqrtMinusOne(a: Node, b: Node): Node | null {
  const inner = factsOf(a).builtFrom?.sqrtArg;
  if (!inner || !isOneNode(b)) return null;
  const scale = tinyScale(inner, SERIES_REL);
  if (scale === null) return null;
  const half = tHalfOf(inner);
  return markSeriesError(markSeries(noteDecade(half, scale - 1), "series shortcut: x/2, for |x| < 10^(−478)"), 2 * scale + 2);
}

type ResidualFn =
  | "coshm1"
  | "negcoshm1"
  | "cosm1"
  | "negcosm1"
  | "expm1"
  | "expm2"
  | "sqrtm1"
  | "sqrtm2"
  | "sin3"
  | "sinh3"
  | "tan3"
  | "tanh3"
  | "atan3"
  | "atanh3"
  | "asin3"
  | "asinh3";

function partAtMost(iv: { lo: number; hi: number } | null | undefined, limit: number): boolean {
  return !!iv && Number.isFinite(iv.lo) && Number.isFinite(iv.hi) && Math.max(Math.abs(iv.lo), Math.abs(iv.hi)) <= limit;
}

/**
 * |z| < 10^limit from a product or quotient's structure (lowering.ts modulusBoundExp), for a
 * z whose float range underflowed. Only a shape choice: the tail's own ball proves its radius.
 */
function structurallyTiny(z: Node, limit: number): boolean {
  const b = modulusBoundExp(z);
  return b !== null && b.hi <= limit;
}

/** Both parts sit in [−10^(−20), 10^(−20)], or a recorded decade does and no part sticks out. */
function tinyResidualArg(z: Node, decadeLimit: number = SERIES_WIDE): boolean {
  // The odd tails' wider limit 10^d is held to 1.5·10^d, so the float a hair above the literal 1e-d is inside it.
  const top = decadeLimit === SERIES_WIDE ? 1e-20 : 1.5 * 10 ** decadeLimit;
  if (structurallyTiny(z, decadeLimit)) return true;
  const range = rangeOf(z);
  if (partAtMost(range.re, top) && partAtMost(range.im, top)) return true;
  const decade = decadeOf(z);
  if (decade === undefined || decade > decadeLimit) return false;
  if (range.re && !partAtMost(range.re, top)) return false;
  if (range.im && !(range.im.lo === 0 && range.im.hi === 0) && !partAtMost(range.im, top)) return false;
  return true;
}

/** Real exp and sqrt on decades −478..−20 keep the circuit that checks 109 and 266 already certify. */
function keepRealMidCircuit(z: Node): boolean {
  if (structurallyTiny(z, SERIES_REL - 1)) return false;
  // A product with i (i·69·10^(−480)) has a bound a few decades loose, and its imaginary part
  // cancels the real exp circuit at this size. Only a z not proven real leaves the circuit; the ball proves the tail.
  const loose = modulusBoundExp(z);
  if (loose && !loose.real && loose.hi <= SERIES_WIDE) return false;
  const im = rangeOf(z).im;
  if (im && (im.lo !== 0 || im.hi !== 0)) return false;
  return tinyScale(z, SERIES_REL) === null;
}

function overInt(z: Node, den: string): Node {
  return rawMul(z, tInv(digitsToInteger(1, den)));
}

function squareOf(z: Node): Node {
  return rawMul(z, z);
}

function cubeOf(z: Node): Node {
  return rawMul(squareOf(z), z);
}

function negMul(z: Node): Node {
  return rawMul(tNeg(ONE), z);
}

/** The first term of the tail, so the float lane is that size and not a folded zero. */
function tailLead(fn: ResidualFn, z: Node): Node {
  const halfSquare = tHalfOf(squareOf(z));
  const cube = cubeOf(z);
  switch (fn) {
    case "coshm1":
    case "negcosm1":
      return halfSquare;
    case "negcoshm1":
    case "cosm1":
      return negMul(halfSquare);
    case "expm1":
      return z;
    case "expm2":
      return halfSquare;
    case "sqrtm1":
      return tHalfOf(z);
    case "sqrtm2":
      return negMul(overInt(squareOf(z), "8"));
    case "sin3":
    case "asinh3":
      return negMul(overInt(cube, "6"));
    case "sinh3":
    case "asin3":
      return overInt(cube, "6");
    case "tan3":
    case "atanh3":
      return overInt(cube, "3");
    case "tanh3":
    case "atan3":
      return negMul(overInt(cube, "3"));
  }
}

function residualNode(fn: ResidualFn, z: Node): Node {
  return noteSeriesMeaning(markSeries(rawMul(freshOne(), tailLead(fn, z)), TAIL_NOTE), fn, z, undefined, true);
}

const ODD_TAIL: Partial<Record<"sin" | "sinh" | "tan" | "tanh" | "arctan" | "atanh" | "arcsin" | "asinh", ResidualFn>> = {
  sin: "sin3",
  sinh: "sinh3",
  tan: "tan3",
  tanh: "tanh3",
  arctan: "atan3",
  atanh: "atanh3",
  arcsin: "asin3",
  asinh: "asinh3",
};

function residualOf(node: Node): { fn: ResidualFn; z: Node } | null {
  const built = factsOf(node).builtFrom;
  if (built?.coshArg && built.coshArg !== node) return { fn: "coshm1", z: built.coshArg };
  if (built?.cosArg && built.cosArg !== node) return { fn: "cosm1", z: built.cosArg };
  if (built?.expArg && built.expArg !== node) return { fn: "expm1", z: built.expArg };
  if (built?.sqrtArg && built.sqrtArg !== node) return { fn: "sqrtm1", z: built.sqrtArg };
  for (const m of seriesMeaningsOf(node)) {
    if (m.exclusive) continue;
    const fn = m.fn === "sin" || m.fn === "sinh" || m.fn === "tan" || m.fn === "tanh" || m.fn === "arctan" || m.fn === "atanh" || m.fn === "arcsin" || m.fn === "asinh" ? ODD_TAIL[m.fn] : undefined;
    if (fn && m.arg !== node) return { fn, z: m.arg };
  }
  // Complex tiny arguments never take the real series mark. The function note still
  // names f and z, so tanh(i·10^(−300)) − i·10^(−300) is the same tail.
  for (const m of meaningsOf(node)) {
    const fn = m.fn === "sin" || m.fn === "sinh" || m.fn === "tan" || m.fn === "tanh" || m.fn === "atan" || m.fn === "atanh" || m.fn === "asin" || m.fn === "asinh" ? ODD_TAIL[m.fn === "atan" ? "arctan" : m.fn === "asin" ? "arcsin" : m.fn] : undefined;
    if (fn && m.arg !== node) return { fn, z: m.arg };
  }
  return null;
}

function leadMatches(hit: { fn: ResidualFn; z: Node }, lead: Node): boolean {
  const one = hit.fn === "coshm1" || hit.fn === "cosm1" || hit.fn === "expm1" || hit.fn === "sqrtm1";
  return one ? isOneNode(lead) : sameExactArg(hit.z, lead);
}

function exactZeroArg(z: Node): boolean {
  return provenInteger(z) === BigInt(0) || certifiedZeroSign(z) !== null;
}

function admitResidual(hit: { fn: ResidualFn; z: Node }): boolean {
  if (isLostTiny(hit.z) && decadeOf(hit.z) === undefined && !structurallyTiny(hit.z, SERIES_WIDE)) return false;
  if (!tinyResidualArg(hit.z, ODD_TAIL_FNS.has(hit.fn) ? SERIES_ODD_TAIL : SERIES_WIDE)) return false;
  if ((hit.fn === "expm1" || hit.fn === "sqrtm1") && keepRealMidCircuit(hit.z)) return false;
  return true;
}

function sameRealDecimal(a: Node, b: Node): boolean {
  if (a === b) return true;
  const da = exactDecimalOf(a);
  const db = exactDecimalOf(b);
  if (!da || !db || da.n === BigInt(0) || db.n === BigInt(0)) return false;
  return da.n * BigInt(10) ** BigInt(db.s) === db.n * BigInt(10) ** BigInt(da.s);
}

function intQuotientOf(node: Node): { n: bigint; d: bigint } | null {
  if (isSeriesShortcut(node) || isUnverified(node) || isExactUnsure(node)) return null;
  const ops = divOperands.get(node);
  if (!ops) return null;
  const n = provenInteger(ops.num);
  const d = provenInteger(ops.den);
  if (n === undefined || d === undefined || n === BigInt(0) || d === BigInt(0)) return null;
  return { n, d };
}

function sameExactArg(a: Node, b: Node): boolean {
  if (a === b) return true;
  if (sameRealDecimal(a, b)) return true;
  const ga = exactGaussianOf(a);
  const gb = exactGaussianOf(b);
  if (ga && gb && (ga.re.n !== BigInt(0) || ga.im.n !== BigInt(0))) {
    return ga.re.n === gb.re.n && ga.re.d === gb.re.d && ga.im.n === gb.im.n && ga.im.d === gb.im.d;
  }
  const qa = intQuotientOf(a);
  const qb = intQuotientOf(b);
  if (qa && qb) return qa.n * qb.d === qb.n * qa.d;
  return false;
}

function negSourceOf(n: Node): Node | undefined {
  const built = factsOf(n).builtFrom;
  return built?.negOf ?? built?.negationOf;
}

function oppositeExactArg(a: Node, b: Node): boolean {
  const na = negSourceOf(a);
  if (na && !exactZeroArg(a) && !exactZeroArg(b) && sameExactArg(na, b)) return true;
  const nb = negSourceOf(b);
  if (nb && !exactZeroArg(a) && !exactZeroArg(b) && sameExactArg(a, nb)) return true;
  const da = exactDecimalOf(a);
  const db = exactDecimalOf(b);
  if (da && db && da.n !== BigInt(0) && db.n !== BigInt(0)) {
    return da.n * BigInt(10) ** BigInt(db.s) === -db.n * BigInt(10) ** BigInt(da.s);
  }
  const ga = exactGaussianOf(a);
  const gb = exactGaussianOf(b);
  if (ga && gb && (ga.re.n !== BigInt(0) || ga.im.n !== BigInt(0))) {
    return ga.re.n === -gb.re.n && ga.re.d === gb.re.d && ga.im.n === -gb.im.n && ga.im.d === gb.im.d;
  }
  const qa = intQuotientOf(a);
  const qb = intQuotientOf(b);
  if (qa && qb) return qa.n * qb.d === -qb.n * qa.d;
  return false;
}

/** lead is the exact half of arg, as a written x/2 beside sqrt(1+x)−1. */
function halfOfDecimal(arg: Node, lead: Node): boolean {
  const da = exactDecimalOf(arg);
  const db = exactDecimalOf(lead);
  if (!da || !db || da.n === BigInt(0) || db.n === BigInt(0)) return false;
  return da.n * BigInt(10) ** BigInt(db.s) === BigInt(2) * db.n * BigInt(10) ** BigInt(da.s);
}

function isHalfOfArg(arg: Node, lead: Node): boolean {
  if (halfOfDecimal(arg, lead)) return true;
  const div = divOperands.get(lead);
  if (div && provenInteger(div.den) === BigInt(2) && sameExactArg(div.num, arg)) return true;
  const ga = exactGaussianOf(arg);
  const gb = exactGaussianOf(lead);
  if (ga && gb && (ga.re.n !== BigInt(0) || ga.im.n !== BigInt(0))) {
    const two = BigInt(2);
    return ga.re.n * gb.re.d === two * gb.re.n * ga.re.d && ga.im.n * gb.im.d === two * gb.im.n * ga.im.d;
  }
  const qa = intQuotientOf(arg);
  const qb = intQuotientOf(lead);
  if (qa && qb) return qa.n * qb.d === BigInt(2) * qb.n * qa.d;
  return false;
}

function isNegHalfOfArg(arg: Node, lead: Node): boolean {
  const negA = negSourceOf(arg);
  if (negA && isHalfOfArg(negA, lead)) return true;
  const negL = negSourceOf(lead);
  if (negL && isHalfOfArg(arg, negL)) return true;
  const div = divOperands.get(lead);
  if (div && provenInteger(div.den) === BigInt(2) && oppositeExactArg(div.num, arg)) return true;
  const da = exactDecimalOf(arg);
  const db = exactDecimalOf(lead);
  if (da && db && da.n !== BigInt(0) && db.n !== BigInt(0)) {
    return da.n * BigInt(10) ** BigInt(db.s) === BigInt(-2) * db.n * BigInt(10) ** BigInt(da.s);
  }
  const ga = exactGaussianOf(arg);
  const gb = exactGaussianOf(lead);
  if (ga && gb && (ga.re.n !== BigInt(0) || ga.im.n !== BigInt(0))) {
    const m2 = BigInt(-2);
    return ga.re.n * gb.re.d === m2 * gb.re.n * ga.re.d && ga.im.n * gb.im.d === m2 * gb.im.n * ga.im.d;
  }
  const qa = intQuotientOf(arg);
  const qb = intQuotientOf(lead);
  if (qa && qb) return qa.n * qb.d === BigInt(-2) * qb.n * qa.d;
  return false;
}

/**
 * Second-order tail candidate from an existing first-order residual:
 * (exp(z) − 1) -> expm2(z) and (sqrt(1 + z) − 1) -> sqrtm2(z).
 * Keeps real sqrt on decades −259..−20 on its original circuit (check 100),
 * and covers every complex, imaginary, or past-cap argument.
 */
function secondResidualOf(node: Node): { fn: "expm2" | "sqrtm2"; z: Node } | null {
  for (const m of seriesMeaningsOf(node)) {
    if (!m.exclusive) continue;
    if (m.fn === "expm1" && m.arg !== node) return { fn: "expm2", z: m.arg };
    if (m.fn === "sqrtm1" && m.arg !== node) return { fn: "sqrtm2", z: m.arg };
  }
  const sub = subOperandsOf(node);
  if (sub && isOneNode(sub.right)) {
    const built = factsOf(sub.left).builtFrom;
    if (built?.expArg && built.expArg !== sub.left && tinyResidualArg(built.expArg)) {
      if (!keepRealMidCircuit(built.expArg) || tinyScale(built.expArg, -240) !== null) return { fn: "expm2", z: built.expArg };
    }
    if (built?.sqrtArg && built.sqrtArg !== sub.left && tinyResidualArg(built.sqrtArg)) {
      if (!keepRealMidCircuit(built.sqrtArg) || tinyScale(built.sqrtArg, -260) !== null) return { fn: "sqrtm2", z: built.sqrtArg };
    }
  }
  return null;
}

function secondLeadMatches(hit: { fn: "expm2" | "sqrtm2"; z: Node }, lead: Node, add: boolean): boolean {
  if (hit.fn === "expm2") return add ? oppositeExactArg(hit.z, lead) : sameExactArg(hit.z, lead);
  return add ? isNegHalfOfArg(hit.z, lead) : isHalfOfArg(hit.z, lead);
}

function admitSecondResidual(z: Node): boolean {
  if (isLostTiny(z) && decadeOf(z) === undefined && !structurallyTiny(z, SERIES_WIDE)) return false;
  return tinyResidualArg(z);
}

/**
 * An exclusive tail whose next term is cancelled again (e.g. expm2(z) − z²/2,
 * sqrtm2(z) + z²/8, sin3(z) + z³/6) exposes a deeper term the gates do not hold.
 * Refusing keeps the tail in the circuit so the gates are not offered as a word.
 */
function cancelledExclusiveLead(node: Node, lead: Node, add = false): boolean {
  for (const m of seriesMeaningsOf(node)) {
    if (!m.exclusive) continue;
    const fn = m.fn;
    if (
      fn !== "coshm1" &&
      fn !== "negcoshm1" &&
      fn !== "cosm1" &&
      fn !== "negcosm1" &&
      fn !== "expm1" &&
      fn !== "expm2" &&
      fn !== "sqrtm1" &&
      fn !== "sqrtm2" &&
      fn !== "sin3" &&
      fn !== "sinh3" &&
      fn !== "tan3" &&
      fn !== "tanh3" &&
      fn !== "atan3" &&
      fn !== "atanh3" &&
      fn !== "asin3" &&
      fn !== "asinh3"
    ) {
      continue;
    }
    const head = tailLead(fn, m.arg);
    if (add ? oppositeExactArg(head, lead) : sameExactArg(head, lead)) return true;
    if (fn === "sqrtm1" && (add ? isNegHalfOfArg(m.arg, lead) : isHalfOfArg(m.arg, lead))) return true;
  }
  return false;
}

/** Not a value, and not a word: the gates are the cancelled lead, which loads as 0. */
function withheldTail(tail: Node): Node {
  return markExactUnsure(rawMul(freshOne(), tail));
}

/**
 * f(z) − L_f(z) for a tiny z: a fresh tail node. The leading 1 or z cancels in the
 * builder, and the ball encloses the tail (ball-series.ts, exclusive). Real cos stays
 * on cosMinusOne. Real exp and sqrt above decade −479 stay on their old circuits;
 * subtracting z or z/2 promotes expm1 -> expm2 and sqrtm1 -> sqrtm2.
 */
function seriesMinusLead(a: Node, b: Node): Node | null {
  const secDirect = secondResidualOf(a);
  if (secDirect && secondLeadMatches(secDirect, b, false) && admitSecondResidual(secDirect.z)) {
    return exactZeroArg(secDirect.z) ? tZero() : residualNode(secDirect.fn, secDirect.z);
  }
  const secFlipped = secondResidualOf(b);
  if (secFlipped && secondLeadMatches(secFlipped, a, false) && admitSecondResidual(secFlipped.z)) {
    return exactZeroArg(secFlipped.z) ? tZero() : tNeg(residualNode(secFlipped.fn, secFlipped.z));
  }
  // exp(z) − (1 + z) and (1 + z) − exp(z) (and the 1 − z mirror).
  const expA = factsOf(a).builtFrom?.expArg;
  const plusB = factsOf(b).builtFrom?.onePlus;
  const minusB = factsOf(b).builtFrom?.oneMinus;
  if (expA && expA !== a && admitSecondResidual(expA) && (!keepRealMidCircuit(expA) || tinyScale(expA, -240) !== null)) {
    if ((plusB && sameExactArg(expA, plusB)) || (minusB && oppositeExactArg(expA, minusB))) {
      return exactZeroArg(expA) ? tZero() : residualNode("expm2", expA);
    }
  }
  const expB = factsOf(b).builtFrom?.expArg;
  const plusA = factsOf(a).builtFrom?.onePlus;
  const minusA = factsOf(a).builtFrom?.oneMinus;
  if (expB && expB !== b && admitSecondResidual(expB) && (!keepRealMidCircuit(expB) || tinyScale(expB, -240) !== null)) {
    if ((plusA && sameExactArg(expB, plusA)) || (minusA && oppositeExactArg(expB, minusA))) {
      return exactZeroArg(expB) ? tZero() : tNeg(residualNode("expm2", expB));
    }
  }
  if (cancelledExclusiveLead(a, b, false)) return withheldTail(a);
  if (cancelledExclusiveLead(b, a, false)) return withheldTail(b);
  const direct = residualOf(a);
  if (direct && leadMatches(direct, b) && admitResidual(direct)) {
    // Every term of the tail is 0. A series node is not a certified zero, and
    // acosh(cos(0)) then marks the radical unverified.
    return exactZeroArg(direct.z) ? tZero() : residualNode(direct.fn, direct.z);
  }
  const flipped = residualOf(b);
  if (!flipped || !leadMatches(flipped, a) || !admitResidual(flipped)) return null;
  if (exactZeroArg(flipped.z)) return tZero();
  if (flipped.fn === "coshm1") return residualNode("negcoshm1", flipped.z);
  if (flipped.fn === "cosm1") return residualNode("negcosm1", flipped.z);
  return tNeg(residualNode(flipped.fn, flipped.z));
}

/**
 * f(−z) + L_f(z) for a tiny z (e.g. exp(−z) − 1 + z, sqrt(1 − z) − 1 + z/2, sin(−z) + z).
 */
function seriesPlusLead(a: Node, b: Node): Node | null {
  const secA = secondResidualOf(a);
  if (secA && secondLeadMatches(secA, b, true) && admitSecondResidual(secA.z)) {
    return exactZeroArg(secA.z) ? tZero() : residualNode(secA.fn, secA.z);
  }
  const secB = secondResidualOf(b);
  if (secB && secondLeadMatches(secB, a, true) && admitSecondResidual(secB.z)) {
    return exactZeroArg(secB.z) ? tZero() : residualNode(secB.fn, secB.z);
  }
  if (cancelledExclusiveLead(a, b, true)) return withheldTail(a);
  if (cancelledExclusiveLead(b, a, true)) return withheldTail(b);
  const oddAdd = (fnNode: Node, lead: Node): Node | null => {
    const hit = residualOf(fnNode);
    if (!hit) return null;
    const isOne = hit.fn === "coshm1" || hit.fn === "cosm1" || hit.fn === "expm1" || hit.fn === "sqrtm1";
    if (isOne || !oppositeExactArg(hit.z, lead) || !admitResidual(hit)) return null;
    return exactZeroArg(hit.z) ? tZero() : residualNode(hit.fn, hit.z);
  };
  return oddAdd(a, b) ?? oddAdd(b, a);
}

/**
 * Constant substitution. A closed constant with a shortest known word
 * (best-known.json) uses it when the word is shorter than the ordinary circuit
 * and does not add a dependence on ln 0 = −∞: 1/2 is the K 35 circuit without
 * ln 0, so it may take the K 31 strict word but not the K 29 word that logs 0.
 */
const ln0Memo = new WeakMap<Node, boolean>();

function touchesLn0(node: Node): boolean {
  const known = ln0Memo.get(node);
  if (known !== undefined) return known;
  let touched = true;
  try {
    touched = evaluateReport(node).touchedLn0;
  } catch {
    touched = true;
  }
  ln0Memo.set(node, touched);
  return touched;
}

function preferShorter(generic: Node, candidate: Node | null): Node {
  if (!candidate || candidate === generic) return generic;
  if (circuitStats(candidate).rpnLength >= circuitStats(generic).rpnLength) return generic;
  if (touchesLn0(candidate) && !touchesLn0(generic)) return generic;
  return candidate;
}

/** The shortest of these words that preferShorter accepts over `generic`, or null. */
function shortestWord(generic: Node, ids: readonly string[]): Node | null {
  const length = (id: string) => SHORT_PROGRAMS[id]?.length ?? Number.POSITIVE_INFINITY;
  const sorted = ids.filter((id) => Object.hasOwn(SHORT_PROGRAMS, id)).sort((x, y) => length(x) - length(y));
  for (const id of sorted) {
    const word = programNode(id);
    if (preferShorter(generic, word) === word) return word;
  }
  return null;
}

/** A closed operand: no input leaf, no variable, no series shortcut. Only those fold. */
function closedConstant(node: Node): boolean {
  return node.type !== "input" && node.type !== "var" && maxSeriesErrorExp(node) === undefined && provenFinite(node);
}

/**
 * Small exact integers combined by + − × are that integer: 5 − 7 was the K 147
 * subtraction circuit and −2 is a K 25 word. A zero is left to the ordinary
 * builders, which keep its sign, and so is any integer the library is building.
 */
function foldSmallInts(op: "add" | "sub" | "mul", a: Node, b: Node, generic: Node): Node {
  if (buildingInteger() || !closedConstant(a) || !closedConstant(b)) return generic;
  const ia = provenInteger(a);
  const ib = provenInteger(b);
  if (ia === undefined || ib === undefined) return generic;
  // A product of two nonzero integers with either past ±64 is past ±64: do not multiply huge ones to see that.
  const big = (v: bigint) => v > BigInt(64) || v < BigInt(-64);
  if (op === "mul" && ia !== BigInt(0) && ib !== BigInt(0) && (big(ia) || big(ib))) return generic;
  const value = op === "add" ? ia + ib : op === "sub" ? ia - ib : ia * ib;
  if (value === BigInt(0) || value < BigInt(-64) || value > BigInt(64)) return generic;
  return preferShorter(generic, integerNode(Number(value)));
}

/** Quotients of small integers with a stored word, and the stricter word that avoids ln 0. */
const QUOTIENT_WORDS: Readonly<Record<string, readonly string[]>> = {
  "1/2": ["1/2", "1/2-strict", "1/2-alt"],
  "-1/2": ["-1/2", "-1/2-strict"],
  "1/3": ["1/3", "1/3-strict"],
  "-1/3": ["-1/3"],
  "2/3": ["2/3"],
  "3/2": ["3/2", "3/2-strict"],
  "-3/2": ["-3/2", "-3/2-strict"],
  "5/2": ["5/2"],
  "-5/2": ["-5/2"],
  "-2/3": ["-2/3", "-2/3-strict"],
  "-5/3": ["-5/3"],
};

function gcd(x: bigint, y: bigint): bigint {
  let p = x < BigInt(0) ? -x : x;
  let q = y < BigInt(0) ? -y : y;
  while (q !== BigInt(0)) [p, q] = [q, p % q];
  return p;
}

function quotientWord(a: Node, b: Node, generic: Node): Node {
  if (!closedConstant(a) || !closedConstant(b)) return generic;
  if (provenInteger(a) === BigInt(1) && b === tE()) {
    const word = shortestWord(generic, ["1/e", "1/e-strict"]);
    return word ? tagReal(word, 1 / Math.E) : generic;
  }
  const ia = provenInteger(a);
  const ib = provenInteger(b);
  if (ia === undefined || ib === undefined || ib === BigInt(0)) return generic;
  const g = gcd(ia, ib);
  let n = ia / g;
  let d = ib / g;
  if (d < BigInt(0)) {
    n = -n;
    d = -d;
  }
  const ids = QUOTIENT_WORDS[`${n}/${d}`];
  if (!ids) return generic;
  const word = shortestWord(generic, ids);
  // The word takes the facts the ordinary quotient derives from a and b.
  return word ? derive("div", tagRatio(word, n, d), a, b) : generic;
}

/** A word for n/d in lowest terms. Over a power of two the float is exact. */
function tagRatio(word: Node, n: bigint, d: bigint): Node {
  const value = Number(n) / Number(d);
  return (d & (d - BigInt(1))) === BigInt(0) ? tagExact(word, { re: value, im: 0 }) : tagReal(word, value);
}

/** ±iπ and ±2πi words, by the recorded multiple of πi. */
const ANGLE_WORDS: Readonly<Record<string, readonly string[]>> = {
  "1": ["ipi", "ipi-strict"],
  "-1": ["-ipi", "-ipi-strict"],
  "2": ["2ipi"],
  "-2": ["-2ipi"],
};

/**
 * A value the compiler has recorded exactly, as a multiple of πi (angle fact) or as a
 * rational (rational or decimal fact), takes its stored word under the preferShorter
 * policy, however it was spelled: 2*pi*i was K 199, pi*i K 165, 1/3−1 K 47.
 * The word carries the same exact fact, so later rules still see the value.
 * The parser applies it to each subexpression the user wrote (parse.ts foldAst), never
 * inside a library builder: tan(π/2) builds exp(2i·π/2), and swapping that iπ for its
 * word turned "near a pole" into an indeterminate form.
 */
export function constantWord(generic: Node): Node {
  if (isUnverified(generic) || isExactUnsure(generic) || maxSeriesErrorExp(generic) !== undefined) return generic;
  // A recognized result (cos((2/3)·π) is −1/2) keeps its own node: the word is shared,
  // and the "recognized exactly" note belongs to this circuit.
  if (isRecognized(generic)) return generic;
  const angle = factsOf(generic).angle;
  if (angle && angle.unit === "imag" && angle.q.d === BigInt(1)) {
    const ids = ANGLE_WORDS[angle.q.n.toString()];
    const word = ids ? shortestWord(generic, ids) : null;
    if (!word) return generic;
    tagNear(word, { re: 0, im: Number(angle.q.n) * Math.PI });
    return learn(word, { angle });
  }
  const rational = exactRationalOf(generic);
  if (rational && rational.d !== BigInt(1)) {
    const ids = QUOTIENT_WORDS[`${rational.n}/${rational.d}`];
    const word = ids ? shortestWord(generic, ids) : null;
    if (!word) return generic;
    tagRatio(word, rational.n, rational.d);
    return learn(word, { rational });
  }
  return generic;
}

export function tSub(a: Node, b: Node): Node {
  return foldSmallInts("sub", a, b, tSubBuild(a, b, true));
}

/**
 * The subtraction the library uses inside a formula whose later arithmetic needs
 * the whole exp circuit. The exclusive tail's lead is only the first term, and
 * (e^{2t}−1)/(e^{2t}+1) turns that missing square into a real part.
 */
function subGates(a: Node, b: Node): Node {
  return foldSmallInts("sub", a, b, tSubBuild(a, b, false));
}

function tSubBuild(a: Node, b: Node, residual: boolean): Node {
  const zeros = signedZeroSum(a, b, true);
  if (zeros) return zeros;
  const series = cosMinusOne(a, b) ?? (residual ? seriesMinusLead(a, b) : null) ?? expMinusOne(a, b) ?? sqrtMinusOne(a, b);
  if (series) return derive("sub", markMaybeInfinite(series, a, b), a, b);
  const node = domainSub(a, b);
  if (isOneNode(a)) noteBuiltFrom(node, { oneMinus: b });
  return derive("sub", markMaybeInfinite(node, a, b), a, b);
}

export function tNeg(b: Node): Node {
  const out = tNegCore(b);
  if (out !== b) carryModulusNeg(out, b);
  return out;
}

function tNegCore(b: Node): Node {
  if (imagAxisZeros.has(b)) return imagAxisZero(complexImagSign(b) !== -1);
  if (unsignedZeros.has(b)) return b;
  const dir = directionOf(b);
  if (dir) {
    if (bareSafeInfinity(b)) bareSafe.add(dir.magnitude);
    return rememberDirection(dir.magnitude, dir.quarter + 2);
  }
  const out = tNegBuild(b);
  const recorded = realSigns.get(b);
  if (recorded !== undefined && out !== b && certifiedZeroSign(out) === null) noteRealSign(out, recorded === 1 ? -1 : 1);
  const pole = poleSigns.get(b);
  if (pole !== undefined && out !== b) {
    notePoleSign(out, pole === 1 ? -1 : 1);
    if (bareSafe.has(b)) bareSafe.add(out);
  }
  if (out !== b && bareSafe.has(b)) bareSafe.add(out);
  return out;
}

function tNegBuild(b: Node): Node {
  const generic = derive("neg", domainNeg(b), b);
  if (b === tE()) {
    const word = shortestWord(generic, ["-e", "-e-strict"]);
    return word ? tagReal(word, -Math.E) : generic;
  }
  // −ln 2 is a K 27 word; negating the ln 2 word is K 39.
  if (b === programNode("ln2")) {
    const word = shortestWord(generic, ["-ln2"]);
    return word ? tagReal(word, -Math.LN2) : generic;
  }
  // −2 and −3 are words (K 25, K 35); negating 2 or 3 is K 33 and K 43.
  if (!buildingInteger() && closedConstant(b)) {
    const int = provenInteger(b);
    if (int !== undefined && int !== BigInt(0) && int >= BigInt(-64) && int <= BigInt(64)) return preferShorter(generic, integerNode(-Number(int)));
  }
  return generic;
}

function largeRealSum(a: Node, b: Node): Node | null {
  const da = decadeOf(a);
  const db = decadeOf(b);
  if (da === undefined || db === undefined || Math.abs(da - db) > 24) return null;
  const k = Math.max(da, db);
  if (k < 300) return null;
  const scale = pow10(k);
  const node = rawMul(scale, domainAdd(rawDiv(a, scale), rawDiv(b, scale)));
  return noteDecade(node, k);
}

export function tAdd(a: Node, b: Node): Node {
  return foldSmallInts("add", a, b, tAddBuild(a, b));
}

function tAddBuild(a: Node, b: Node): Node {
  const zeros = signedZeroSum(a, b, false);
  if (zeros) return zeros;
  const cancelled = sumOfNegation(a, b);
  if (cancelled) return cancelled;
  const series = seriesPlusLead(a, b);
  if (series) return derive("add", markMaybeInfinite(series, a, b), a, b);
  const large = largeRealSum(a, b);
  if (large) return derive("add", markMaybeInfinite(large, a, b), a, b);
  const node = domainAdd(a, b);
  if (isOneNode(a)) noteBuiltFrom(node, { onePlus: b });
  else if (isOneNode(b)) noteBuiltFrom(node, { onePlus: a });
  return derive("add", node, a, b);
}

/**
 * The user's a + b. The add word rotates through ln, so ±∞ beside a finite term
 * can print a pure imaginary infinity. When that number is not the real infinity
 * the sum must be, exact mode says it could not verify. A float NaN stays undefined.
 */
export function userAdd(a: Node, b: Node): Node {
  return userSum(a, b, false);
}

/** The user's a − b. Same refusal as userAdd. */
export function userSub(a: Node, b: Node): Node {
  return userSum(a, b, true);
}

/** The user's −b keeps b's exact decimal via derive("neg", ...). */
export function userNeg(b: Node): Node {
  return tNeg(b);
}

/**
 * Classify, then build. The add circuit is the same node as ln of a zero argument,
 * and building it overwrites that range. Reading ln(0) afterwards would miss −∞.
 */
function userSum(a: Node, b: Node, sub: boolean): Node {
  const errA = maxSeriesErrorExp(a);
  const errB = maxSeriesErrorExp(b);
  const inheritedErr = errA !== undefined && errB !== undefined ? Math.max(errA, errB) : (errA ?? errB);
  const node = userSumBuild(a, b, sub);
  // Preserve crude series-shortcut error bounds even if algebraic cancellation (e.g. a − (a + c) → −c)
  // dropped the shortcut node from the resulting DAG.
  // An operand passed straight through (a + 0, 0 + a) already carries its own bounds in
  // its gates. Marking its top node would widen it, here and wherever else it is held:
  // asin(10^(−240))^3 + 0 read "|Re| < 10^−718" instead of 1×10^−720.
  // An exclusive tail is the function, not a dropped term: the operand's crude bound would
  // hide the tail (tan(10^(−300)) − 10^(−300) is 10^(−901), under the cubic error mark).
  const passed = node === a || node === b;
  const built = factsOf(node).builtFrom;
  const underNeg = built?.negationOf ?? built?.negOf;
  const exclusiveTail =
    seriesMeaningsOf(node).some((m) => m.exclusive) || (!!underNeg && seriesMeaningsOf(underNeg).some((m) => m.exclusive));
  if (inheritedErr !== undefined && !passed && !exclusiveTail) markSeriesError(node, inheritedErr);
  if (!isUnverified(node) && !isExactUnsure(node)) {
    const exact = exactRationalOf(node);
    const f = factsOf(node);
    if (exact && exact.n === BigInt(0) && f.decimal !== null && f.rational !== null && provenInteger(node) === undefined) {
      markExactInt(node, BigInt(0));
    }
  }
  return node;
}

/** a ± b is an exact real 0 when both are the same recorded multiple of π. */
function angleDifferenceIsZero(a: Node, b: Node, sub: boolean): boolean {
  const left = factsOf(a).angle;
  const right = factsOf(b).angle;
  // πi − πi is +0i (Annex G.5.2), not a real +0. Folding that unit to tZero()
  // made 1/(πi−πi) certify +∞ on the key routes. Leave πi on the circuit.
  if (!left || !right || left.unit !== "real" || right.unit !== "real") return false;
  const sign = sub ? BigInt(-1) : BigInt(1);
  return left.q.n * right.q.d + sign * right.q.n * left.q.d === BigInt(0);
}

function axisQuarterOf(node: Node): number | null {
  const dir = directionOf(node);
  if (dir) return ((dir.quarter % 4) + 4) % 4;
  const sign = realInfinitySign(node);
  if (sign === 1) return 0;
  if (sign === -1) return 2;
  return null;
}

/** One real-axis infinity and one imaginary-axis infinity. */
function mixedAxisInfinities(a: Node, b: Node): boolean {
  const qa = axisQuarterOf(a);
  const qb = axisQuarterOf(b);
  if (qa === null || qb === null) return false;
  return qa % 2 !== qb % 2;
}

/** Componentwise sum of a real-axis infinity and an imaginary-axis infinity. */
function axisSumInput(a: Node, b: Node, sub: boolean): Node | null {
  if (!mixedAxisInfinities(a, b)) return null;
  const coords = (q: number): { re: number; im: number } => {
    if (q === 0) return { re: Infinity, im: 0 };
    if (q === 1) return { re: 0, im: Infinity };
    if (q === 2) return { re: -Infinity, im: 0 };
    return { re: 0, im: -Infinity };
  };
  const qa = axisQuarterOf(a);
  const qb = axisQuarterOf(b);
  if (qa === null || qb === null) return null;
  const va = coords(qa);
  const vb = coords(qb);
  const re = va.re + (sub ? -vb.re : vb.re);
  const im = va.im + (sub ? -vb.im : vb.im);
  if (Number.isNaN(re) || Number.isNaN(im)) return null;
  const leaf = freshInput({ re, im }, "inf");
  explicitImagOnInf.add(leaf);
  return noteNonfinite(leaf, re === -Infinity ? -1 : 1);
}

/**
 * One part of a finite operand glued beside an infinity. `v` is the double to print (null: no
 * usable value, e.g. a nonzero part that rounds to 0). `exact` says the double IS the value, so
 * it may be added to or cancelled against another part.
 */
type ReadPart = { v: number | null; exact: boolean };

const exactZeroPart: ReadPart = { v: 0, exact: true };

function readRational(q: { n: bigint; d: bigint }): ReadPart {
  const v = Number(q.n) / Number(q.d);
  if (!Number.isFinite(v) || (v === 0 && q.n !== BigInt(0))) return { v: null, exact: false };
  let m = v;
  let k = 0;
  while (!Number.isInteger(m) && k < 1100) {
    m *= 2;
    k += 1;
  }
  return { v, exact: Number.isInteger(m) && BigInt(m) * q.d === q.n << BigInt(k) };
}

/** Componentwise sum of two read parts. Two nonzero parts must both be exact and add exactly. */
function addReadParts(l: ReadPart, r: ReadPart, sign: 1 | -1): ReadPart {
  if (l.v === null || r.v === null) return { v: null, exact: false };
  if (r.v === 0 && r.exact) return l;
  if (l.v === 0 && l.exact) return { v: sign * r.v, exact: r.exact };
  const s = l.exact && r.exact ? exactFloatSum(l.v, sign * r.v) : null;
  return s === null ? { v: null, exact: false } : { v: s, exact: true };
}

/**
 * The value of a finite operand that is glued beside an infinity, or null. Only a recorded exact
 * value counts: one, a unit, or an exact rational / Gaussian. A float evaluation does not.
 * (1+i)^2/(2i) − 1 is exactly 0, but its float reading is −6.66×10^−16i, and a part read from that
 * would be printed beside the infinity as if it were the value.
 */
function exactReadOf(node: Node): { re: ReadPart; im: ReadPart } | null {
  // A node recorded as infinite is never a finite operand: (10^400 − i) − (1/0)·i has an infinite
  // imaginary part that its sum of arms would not show.
  if (isNonfiniteNode(node)) return null;
  if (isUnverified(node) || isExactUnsure(node)) return null;
  if (node.type === "one") return { re: { v: 1, exact: true }, im: exactZeroPart };
  // A leaf's float may be a rounding of what was typed: it can be shown or absorbed, never cancelled.
  if (node.type === "input") {
    if (!Number.isFinite(node.value.re) || !Number.isFinite(node.value.im)) return null;
    const part = (v: number): ReadPart => ({ v, exact: v === 0 });
    return { re: part(node.value.re), im: part(node.value.im) };
  }
  const g = exactGaussianOf(node);
  if (g) return { re: readRational(g.re), im: readRational(g.im) };
  const unit = factsOf(node).imaginaryUnit;
  if (unit) return { re: exactZeroPart, im: { v: unit, exact: true } };
  const iq = factsOf(node).imagRational;
  if (iq) return { re: exactZeroPart, im: readRational(iq) };
  const q = exactRationalOf(node);
  if (q) return { re: readRational(q), im: exactZeroPart };
  const sumOf = sumOperandsOf(node);
  const subOf = subOperandsOf(node);
  const arms = sumOf ?? subOf;
  if (arms && arms.left !== node && arms.right !== node) {
    const l = exactReadOf(arms.left);
    const r = exactReadOf(arms.right);
    if (!l || !r) return null;
    const sign = sumOf ? 1 : -1;
    return { re: addReadParts(l.re, r.re, sign), im: addReadParts(l.im, r.im, sign) };
  }
  return null;
}

/** x + y when the float sum is exact (no rounding), else null. */
function exactFloatSum(x: number, y: number): number | null {
  const s = x + y;
  if (!Number.isFinite(s)) return null;
  const bb = s - x;
  return x - (s - bb) + (y - bb) === 0 ? s : null;
}

/** Infinity leaves whose finite part is exactly the value, so another part may be added to it. */
const exactInfPart = new WeakSet<Node>();

/** A leaf with one infinite part and a finite nonzero other part: ∞ + 2i, −3 + ∞i. */
export function offAxisInfLeaf(node: Node): { re: number; im: number } | null {
  if (node.type !== "input" || node.label !== "inf" || isUnverified(node) || isExactUnsure(node)) return null;
  const { re, im } = node.value;
  if (Number.isNaN(re) || Number.isNaN(im)) return null;
  if (!Number.isFinite(re) && Number.isFinite(im) && im !== 0) return { re, im };
  if (!Number.isFinite(im) && Number.isFinite(re) && re !== 0) return { re, im };
  return null;
}

/**
 * A finite operand added to or subtracted from an infinity that has a finite part beside it
 * ((∞ + 2i) − 10^−5 printed −∞ − 3π/4·i). The sum is componentwise: the infinite part stays
 * infinite, a finite part is kept when the other operand has none there or the float sum is
 * exact. A finite operand that is not read exactly, or a part that would round, is refused.
 * Returns the node, "refuse", or null when the pair is not this shape.
 */
function glueFiniteOntoOffAxisInf(a: Node, b: Node, sub: boolean): Node | "refuse" | null {
  const la = offAxisInfLeaf(a);
  const lb = offAxisInfLeaf(b);
  if (!la === !lb) return null;
  const leafNode = la ? a : b;
  const leaf = (la ?? lb) as { re: number; im: number };
  const otherNode = la ? b : a;
  const other = exactReadOf(otherNode);
  // Signs: a + b, a − b with the leaf on the left (leaf − other) or the right (other − leaf).
  const leafSign = !la && sub ? -1 : 1;
  const otherSign = la && sub ? -1 : 1;
  // Not read exactly: refused. A float range is not a proof beside an overflow (10^400 − (1/0)·i).
  if (!other) return "refuse";
  // The other operand's part on the infinite axis is absorbed. On the finite axis, an exact 0
  // keeps the leaf's part; anything else needs both parts exact and an exact float sum.
  const exact = exactInfPart.has(leafNode);
  const part = (lp: number, op: ReadPart): number | null => {
    const l = leafSign * lp;
    if (!Number.isFinite(l)) return l;
    if (op.v === 0 && op.exact) return l;
    if (!exact || !op.exact || op.v === null) return null;
    return exactFloatSum(l, otherSign * op.v);
  };
  const re = part(leaf.re, other.re);
  const im = part(leaf.im, other.im);
  if (re === null || im === null) return "refuse";
  const out = freshInput({ re, im }, "inf");
  if (!Number.isFinite(im)) explicitImagOnInf.add(out);
  if (exact) exactInfPart.add(out);
  return noteNonfinite(out, (Number.isFinite(re) ? im : re) < 0 ? -1 : 1);
}

/** A finite pure imaginary beside a real ±∞ (−∞ + 2i, +∞ − 2i). */
function glueImagOntoInf(real: Node, imag: Node, sub: boolean): Node | null {
  const sign = realInfinitySign(real);
  if (sign === null || explicitImagOnInf.has(real)) return null;
  const v = exactReadOf(imag);
  // Its real part is on the infinite axis, so the infinity absorbs it whatever it is.
  if (!v || v.im.v === null || v.im.v === 0) return null;
  const im = sub ? -v.im.v : v.im.v;
  const leaf = freshInput({ re: sign < 0 ? -Infinity : Infinity, im }, "inf");
  if (v.im.exact) exactInfPart.add(leaf);
  return noteNonfinite(leaf, sign);
}

/** A finite real beside ±∞i (3 + ∞i, 3 − ∞i). A real zero is left to the zero identities. */
function glueRealOntoImagInf(imag: Node, real: Node, negateReal: boolean, flipImag: boolean): Node | null {
  const q = axisQuarterOf(imag);
  if (q !== 1 && q !== 3) return null;
  const v = exactReadOf(real);
  if (!v || v.re.v === null || v.re.v === 0 || !(v.im.v === 0 && v.im.exact)) return null;
  const re = negateReal ? -v.re.v : v.re.v;
  const im = (q === 1) !== flipImag ? Infinity : -Infinity;
  const leaf = freshInput({ re, im }, "inf");
  explicitImagOnInf.add(leaf);
  if (v.re.exact) exactInfPart.add(leaf);
  return noteNonfinite(leaf, re < 0 ? -1 : 1);
}

function userSumBuild(a: Node, b: Node, sub: boolean): Node {
  const same = a === b;
  const negation = !sub && isNegationPair(a, b);
  // Classify before any sum or negation is built. Adding 0 reuses the ln(0)
  // node and would clear its range, so the sign must be read first.
  // Identical addends such as ln(0)+ln(0) still need a class: skipping that
  // would leave the indeterminate label on a same-direction sum.
  const left = negation ? null : infinityClass(a);
  const right = negation ? null : infinityClass(b);
  // Exact 0 is an identity. Passing the other operand through keeps a
  // directed infinity such as ∞i + 0, which the refusal path would drop.
  // An operand refused as unverified can carry a float-known 0 (its overflowed terms read as 0).
  // It is not an identity: dropping it would certify the other operand as the whole sum.
  const refused = isUnverified(a) || isUnverified(b) || isExactUnsure(a) || isExactUnsure(b);
  // (−0) − (+∞i) and (−0) + (−∞i) keep the real −0. exactZero skips −0.
  if (!refused && !negation && certifiedZeroSign(a) === -1) {
    const q = axisQuarterOf(b);
    if ((sub && q === 1) || (!sub && q === 3)) {
      const leaf = freshInput({ re: -0, im: -Infinity }, "inf");
      explicitImagOnInf.add(leaf);
      return noteNonfinite(leaf, -1);
    }
  }
  // (+0) + (−0) is +0. exactZero used to treat +0 as an identity and return the −0.
  if (!same && !negation && !refused) {
    // (−0) − (0·i) is −0 − 0i. signedZeroSum drops the imaginary zero, and the
    // exact-zero identity below returns the real −0, so ln of the keys reads the
    // upper bank. A real infinity is not a certified zero; it stays on that identity.
    // A real ±0 beside a pure 0·i keeps that real sign (the imaginary type's +0 is
    // not an addend). A real ±0 beside C(±0, ±0) combines both real signs: IEEE
    // addition is −0 only when both are −0, and subtraction negates the right one
    // first. The imaginary sign flips only when the complex zero is subtracted.
    const glueImagZero = (left: Node, right: Node, minus: boolean): Node | null => {
      const leftImag = trackedImagZero(left);
      const rightImag = trackedImagZero(right);
      if (leftImag === rightImag) return null;
      const imagOnRight = !leftImag;
      const real = imagOnRight ? left : right;
      const imag = imagOnRight ? right : left;
      const z = certifiedZeroSign(real);
      const iz = complexImagSign(imag);
      if (z === null || iz === null) return null;
      // A computed complex zero that is the real +0 (0/√(−1)) stays that zero
      // when a real +0 is added. Gluing it into +0 − 0i made the keys ln print
      // −∞ − 0i, while the typed sum stays 0 and ln prints −∞. An input 0 − 0i
      // (0/i) still carries its imag sign.
      if (!minus && z === 1 && certifiedZeroSign(imag) === 1 && imag.type !== "input" && !isImagAxisZero(imag)) return null;
      const imagReal = realSignOfComplexZero(imag);
      const leftRe = imagOnRight ? z : imagReal;
      const rightRe = imagOnRight ? imagReal : z;
      let reNeg: boolean;
      if (leftRe === null || rightRe === null) {
        const only = (leftRe ?? rightRe) as -1 | 1;
        const onlyOnRight = leftRe === null;
        const sign = minus && onlyOnRight ? (only === -1 ? 1 : -1) : only;
        reNeg = sign === -1;
      } else {
        const sign = minus ? (rightRe === -1 ? 1 : -1) : rightRe;
        reNeg = leftRe === -1 && sign === -1;
      }
      const imNeg = imagOnRight && minus ? iz === 1 : iz === -1;
      return signedComplexZero(reNeg, imNeg);
    };
    const gluedZero = glueImagZero(a, b, sub);
    if (gluedZero) return gluedZero;
    const zeros = signedZeroSum(a, b, sub);
    if (zeros) return zeros;
    // A zero resting on a series shortcut is only zero to that shortcut's remainder: keep it
    // on the circuit, so the sum carries the bound instead of dropping it.
    // (+0) + (−0) is +0, and (+0) − (+0) is +0. a + 0 is a only when a's real part
    // cannot be −0, and 0 − b is −b only when b's real part cannot be +0. Any other
    // operand keeps the sum, whose sign the engine reads from the operands. An infinity
    // passes through: its printed value has no zero part to sign.
    // tAdd and tSub fold the same identities, so the kept sum is the sub word itself.
    if (exactZero(b) && maxSeriesErrorExp(b) === undefined) {
      const iz = complexImagSign(b);
      // A real infinity minus an imaginary +0 keeps Im −0 (G.5.2). Dropping 0·i
      // turned −∞ − 0i into the upper bank.
      if (iz !== null && realInfinitySign(a) !== null) return realInfinityImag(a, sub ? iz === 1 : iz === -1);
      // A real ±0 beside 0·i was glued above. This identity is a real zero only.
      if (sub || certainInfinity(a) || realPartNotZeroOfSign(a, -1)) return a;
      return addPositiveZero(a, b);
    }
    if (!sub && exactZero(a) && maxSeriesErrorExp(a) === undefined) {
      const iz = complexImagSign(a);
      if (iz === -1 && realInfinitySign(b) !== null) return realInfinityImag(b, true);
      if (certainInfinity(b) || realPartNotZeroOfSign(b, -1)) return b;
      return addPositiveZero(b, a);
    }
    if (sub && exactZero(a) && maxSeriesErrorExp(a) === undefined) {
      // (−0) − (+∞i) keeps the real −0. Dropping it made 1/(−0 − ∞i) unsigned.
      if (certifiedZeroSign(a) === -1 && axisQuarterOf(b) === 1) {
        const leaf = freshInput({ re: -0, im: -Infinity }, "inf");
        explicitImagOnInf.add(leaf);
        return noteNonfinite(leaf, -1);
      }
      // I(−0) − u = −u + I(−0). A positive real is then on the lower bank.
      if (complexImagSign(a) === -1 && finiteReal(b) && nonzeroRealSign(b) === 1) return noteLowerBank(tNeg(b));
      if (certainInfinity(b) || realPartNotZeroOfSign(b, 1)) return tNeg(b);
      return tSub(a, b);
    }
    // ±∞ beside a certified finite real is that infinity. The add word runs
    // ∞ − ∞ inside, so 1/0 − 2 was refused and exp(1/0 − 2) printed undefined.
    if (left && right && left.inf && left.sign !== undefined && !right.inf && finiteReal(b)) return a;
    if (left && right && right.inf && right.sign !== undefined && !left.inf && finiteReal(a)) return sub ? tNeg(b) : b;
  }
  // Each key press rebuilds π, so π − π is two circuits, not one node minus itself.
  // The angle fact is 0. After the working precision has been raised, the ball
  // only bounds that circuit, and 1 over the bound is an untracked infinity.
  if (
    !negation &&
    !refused &&
    !dependsOnUnverified(a) &&
    !dependsOnUnverified(b) &&
    maxSeriesErrorExp(a) === undefined &&
    maxSeriesErrorExp(b) === undefined &&
    angleDifferenceIsZero(a, b, sub)
  ) {
    return tZero();
  }
  const node = sub ? tSub(a, b) : tAdd(a, b);
  // Identical subtraction stays on the circuit so ∞ − ∞ is undefined, not 0.
  if (same && sub) return node;
  // A real-axis infinity beside an imaginary-axis infinity is componentwise
  // (∞ − i∞, i∞ + (−∞)). Same-axis pairs stay indeterminate.
  if (!negation && !refused) {
    const summed = axisSumInput(a, b, sub);
    if (summed) return summed;
    const glued = glueImagOntoInf(a, b, sub) ?? (!sub ? glueImagOntoInf(b, a, false) : null);
    if (glued) return glued;
    const onto = glueRealOntoImagInf(a, b, sub, false) ?? glueRealOntoImagInf(b, a, false, sub);
    if (onto) return onto;
    const finite = glueFiniteOntoOffAxisInf(a, b, sub);
    if (finite === "refuse") return markUnverified(node);
    if (finite) return finite;
  }
  if (negation || !left || !right || (!left.inf && !right.inf)) {
    // 1+(2+∞) must not drop the inner refusal and certify a NaN as ∞−∞.
    if (isUnverified(a) || isUnverified(b)) return markUnverified(node);
    if (isExactUnsure(a) || isExactUnsure(b)) return markExactUnsure(node);
    return node;
  }
  return refuseInfiniteSum(node, left, right, sub);
}

export function tInv(b: Node): Node {
  // 1/(±∞) is a signed zero. Typed division returns it. The raw quotient word
  // prints an unsigned 0, so the inv key certified +0 for −∞ and the next
  // reciprocal flipped. A real directed infinity, a pole, a certified zero, or
  // an imaginary π-difference zero (+0i) takes the same path as 1/x.
  if (unsignedZeros.has(b) || directionOf(b)) return tDiv(ONE, b);
  const ang = factsOf(b).angle;
  if (poleSignOf(b) !== null || certifiedZeroSign(b) !== null || (ang?.unit === "imag" && ang.q.n === BigInt(0))) {
    return tDiv(ONE, b);
  }
  return rawDiv(ONE, b);
}

const hasVarCache = new WeakMap<Node, boolean>();

function hasVar(node: Node): boolean {
  const cached = hasVarCache.get(node);
  if (cached !== undefined) return cached;
  const stack: Node[] = [node];
  while (stack.length > 0) {
    const cur = stack[stack.length - 1]!;
    if (hasVarCache.has(cur)) {
      stack.pop();
      continue;
    }
    if (cur.type === "var") {
      hasVarCache.set(cur, true);
      stack.pop();
    } else if (cur.type !== "eml") {
      hasVarCache.set(cur, false);
      stack.pop();
    } else {
      const a = hasVarCache.get(cur.a);
      const b = hasVarCache.get(cur.b);
      if (a === undefined || b === undefined) {
        if (a === undefined) stack.push(cur.a);
        if (b === undefined) stack.push(cur.b);
      } else {
        hasVarCache.set(cur, a || b);
        stack.pop();
      }
    }
  }
  return hasVarCache.get(node) ?? false;
}

/** A certified finite real, zero included, that is not refused and not marked as maybe infinite. */
function finiteReal(node: Node): boolean {
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node) || mayBeInfinite(node) || nonFiniteFactor(node)) return false;
  if (certifiedZeroSign(node) !== null) return true;
  return factorIsReal(node) && (realSigns.has(node) || provenFinite(node));
}

/** A certified infinity, real or directed. A node that only may be infinite is not one. */
function certainInfinity(node: Node): boolean {
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node)) return false;
  return realInfinitySign(node) !== null || directionOf(node) !== null;
}

/**
 * node + (+0), kept on the circuit. (−0) + (+0) is +0, so this is not node when node
 * may be −0. It is built as 0 − (−node), which is +0 for either zero and node
 * otherwise. node − (−0) would need a −0 constant, and a word prints that as 0.
 */
function addPositiveZero(node: Node, zero: Node): Node {
  return tSub(zero, tNeg(node));
}

/**
 * The real part is certified not to be a zero of this sign: a certified zero of the
 * other sign, a nonzero real with a certified sign, or a known value off 0 on the real
 * axis. An unbound variable is none of these: its field may be 0, and a field such as
 * −i has a real −0. The fold that needs this is otherwise the wrong signed zero.
 */
function realPartNotZeroOfSign(node: Node, sign: -1 | 1): boolean {
  if (hasVar(node) || isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node)) return false;
  const zero = certifiedZeroSign(node);
  if (zero !== null) return zero !== sign;
  if (nonzeroRealSign(node) !== null) return true;
  const facts = factsOf(node);
  if (facts.imaginaryUnit || (facts.imagRational && facts.imagRational.n !== BigInt(0))) return 1 !== sign;
  const known = knownValue(node);
  if (!known || !Number.isFinite(known.re)) return false;
  if (known.re !== 0) return true;
  return (Object.is(known.re, -0) ? -1 : 1) !== sign;
}

function exactZero(node: Node): boolean {
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node)) return false;
  if (provenInteger(node) === BigInt(0)) return true;
  const known = knownValue(node);
  return !!known && known.im === 0 && known.re === 0 && !Object.is(known.re, -0);
}

/**
 * `real` as a complex value whose imaginary part is the zero `sign` (−1 for
 * −0, 1 for +0, 0 for a zero whose sign is not known). The parser decides the
 * sign from the types of the operands (Annex G, no promotion). Multiplying by a
 * fresh 1 keeps the value, so the mark does not land on a shared node such as
 * the integer the real is. The ball still promotes the zero; cutImag is what
 * the inverse readers use.
 */
const cutUnwrapped = new WeakMap<Node, Node>();

export function noteCutImag(real: Node, sign: -1 | 0 | 1 = -1): Node {
  // The mul word is a new node over the fresh 1, never the operand itself.
  const node = learn(rawMul(freshOne(), real), { cutImag: sign });
  cutUnwrapped.set(node, cutUnwrapped.get(real) ?? real);
  const kv = knownValue(real);
  if (kv) tagExact(node, kv);
  else {
    const approx = approxValue(real);
    const range = rangeOf(real);
    if (approx && range.re && range.im) tagNear(node, approx, range);
  }
  const rs = realSigns.get(real);
  if (rs !== undefined) noteRealSign(node, rs);
  return node;
}

/**
 * The sign of the real zero of a value on the imaginary axis, which the parser
 * reads from the operands' types (Annex G, no promotion): `−2·i` is imaginary,
 * promoted with real part +0, and `−0 − 2·i` keeps −0. Past ±i that zero picks
 * the bank of arsinh, and the circuit cannot tell the two apart. The mark sits
 * on a fresh 1 times the value, so it never lands on a shared node.
 */
const axisRealZero = new WeakMap<Node, -1 | 1>();
/** A float reading of t: the recorded approximation, else a float evaluation. */
export function readingOf(t: Node): { re: number; im: number } | null {
  const v = approxValue(t) ?? knownValue(t);
  if (v) return v;
  try {
    return evaluateReport(t).value;
  } catch {
    return null;
  }
}

/** ln results that are a complex infinity: ln(−0) = −∞ + iπ, ln(−∞) = ∞ + iπ. */
const angledLn = new WeakSet<Node>();

/**
 * True when the circuit holds one of those ln results. A product or quotient word
 * can drop its angle (2·ln(−0) reads −∞), so the circuit's own reading does not show it.
 */
function holdsAngledLn(root: Node, cap = 200_000): boolean {
  const seen = new Set<number>();
  const stack: Node[] = [root];
  while (stack.length) {
    if (seen.size > cap) return true;
    const n = stack.pop() as Node;
    if (seen.has(n.id)) continue;
    seen.add(n.id);
    if (angledLn.has(n)) return true;
    if (n.type === "eml") stack.push(n.a, n.b);
  }
  return false;
}

/** Results refused because a zero's sign was unknown: their gates read one sign anyway. */
const signRefused = new WeakSet<Node>();
/** An arcsin or artanh formula picked with no proof of which side of the cut at ±1 its argument is on. */
const bankUnproved = new WeakMap<Node, { arg: Node; negativeAgrees: boolean }>();
/**
 * Such a formula is right in the typed circuit, whose note the ball reads, but its
 * gates alone take one bank: asin(ln(e + 10^(−30))) copied as a word read the other.
 * A float well inside (−1, 1), or well off the real axis, is not on the cut.
 */
function mayReadOtherBank(node: Node): boolean {
  const open = bankUnproved.get(node);
  if (!open || hasVar(open.arg)) return false;
  const v = readingOf(open.arg);
  // An overflowed float says nothing about the parts: exp(800) + 0.1 read (0, −∞).
  if (!v || !Number.isFinite(v.re) || !Number.isFinite(v.im)) return true;
  if (Math.abs(v.im) > Math.abs(v.re) * 1e-9) return false;
  return (open.negativeAgrees ? v.re : Math.abs(v.re)) >= 1 - 1e-9;
}
export function refusedForSign(node: Node): Node {
  signRefused.add(node);
  return node;
}

/**
 * True when the circuit holds a zero sign the parser stamped (cutImag −1 or 0, or
 * asinh's real zero). The stamp lives in facts, not in the gates, so the word
 * copied from this circuit reads the other bank: sqrt(−3 − 0i) folds to the word
 * for sqrt(−3). A result refused for an unknown zero sign (asinh on the axis,
 * x/ln(−0)) is the same: its word, loaded fresh, reads one bank. Such a word is not
 * offered (presses.ts).
 *
 * So is the word of a circuit holding a formula whose bank only the typed circuit
 * knows (mayReadOtherBank).
 */
/** A value whose gates, read without the parser's types, take the other bank (parse.ts guardLossy). */
const wordUnsafe = new WeakSet<Node>();

export function noteWordUnsafe(node: Node): void {
  wordUnsafe.add(node);
}

export function signStamped(root: Node): boolean {
  const seen = new Set<number>();
  const stack: Node[] = [root];
  while (stack.length) {
    const n = stack.pop() as Node;
    if (seen.has(n.id)) continue;
    seen.add(n.id);
    const stamp = cutImagOf(n);
    // A refused infinity inside (an infinity beside a finite non-real part, or its sum): a word reads only gates, with no note
    // of the refusal, and ln((ln 0 + i) + (−1 − i)) loaded as ∞ for ∞ + πi.
    if (stamp === -1 || stamp === 0 || axisRealZero.has(n) || signRefused.has(n) || wordUnsafe.has(n) || mayReadOtherBank(n) || bankBuilt.has(n) || (isUnverified(n) && mayBeInfinite(n))) return true;
    if (n.type === "eml") stack.push(n.a, n.b);
  }
  return false;
}

/**
 * True when the circuit holds a series shortcut: a node whose gates are a leading term or a
 * truncated polynomial, with the dropped tail kept only in facts (a mark, an error exponent, or
 * a recorded f(arg)). The ball reads the typed circuit with that tail. A word copied from it
 * has only the gates, and a cancellation that exposes the tail reads there as an exact value:
 * tan(10^(−300)) − 10^(−300) folds to the word that is 0 (the true value is 3.3·10^(−901)),
 * and sinh(10^(−100)) − 10^(−100), scaled by 10^300, reads 0. Such a word is not offered
 * (presses.ts).
 */
export function seriesShortcutHeld(root: Node): boolean {
  const seen = new Set<number>();
  const stack: Node[] = [root];
  while (stack.length) {
    const n = stack.pop() as Node;
    if (seen.has(n.id)) continue;
    seen.add(n.id);
    if (isSeriesShortcut(n) || seriesErrorExp(n) !== undefined || seriesMeaningsOf(n).length > 0) return true;
    if (n.type === "eml") stack.push(n.a, n.b);
  }
  return false;
}

/** Where the imaginary part of an axis value lies, from exact facts and certified ranges only. */
type ImagSide = { side: "inside" | "past" | "unknown"; sign: -1 | 0 | 1 };
const imagSideOf = new WeakMap<Node, ImagSide>();

/**
 * Whether t is between −i and i (±i included) or past them, and the sign of its
 * imaginary part. A float reading is never used: cancellation noise read 0.25·i
 * as past i, and arctan was moved by π. An exact rational says so exactly
 * ((1 + 10^(−40))·i is past it though its float is i).
 */
function imagSide(t: Node): ImagSide {
  const kept = imagSideOf.get(t);
  if (kept) return kept;
  const q = factsOf(t).imagRational;
  if (q) {
    const past = (q.n < BigInt(0) ? -q.n : q.n) > q.d;
    return { side: past ? "past" : "inside", sign: q.n > BigInt(0) ? 1 : q.n < BigInt(0) ? -1 : 0 };
  }
  const kv = knownValue(t);
  const lo = kv ? kv.im : rangeOf(t).im?.lo;
  const hi = kv ? kv.im : rangeOf(t).im?.hi;
  // A product or quotient whose float underflowed (i·10^(−479)) has no range, but |t| < 10^(−1) puts it inside.
  const tiny = structurallyTiny(t, -1);
  if (lo === undefined || hi === undefined) return { side: tiny ? "inside" : "unknown", sign: 0 };
  const side = lo > 1 || hi < -1 ? "past" : lo >= -1 && hi <= 1 ? "inside" : tiny ? "inside" : "unknown";
  return { side, sign: lo > 0 ? 1 : hi < 0 ? -1 : 0 };
}

/** True unless an imaginary-axis value is known to lie between −i and i (±i included). */
export function mayBePastImaginaryUnit(t: Node): boolean {
  return imagSide(t).side !== "inside";
}

/** The real zero's sign the parser gave a value on the imaginary axis, or undefined. */
export function axisRealSign(t: Node): -1 | 1 | undefined {
  return axisRealZero.get(t);
}

const complexAxis = new WeakSet<Node>();
/** Axis values that are a multiple of π; the wrapper does not carry that fact. */
const axisAngle = new WeakSet<Node>();

/** True for an axis value that is a complex number with a +0 real part (acosh's). */
export function isComplexAxis(t: Node): boolean {
  return complexAxis.has(t);
}

export function noteAxisReal(t: Node, sign: -1 | 1): Node {
  const fresh = ownCopy(t);
  axisRealZero.set(fresh, sign);
  if (factsOf(t).angle !== undefined) axisAngle.add(fresh);
  return fresh;
}

/**
 * t on a node of its own (a fresh 1 times it), with no mark. A stack row whose
 * zero sign differs from the one on t's node keeps its type beside this one
 * (parse.ts ownRow). A reader of that sign stamps it then.
 */
export function ownCopy(t: Node): Node {
  const fresh = rawMul(freshOne(), t);
  // The copy is t, so it has t's structural bound (a copy of i·10^(−479) is still tiny).
  if (modulusBoundExp(t) !== null) carryModulusNeg(fresh, t);
  const kv = knownValue(t);
  if (kv) tagExact(fresh, kv);
  else {
    const approx = approxValue(t);
    const range = rangeOf(t);
    if (approx && range.re && range.im) tagNear(fresh, approx, range);
  }
  // The wrapper has none of t's exact facts: keep where its imaginary part lies.
  imagSideOf.set(fresh, imagSide(t));
  return fresh;
}

/** A known −0 or 0. exactZero leaves −0 out, since −0 is not an identity of a sum. */
function signedZero(node: Node): boolean {
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node)) return false;
  const known = knownValue(node);
  return !!known && known.re === 0 && known.im === 0;
}

/**
 * Sum or difference of two certified zeros.
 * IEEE addition is −0 only when both operands are −0. Subtraction negates the right one first.
 */
function signedZeroSum(a: Node, b: Node, sub: boolean): Node | null {
  const left = certifiedZeroSign(a);
  const right = certifiedZeroSign(b);
  if (left === null || right === null) return null;
  const sign = sub ? -right : right;
  return left === -1 && sign === -1 ? negativeZero() : tZero();
}

/**
 * A finite nonzero real whose sign is certified where neither float64 nor the
 * range can show it: 10^(−500) and 2^(−1100) underflow, exp(0.5)^2 and (−π)^3
 * have no point range. Negation flips the record. Without it 0·(−10^(−500))
 * certified +0 and 0/(−(exp(0.5)^2)) certified 0; both are −0.
 */
const realSigns = new WeakMap<Node, -1 | 1>();

/** Drop the recorded real sign. The load-bearing harness calls this; nothing else does. */
export function suspendRealSign(node: Node): { restore: () => void; stripped: boolean } {
  const prev = realSigns.get(node);
  if (prev === undefined) return { stripped: false, restore() {} };
  realSigns.delete(node);
  return {
    stripped: true,
    restore() {
      realSigns.set(node, prev);
    },
  };
}

/**
 * The sign of a real pole the builders made: a nonzero real over a certified
 * ±0, and (±0)^(−n). The pole fact on the div word only knows an integer
 * numerator, so this record is what atan(1/0) and 1/0 − 2 read.
 */
const poleSigns = new WeakMap<Node, -1 | 1>();

/** Drop the recorded pole sign. The load-bearing harness calls this; nothing else does. */
export function suspendPoleSign(node: Node): { restore: () => void; stripped: boolean } {
  const prev = poleSigns.get(node);
  if (prev === undefined) return { stripped: false, restore() {} };
  poleSigns.delete(node);
  return {
    stripped: true,
    restore() {
      poleSigns.set(node, prev);
    },
  };
}

function notePoleSign(node: Node, sign: -1 | 1): Node {
  if (!isUnverified(node) && !isExactUnsure(node) && !dependsOnUnverified(node)) poleSigns.set(node, sign);
  return node;
}

/**
 * Infinities whose own bare circuit reads their sign: a typed ±∞, ln(0), an integer over a
 * certified zero, (±0)^(−n), and the negations, integer multiples and directed forms of those.
 * Every other pole or infinity carries its sign only in a note. The bare circuit of
 * (−1/0)·cos(2) reads −∞ and cos(2)/0·2 reads a finite word once squared, so a power circuit
 * built from one is wrong when the word is opened fresh. tPow builds that circuit only from this set.
 */
const bareSafe = new WeakSet<Node>();

function safePole(node: Node): Node {
  if (poleSigns.has(node)) bareSafe.add(node);
  return node;
}

function bareSafeInfinity(node: Node): boolean {
  return bareSafe.has(node) || (node.type === "input" && realSignedInfinity(node) !== null);
}

/** A certified real ±∞: a typed or known infinity, ln(0), a directed infinity on the real axis, or a recorded pole. */
export function realInfinitySign(node: Node): -1 | 1 | null {
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node)) return null;
  const known = realSignedInfinity(node);
  if (known !== null) return known;
  const dir = directionOf(node);
  if (dir) {
    const quarter = ((dir.quarter % 4) + 4) % 4;
    if (quarter === 0) return 1;
    if (quarter === 2) return -1;
    return null;
  }
  return poleSigns.get(node) ?? null;
}

function noteRealSign(node: Node, sign: -1 | 1): Node {
  if (!isUnverified(node) && !isExactUnsure(node) && !dependsOnUnverified(node)) realSigns.set(node, sign);
  return node;
}

/** A nonzero finite real with a certified sign: a recorded sign, or a known or ranged real off 0. */
function nonzeroRealSign(node: Node): -1 | 1 | null {
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node)) return null;
  const recorded = realSigns.get(node);
  if (recorded !== undefined) return recorded;
  if (!factorIsReal(node)) return null;
  const dir = realDirection(node);
  return dir === 1 || dir === -1 ? dir : null;
}

/**
 * Sign of a certified finite factor, for the IEEE rule sign(0·a) = sign(a).
 * −1 is a negative real, including −0. +1 is anything certified not to be one.
 * null means this node alone does not decide.
 */
function realFactorSign(node: Node): -1 | 1 | null {
  const recorded = realSigns.get(node);
  if (recorded !== undefined) return recorded;
  const v = node.type === "input" ? node.value : knownValue(node);
  if (v && imagZero(v) && Number.isFinite(v.re)) {
    if (Object.is(v.re, -0) || v.re < 0) return -1;
    return 1;
  }
  if (v && Number.isFinite(v.re) && Number.isFinite(v.im) && !imagZero(v)) return 1;
  const range = rangeOf(node);
  if (!range.re || !range.im) return null;
  const real = range.im.lo === 0 && range.im.hi === 0;
  if (real && Number.isFinite(range.re.lo) && Number.isFinite(range.re.hi)) {
    if (range.re.hi < 0 || (Object.is(range.re.lo, -0) && Object.is(range.re.hi, -0))) return -1;
    // A real enclosure that never goes negative is +0 under IEEE, 0·0 included.
    if (range.re.lo > 0 || (range.re.lo === 0 && range.re.hi >= 0 && !Object.is(range.re.lo, -0))) return 1;
    return null;
  }
  if ((range.im.lo > 0 || range.im.hi < 0) && provenFinite(node)) return 1;
  return null;
}

/**
 * The sign of a finite nonzero real known exactly: an integer, a rational or decimal, or a
 * recorded real multiple of π. These have no float range to read (10^400, 3π/2), and the
 * quotient word's sign over an infinity is not theirs to read. Null for anything else.
 */
function exactRealSign(node: Node): -1 | 1 | null {
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node)) return null;
  const int = provenInteger(node);
  if (int !== undefined) return int > BigInt(0) ? 1 : int < BigInt(0) ? -1 : null;
  const q = exactRationalOf(node);
  if (q) return q.n > BigInt(0) ? 1 : q.n < BigInt(0) ? -1 : null;
  const angle = factsOf(node).angle;
  if (angle && angle.unit === "real" && angle.q.n !== BigInt(0)) return angle.q.n > BigInt(0) ? 1 : -1;
  return quotientFactorSign(node);
}

/** A finite nonzero real whose sign is certified, by its range or exactly. */
function realFactorOrExact(node: Node): boolean {
  return provenFinite(node) ? nonzeroRealSign(node) !== null : exactRealSign(node) !== null;
}

/** A numerator the parser typed as a nonzero real of known sign and whose float is finite (noteParsedRealSign). */
const parsedFinite = new WeakSet<Node>();

/**
 * Record, from the parser's type, the sign of a finite nonzero real numerator that has no
 * range of its own ((π/6)^0.5). The caller checks the float is finite and agrees.
 */
export function noteParsedRealSign(node: Node, sign: -1 | 1): void {
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node) || isNonfiniteNode(node) || mayBeInfinite(node)) return;
  if (realSigns.has(node) && realSigns.get(node) !== sign) return;
  noteRealSign(node, sign);
  parsedFinite.add(node);
}

/**
 * Sign of 0·a. One rule for a literal, a computed enclosure, and a variable
 * bound to either: the sign of a, when that sign is certified.
 * null means the sign cannot be certified. A cap-collapsed tiny has no sign
 * left; 0 times it stays the certified +0.
 */
function zeroProductSign(node: Node): -1 | 1 | null {
  if (isUnverified(node) || isExactUnsure(node)) return null;
  // The cap erased this magnitude. Its sign survives only as a recorded sign:
  // (0−10^(−500))·0 is −0, and a tiny with no recorded sign is refused.
  const recorded = realSigns.get(node);
  if (recorded !== undefined) return recorded;
  if (isLostTiny(node)) return null;
  return realFactorSign(node);
}

/** A known infinity, or a node marked non-finite. ln(0) is −∞ and is not marked. */
function nonFiniteFactor(node: Node): boolean {
  if (isNonfiniteNode(node)) return true;
  const v = knownValue(node);
  return v !== null && (!Number.isFinite(v.re) || !Number.isFinite(v.im));
}

/** Sign of a known real, or of a real interval that stays off zero. −0 counts as 0. */
function realDirection(node: Node): -1 | 0 | 1 | null {
  const v = node.type === "input" ? node.value : knownValue(node);
  if (v && imagZero(v) && !Number.isNaN(v.re)) {
    if (v.re === 0) return 0;
    return v.re < 0 ? -1 : 1;
  }
  const range = rangeOf(node);
  if (!range.re || !range.im || range.im.lo !== 0 || range.im.hi !== 0) return null;
  if (!Number.isFinite(range.re.lo) || !Number.isFinite(range.re.hi)) return null;
  if (range.re.hi < 0) return -1;
  if (range.re.lo > 0) return 1;
  if (range.re.lo === 0 && range.re.hi === 0) return 0;
  return null;
}

/** −∞ on the real axis, including ln(0). A typed +∞ is not this. */
function negativeRealInfinity(node: Node): boolean {
  return realSignedInfinity(node) === -1;
}

/** A known real ±∞, including a typed infinity and ln(0). */
function realSignedInfinity(node: Node): -1 | 1 | null {
  const v = node.type === "input" ? node.value : knownValue(node);
  if (!v || !imagZero(v)) return null;
  if (v.re === Infinity) return 1;
  if (v.re === -Infinity) return -1;
  return null;
}

/** Sign of a known finite pure imaginary, or of an interval that stays on one side of 0. */
function pureImagDirection(node: Node): -1 | 1 | null {
  const v = node.type === "input" ? node.value : knownValue(node);
  if (v && (v.re === 0 || Object.is(v.re, -0)) && Number.isFinite(v.im) && v.im !== 0) return v.im < 0 ? -1 : 1;
  const range = rangeOf(node);
  if (!range.re || !range.im || range.re.lo !== 0 || range.re.hi !== 0) return null;
  if (!Number.isFinite(range.im.lo) || !Number.isFinite(range.im.hi)) return null;
  if (range.im.hi < 0) return -1;
  if (range.im.lo > 0) return 1;
  return null;
}

function positiveRealInfinity(node: Node): Node {
  return realSignedInfinity(node) === -1 ? domainNeg(node) : node;
}

function axisTurn(quarter: number): Node {
  const q = ((quarter % 4) + 4) % 4;
  if (q === 0) return ONE;
  if (q === 1) return tNeg(tI());
  if (q === 2) return tMinusOne();
  return tI();
}

function rememberDirection(magnitude: Node, quarter: number): Node {
  const positive = positiveRealInfinity(magnitude);
  const q = ((quarter % 4) + 4) % 4;
  const node = E(E(positive, axisTurn(q)), ONE);
  if (bareSafeInfinity(magnitude)) {
    bareSafe.add(positive);
    bareSafe.add(node);
  }
  return learn(node, { infinity: { maybe: true, kind: "directed", magnitude: positive, quarter: q } });
}

function directionOf(node: Node): { magnitude: Node; quarter: number } | null {
  const hit = recordedDirection(node);
  if (hit) return hit;
  const sign = realSignedInfinity(node);
  if (sign === 1) return { magnitude: node, quarter: 0 };
  if (sign === -1) {
    const magnitude = domainNeg(node);
    if (bareSafeInfinity(node)) bareSafe.add(magnitude);
    return { magnitude, quarter: 2 };
  }
  return null;
}

/**
 * Sign of a real pole (±1/±0), which directionOf does not record.
 * Null when the node is not a pole, or when it is refused.
 */
function poleSignOf(node: Node): -1 | 1 | null {
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node)) return null;
  return poleSigns.get(node) ?? null;
}

/** Quarter 1 is +∞i and quarter 3 is −∞i. */
function oddDirection(node: Node): boolean {
  const dir = directionOf(node);
  if (!dir) return false;
  const quarter = ((dir.quarter % 4) + 4) % 4;
  return quarter === 1 || quarter === 3;
}

/** A real ±∞, or a directed infinity. A float overflow such as exp(800) is not this. */
function infinityClass(node: Node): { inf: boolean; sign: -1 | 1 | undefined } {
  const real = realSignedInfinity(node);
  if (real !== null) return { inf: true, sign: real };
  const dir = directionOf(node);
  if (dir) {
    const quarter = ((dir.quarter % 4) + 4) % 4;
    if (quarter === 0) return { inf: true, sign: 1 };
    if (quarter === 2) return { inf: true, sign: -1 };
    return { inf: true, sign: undefined };
  }
  if (mayBeInfinite(node)) return { inf: true, sign: realInfinitySign(node) ?? undefined };
  return { inf: false, sign: undefined };
}

function floatOf(node: Node): { re: number; im: number } | null {
  try {
    const report = evaluateReport(node, {}, { maxNodes: 50_000 });
    if (report.unverified) return null;
    return report.value;
  } catch {
    return null;
  }
}

/**
 * An infinite component beside a nonzero finite one, or two infinite components.
 * A float overflow such as exp(800) is ∞ + 0i and is not this: its exact value is finite.
 */
function offAxisInfinity(value: { re: number; im: number } | null): boolean {
  if (!value || Number.isNaN(value.re) || Number.isNaN(value.im)) return false;
  const reInf = !Number.isFinite(value.re);
  const imInf = !Number.isFinite(value.im);
  if (reInf && imInf) return true;
  if (reInf) return value.im !== 0;
  if (imInf) return value.re !== 0;
  return false;
}

function floatIsNaN(value: { re: number; im: number } | null): boolean {
  return value !== null && Number.isNaN(value.re) && Number.isNaN(value.im);
}

function floatIsRealInfinity(value: { re: number; im: number } | null, sign: -1 | 1): boolean {
  if (!value) return false;
  return value.re === sign * Infinity && (value.im === 0 || Object.is(value.im, -0));
}

function oppositeSign(sign: -1 | 1): -1 | 1 {
  return sign === 1 ? -1 : 1;
}

/**
 * ±∞ beside a finite term, when the add or sub word does not already show that
 * real infinity. A NaN float stays indeterminate only when both sides are
 * infinite and not proven to point the same way, so 1 + ∞ is refused and
 * ∞ − ∞ stays undefined. Two infinities that do point the same way keep the
 * circuit when it already shows that real infinity, so ∞ − (−∞) stays ∞.
 * The operands were classified before the sum was built.
 */
function refuseInfiniteSum(
  node: Node,
  left: { inf: boolean; sign: -1 | 1 | undefined },
  right: { inf: boolean; sign: -1 | 1 | undefined },
  sub: boolean,
): Node {
  const value = floatOf(node);
  const leftEff = left.sign;
  const rightEff = right.sign === undefined ? undefined : sub ? oppositeSign(right.sign) : right.sign;
  const bothInf = left.inf && right.inf;
  const knownPair = bothInf && leftEff !== undefined && rightEff !== undefined;
  if (knownPair && leftEff !== rightEff) return floatIsNaN(value) ? node : markUnverified(node);
  if (knownPair && leftEff === rightEff) {
    if (floatIsRealInfinity(value, leftEff)) return node;
    return markUnverified(node);
  }
  if (left.inf !== right.inf) {
    const known = left.inf ? left.sign : right.sign;
    const sign = known === undefined ? undefined : !left.inf && sub ? oppositeSign(known) : known;
    if (sign !== undefined) {
      if (floatIsRealInfinity(value, sign)) return node;
      return markUnverified(node);
    }
  }
  // Both infinite, but the directions are not proven. A NaN float is the
  // indeterminate cancellation; anything else is refused.
  if (bothInf && floatIsNaN(value)) return node;
  return markUnverified(node);
}

/** Quarter turns to add for a finite factor on one axis. */
function factorQuarter(node: Node): number | null {
  const real = realDirection(node);
  if (real === 1) return 0;
  if (real === -1) return 2;
  const imag = pureImagDirection(node);
  if (imag === 1) return 1;
  if (imag === -1) return 3;
  // The 4-ulp box around a subnormal literal crosses 0, so the range has no
  // sign. The exact decimal still has one: 5×10^(−324) is positive, and
  // 5×10^(−324)·(−∞) is −∞. Without this quarter the product word prints −∞
  // and drops the direction, and 1/(1/(x·y)) comes back +∞.
  const dec = exactDecimalOf(node);
  if (dec && dec.n !== BigInt(0) && factorIsReal(node)) return dec.n < BigInt(0) ? 2 : 0;
  // A finite real known exactly has no range of its own (3π/2, 10^400): −∞·(3π/2) is −∞.
  const exact = exactRealSign(node);
  if (exact !== null && !mayBeInfinite(node) && !isNonfiniteNode(node)) return exact === 1 ? 0 : 2;
  return null;
}

function isUnitImag(node: Node): boolean {
  return factsOf(node).imaginaryUnit !== undefined;
}

/**
 * A finite factor on the imaginary axis, ±i included. The real part is 0 and
 * the imaginary part stays off 0, so +0 times it is +0 in every order.
 */
function pureImagFactor(node: Node): boolean {
  if (isUnitImag(node)) return true;
  const v = node.type === "input" ? node.value : knownValue(node);
  if (v && (v.re === 0 || Object.is(v.re, -0)) && Number.isFinite(v.im) && !imagZero(v)) return true;
  const range = rangeOf(node);
  if (!range.re || !range.im || range.re.lo !== 0 || range.re.hi !== 0) return false;
  if (!Number.isFinite(range.im.lo) || !Number.isFinite(range.im.hi)) return false;
  return range.im.lo > 0 || range.im.hi < 0;
}

/** For the parser's complex-zero guard: a factor proven off the real axis. */
export function nonRealFactor(node: Node): boolean {
  return definitelyNonReal(node);
}

/** For the parser's complex-zero guard: 1 for i, −1 for −i, 0 for anything else. */
export function unitImagFactor(node: Node): -1 | 0 | 1 {
  const unit = factsOf(node).imaginaryUnit;
  return unit === 1 || unit === -1 ? unit : 0;
}

/** For the parser's complex-zero guard: a certified finite real, a zero or a recorded sign included. */
export function realFactor(node: Node): boolean {
  return certifiedZeroSign(node) !== null || factorIsReal(node);
}

/**
 * For the parser's complex-zero guard: a finite pure imaginary x + yi with y < 0.
 * +0 times it has real part 0·x − 0·y = (±0) + 0 = +0, whatever the sign of x.
 */
export function lowerImagFactor(node: Node): boolean {
  return pureImagFactor(node) && pureImagDirection(node) === -1;
}

/** For the parser's complex-zero guard: a certified positive finite real. */
export function positiveRealFactor(node: Node): boolean {
  return nonzeroRealSign(node) === 1;
}

/** A factor the enclosure proves is off the real axis. A missing range is not this. */
function definitelyNonReal(node: Node): boolean {
  if (pureImagFactor(node)) return true;
  const v = node.type === "input" ? node.value : knownValue(node);
  if (v && Number.isFinite(v.re) && Number.isFinite(v.im) && v.re !== 0 && !imagZero(v)) return true;
  const range = rangeOf(node);
  if (!range.re || !range.im) return false;
  const reOff = range.re.hi < 0 || range.re.lo > 0;
  const imOff = range.im.hi < 0 || range.im.lo > 0;
  return reOff && imOff && [range.re.lo, range.re.hi, range.im.lo, range.im.hi].every((end) => Number.isFinite(end));
}

/**
 * +0 times positive reals and one pure imaginary factor. Every grouping is +0:
 * the imaginary factor never meets a negative real, and two imaginary factors
 * are not this case (i·i is −1).
 */
function positiveZeroProduct(parts: Node[]): boolean {
  let zeros = 0;
  let nonReal = 0;
  for (const part of parts) {
    const z = certifiedZeroSign(part);
    if (z === -1) return false;
    if (z === 1) {
      zeros += 1;
      continue;
    }
    if (definitelyNonReal(part)) {
      nonReal += 1;
      // Only the imaginary unit. sqrt(−2) is pure imaginary too, and folding
      // that product to the shared +0 changes a later sum's sign.
      if (nonReal > 1 || !isUnitImag(part)) return false;
      continue;
    }
    if (factorIsReal(part) && realFactorSign(part) === 1) {
      // +∞ is not a positive finite real: (i·∞)·0 is I(NaN), not +0.
      if (realInfinitySign(part) !== null || mayBeInfinite(part) || nonFiniteFactor(part)) return false;
      continue;
    }
    return false;
  }
  return zeros >= 1 && nonReal === 1;
}

/** An exponent that is a finite times a certified zero, even when its sign is refused. x^0 is 1 either way. */
const zeroExponents = new WeakSet<Node>();
/** An even power of a nonzero real, an odd power of a positive real, or tanh of a positive real. +0 times it is the product word's 0. */
const positiveReals = new WeakSet<Node>();

/** A zero the parser followed (finite factors only): x^0 is 1 whatever the refused sign. */
export function markZeroExponent(node: Node): Node {
  zeroExponents.add(node);
  return node;
}

export function isZeroExponent(node: Node): boolean {
  return zeroExponents.has(node);
}

/**
 * 0 times a factor whose sign is certain but which is not a ranged real (10^309,
 * (3·π)/2). The product stays refused, exactly as refuseZeroProduct builds it, so
 * every builder, key and word that reads it refuses: a word reading a signed zero
 * has the paths a plain 0 has, and some print the wrong sign (1/(x/y) at
 * y = −0·10^400 printed 0 for −0). Only its own report, as the root, prints the
 * recorded sign (ball-report.ts).
 */
function terminalZero(a: Node, b: Node, other: Node, sign: -1 | 1): Node {
  const node = refuseZeroProduct(a, b, other);
  if (isComplexZero(a) || isComplexZero(b) || isUnverified(other) || isExactUnsure(other) || dependsOnUnverified(other)) return node;
  return markTerminalZero(node, sign);
}

function refuseZeroProduct(a: Node, b: Node, other: Node): Node {
  const node = markUnverified(rawMul(a, b));
  if (provenFinite(other)) zeroExponents.add(node);
  return node;
}

function balancedMul(nodes: Node[]): Node {
  if (nodes.length === 1) {
    const only = nodes[0];
    if (!only) throw new EmlError("The expression ended early.");
    return only;
  }
  const mid = Math.floor(nodes.length / 2);
  return tMul(balancedMul(nodes.slice(0, mid)), balancedMul(nodes.slice(mid)));
}

function rawProduct(parts: Node[]): Node {
  const first = parts[0];
  if (!first) throw new EmlError("The expression ended early.");
  return parts.slice(1).reduce((acc, part) => rawMul(acc, part), first);
}

/**
 * The same 1-and-EML tree. Hash-consing makes that one node inside a circuit.
 * A field is built in an earlier circuit, so its integer 0 is a second copy.
 */
function sameShape(node: Node, pattern: Node): boolean {
  if (node === pattern) return true;
  if (node.type !== pattern.type) return false;
  if (node.type === "eml" && pattern.type === "eml") return sameShape(node.a, pattern.a) && sameShape(node.b, pattern.b);
  if (node.type === "var" && pattern.type === "var") return node.name === pattern.name;
  if (node.type === "input" && pattern.type === "input") {
    return Object.is(node.value.re, pattern.value.re) && Object.is(node.value.im, pattern.value.im);
  }
  return node.type === "one";
}

/**
 * A field's integer 0: the zero program built in an earlier circuit, as typed
 * 0, 0.0 or 1−1. It is a real zero, and cos of a real zero of either sign is
 * the real 1. Products and sums with it keep refusing.
 * A zero whose signed parts are not tracked (i·0, 0/i, 0−0·i build the same
 * program) is not one: cos(0−0i) is 1+0i, and −cos of it is on the lower bank.
 */
function fieldZero(node: Node): boolean {
  if (node === tZero()) return false;
  return (
    provenInteger(node) === BigInt(0) &&
    !isComplexZero(node) &&
    !isUnverified(node) &&
    !isExactUnsure(node) &&
    !dependsOnUnverified(node) &&
    sameShape(node, tZero())
  );
}

/** The integer 0 or an input +0. A computed zero is not one: folding it to the shared leaf changes a later sign. */
function literalPositiveZero(node: Node): boolean {
  if (node === tZero()) return true;
  return node.type === "input" && certifiedZeroSign(node) === 1;
}


/**
 * A flat product. The parser rebalances (cos(2)·i)·0 into cos(2)·(i·0), and
 * that +0 then takes cos(2)'s sign. A zero times a non-real factor has no
 * certified sign unless every grouping is +0.
 */
export function productOf(parts: Node[]): Node {
  if (parts.length === 1) {
    const only = parts[0];
    if (!only) throw new EmlError("The expression ended early.");
    return only;
  }
  const zero = parts.some((part) => certifiedZeroSign(part) !== null);
  const nonReal = parts.some((part) => definitelyNonReal(part));
  if (parts.length >= 3 && zero && nonReal) {
    if (positiveZeroProduct(parts)) return tZero();
    const node = refusedForSign(markUnverified(rawProduct(parts)));
    if (parts.every((part) => certifiedZeroSign(part) !== null || provenFinite(part))) zeroExponents.add(node);
    return node;
  }
  return balancedMul(parts);
}

function factorIsReal(node: Node): boolean {
  if (realSigns.has(node)) return true;
  const v = node.type === "input" ? node.value : knownValue(node);
  if (v && imagZero(v) && Number.isFinite(v.re)) return true;
  const range = rangeOf(node);
  return !!range.re && !!range.im && range.im.lo === 0 && range.im.hi === 0 && Number.isFinite(range.re.lo) && Number.isFinite(range.re.hi);
}

/**
 * A finite factor whose angle is not a quarter turn. 1+i is one.
 * An unknown range is not this: the product word still has to run.
 */
function offAxis(node: Node): boolean {
  if (factorQuarter(node) !== null) return false;
  const v = node.type === "input" ? node.value : knownValue(node);
  if (v && Number.isFinite(v.re) && Number.isFinite(v.im)) return v.re !== 0 && v.im !== 0;
  const range = rangeOf(node);
  if (!range.re || !range.im) return false;
  const ends = [range.re.lo, range.re.hi, range.im.lo, range.im.hi];
  if (!ends.every((end) => Number.isFinite(end))) return false;
  const reOff = range.re.hi < 0 || range.re.lo > 0;
  const imOff = range.im.hi < 0 || range.im.lo > 0;
  return reOff && imOff;
}

export function tMul(a: Node, b: Node): Node {
  return foldSmallInts("mul", a, b, tMulBuild(a, b));
}

function tMulBuild(a: Node, b: Node): Node {
  if (imagAxisZeros.has(a) || imagAxisZeros.has(b)) {
    const z = imagAxisZeros.has(a) ? a : b;
    const other = imagAxisZeros.has(a) ? b : a;
    const s = other.type === "one" ? 1 : (nonzeroRealSign(other) ?? realFactorSign(other));
    if (s !== null && factorIsReal(other) && provenFinite(other) && !mayBeInfinite(other)) {
      const imNeg = complexImagSign(z) === -1;
      return imagAxisZero(s === 1 ? imNeg : !imNeg);
    }
    return refuseUnsignedZero(other);
  }
  // An unsigned 0 from finite/(±∞i) or pure-imag/(±∞) multiplied by a proven finite
  // non-variable stays unsigned 0 rather than certifying a real −0; otherwise refuse
  // so loaded words with a variable binding cannot certify a real −0.
  if (unsignedZeros.has(a) || unsignedZeros.has(b)) {
    const uZero = unsignedZeros.has(a) ? a : b;
    const other = unsignedZeros.has(a) ? b : a;
    if (
      unsignedZeros.has(other) ||
      (!hasVar(other) &&
        provenFinite(other) &&
        !nonFiniteFactor(other) &&
        !mayBeInfinite(other) &&
        !isUnverified(other) &&
        !isExactUnsure(other) &&
        !dependsOnUnverified(other))
    ) {
      return uZero;
    }
    return refuseUnsignedZero(other);
  }
  // 0 · ∞ is indeterminate. A known −∞ is not a finite negative factor, so it must not become −0.
  // (i·∞)·0 is I(NaN). A direction is not always nonFiniteFactor, and the product word prints 0.
  const infiniteFactor = (n: Node) =>
    nonFiniteFactor(n) || directionOf(n) !== null || realInfinitySign(n) !== null || (mayBeInfinite(n) && !provenFinite(n));
  if ((certifiedZeroSign(a) !== null && infiniteFactor(b)) || (certifiedZeroSign(b) !== null && infiniteFactor(a))) {
    const pole = infiniteFactor(a) ? a : b;
    return markMaybeInfinite(naiveIndeterminate(pole), a, b);
  }
  // sign(0·a) is sign(a) whenever that sign is certified. The product word
  // collapses it, so the leaf is chosen here for every path that can see a.
  const za = certifiedZeroSign(a);
  const zb = certifiedZeroSign(b);
  if (za !== null || zb !== null) {
    // (−0)·(−0) is +0. The product word prints −0 and exact mode refuses it;
    // negating that refusal certified +0.
    if (za !== null && zb !== null) return za === zb ? tZero() : negativeZero();
    const zSign = (za ?? zb) as -1 | 1;
    const other = za !== null ? b : a;
    if (isUnverified(other) || isExactUnsure(other) || dependsOnUnverified(other)) return markUnverified(rawMul(a, b));
    const sign = zeroProductSign(other);
    // A variable is bound later. The product word reads that value, which is
    // how x·0 keeps the sign of the binding.
    // +0 times a positive power or tanh(positive) uses that same product word.
    // A +0 leaf would flip under a later negation, and that −0 is not the 0
    // the product word certifies. −0 times one of these stays unverified:
    // the product word's 0 and a −0 leaf are different certificates.
    const zeroNode = za !== null ? a : b;
    // A recorded sign is a certified nonzero real: the leaf follows sign(0·a) = sign(a).
    const recorded = realSigns.get(other);
    if (recorded !== undefined) return zSign === recorded ? tZero() : negativeZero();
    if (positiveReals.has(other)) {
      // Literal +0 uses the product word. A computed zero, or −0, stays unverified.
      if (zSign === -1 || !literalPositiveZero(zeroNode)) return refusedForSign(refuseZeroProduct(a, b, other));
    } else if (other.type !== "var") {
      // A computed +0 times a pure imaginary factor is not the integer 0·i that
      // cos(0) needs. (0.1+0.2−0.3)·7 is a real factor and keeps its sign.
      if (zSign === 1 && !literalPositiveZero(zeroNode) && pureImagFactor(other)) return refusedForSign(refuseZeroProduct(a, b, other));
      // +0 times a certified positive real, a cap-erased tiny, or a pure
      // imaginary factor. cos(0) multiplies 0 by i and needs that +0.
      if (sign === 1 && zSign === 1 && (factorIsReal(other) || pureImagFactor(other))) return tZero();
      if (!factorIsReal(other)) {
        // 10^309 is a proven integer whose float range overflowed, so it is not
        // a ranged real. The sign is the integer's. Integer 0 is not this: it is
        // already a ranged +0, and a negative integer must not certify as +0.
        const n = provenInteger(other);
        if (n !== undefined && n !== BigInt(0)) return terminalZero(a, b, other, zSign === (n < BigInt(0) ? -1 : 1) ? 1 : -1);
        // (3·π)/2 has no stored range: combine keeps a quotient unknown without a
        // float reading. The enclosure is still a positive real, so 0 times it is +0.
        const q = quotientFactorSign(other);
        if (q !== null) return terminalZero(a, b, other, zSign === q ? 1 : -1);
        return refusedForSign(refuseZeroProduct(a, b, other));
      }
      // sign(0·a) = sign(a) for a certified real.
      if (sign !== null) return zSign === sign ? tZero() : negativeZero();
      // realFactorSign is null. The enclosure does not decide the sign, whether
      // or not the factor is proven finite. The product word would print a zero.
      return refusedForSign(refuseZeroProduct(a, b, other));
    }
  }
  // Carry the angle. Two infinities add their quarter turns. A factor off an
  // axis has no quarter turn, and the product word would still certify a real ∞.
  const dirA = directionOf(a);
  const dirB = directionOf(b);
  if (dirA && dirB) return rememberDirection(dirA.magnitude, dirA.quarter + dirB.quarter);
  if (dirA && offAxis(b)) return markUnverified(markInfiniteSource(rawMul(a, b)));
  if (dirB && offAxis(a)) return markUnverified(markInfiniteSource(rawMul(a, b)));
  const quarterA = dirA ? null : factorQuarter(a);
  const quarterB = dirB ? null : factorQuarter(b);
  if (dirA && quarterB !== null) return rememberDirection(dirA.magnitude, dirA.quarter + quarterB);
  if (dirB && quarterA !== null) return rememberDirection(dirB.magnitude, dirB.quarter + quarterA);
  // An infinity off the axes, such as ln(ln(0)) = ∞ + iπ, turned by i is −π + ∞i.
  // The product word prints a real ∞, and a result read off it was certified:
  // 1 + exp(−(ln(ln(0))·i)) was 1, though that exp has no limit.
  const turned = (inf: Node, quarter: number | null) =>
    (quarter === 1 || quarter === 3) && !directionOf(inf) && (nonFiniteFactor(inf) || mayBeInfinite(inf)) && offAxisInfinity(floatOf(inf));
  if (turned(a, quarterB) || turned(b, quarterA)) {
    return markUnverified(markInfiniteSource(rawMul(a, b)));
  }
  // An infinity with no recorded direction, times an axis factor. The product
  // word prints a real ∞ for a non-real one ((x/y)·1 at x = cos(2)·i, y = −0
  // printed ∞ for ∞i), and drops the sign of a −∞ on the left ((x/y)·1 at
  // x = −1/0, y = 1 printed ∞). Only a float reading of +∞ on the left, or a
  // real ±∞ on the right, keeps the word. So does ±∞ beside a finite nonzero
  // imaginary part (ln(−∞)·2): the engine scales that one at the root.
  const kept = (v: { re: number; im: number } | null, left: boolean) =>
    !v ||
    (Number.isFinite(v.re) && Number.isFinite(v.im)) ||
    (v.im === 0 && (v.re === Infinity || (!left && v.re === -Infinity))) ||
    (Math.abs(v.re) === Infinity && Number.isFinite(v.im) && v.im !== 0);
  const undirected = (inf: Node, quarter: number | null, left: boolean) =>
    quarter !== null &&
    !directionOf(inf) &&
    !((quarter === 0 || quarter === 2) && poleSignOf(inf) !== null) &&
    (nonFiniteFactor(inf) || mayBeInfinite(inf)) &&
    !kept(floatOf(inf), left);
  if (undirected(a, quarterB, true) || undirected(b, quarterA, false)) {
    return markUnverified(markInfiniteSource(rawMul(a, b)));
  }
  const product = propagateMulSeriesError(derive("mul", carryTinyScale(rawMul(a, b), a, b, "mul"), a, b), a, b);
  // The product word keeps only the cosine of the right-hand factor when the
  // left one is −∞, so ln(0)*2 comes out +∞. Negating makes the sign the
  // product of the two signs. An infinity on the right already has that sign.
  const direction = realDirection(b);
  const out = negativeRealInfinity(a) && direction !== null && direction !== 0 ? tNeg(product) : product;
  // A pole times a finite real keeps the value and drops the pole sign, so
  // (1/(π−π)·(−1))^3 read +∞. The sign is the product of the two signs.
  return notePoleProduct(out, a, b);
}

/** Record the real-pole sign of a product. The circuit is unchanged. */
function notePoleProduct(out: Node, a: Node, b: Node): Node {
  if (isUnverified(out) || isExactUnsure(out) || dependsOnUnverified(out)) return out;
  const pa = poleSignOf(a);
  const pb = poleSignOf(b);
  if (pa !== null && pb !== null) {
    notePoleSign(out, pa === pb ? 1 : -1);
    if (bareSafeInfinity(a) && bareSafeInfinity(b)) bareSafe.add(out);
    return out;
  }
  const pole = pa ?? pb;
  if (pole === null) return out;
  const other = pa !== null ? b : a;
  if (directionOf(other) || !factorIsReal(other)) return out;
  const sign = nonzeroRealSign(other);
  if (sign === null) return out;
  // Note a sign only where the bare product word reads it too: a bare-safe pole times a
  // proven integer. Any other factor (cos(2), sqrt(2), a note-only pole) left a sign that
  // sums and reciprocals then certified while the word read the other one.
  if (provenInteger(other) === undefined || !bareSafeInfinity(pa !== null ? a : b)) return out;
  notePoleSign(out, pole === sign ? 1 : -1);
  bareSafe.add(out);
  return out;
}

function naiveIndeterminate(pole: Node): Node {
  return naiveSub(pole, pole);
}

const DIV_WORD = "111yEE1EE1xE1EE1E";
const MUL_WORD = "1111xEE1EEyE1EE1E";

function matchXY(node: Node, word: string): { x: Node; y: Node } | null {
  type T = { k: "1" } | { k: "x" } | { k: "y" } | { k: "E"; a: T; b: T };
  const st: T[] = [];
  for (const c of word) {
    if (c === "1") st.push({ k: "1" });
    else if (c === "x" || c === "y") st.push({ k: c });
    else {
      const b = st.pop();
      const a = st.pop();
      if (!a || !b) return null;
      st.push({ k: "E", a, b });
    }
  }
  const root = st[0];
  const bind: { x?: Node; y?: Node } = {};
  const go = (u: T, m: Node): boolean => {
    if (u.k === "1") return m.type === "one";
    if (u.k === "x" || u.k === "y") {
      if (bind[u.k] && bind[u.k] !== m) return false;
      bind[u.k] = m;
      return true;
    }
    return m.type === "eml" && go(u.a, m.a) && go(u.b, m.b);
  };
  if (!root || !go(root, node) || !bind.x || !bind.y) return null;
  return { x: bind.x, y: bind.y };
}

/** An upper bound of log10|z| for a real whose float magnitude underflowed, or null. */
function log10Hi(node: Node, depth: number): number | null {
  if (depth > 6) return null;
  const dec = decadeOf(node);
  if (dec !== undefined) return dec + 1;
  const expArg = factsOf(node).builtFrom?.expArg;
  if (expArg) {
    const k = approxValue(expArg);
    if (k && k.im === 0 && Number.isFinite(k.re)) return k.re / Math.log(10) + 1e-6;
  }
  const known = approxValue(node);
  if (known) {
    const m = Math.hypot(known.re, known.im);
    if (m > 0 && Number.isFinite(m)) return Math.log10(m) + 1e-6;
  }
  const div = matchXY(node, DIV_WORD);
  if (div) {
    const a = log10Hi(div.x, depth + 1);
    const b = log10Lo(div.y, depth + 1);
    if (a !== null && b !== null) return a - b;
  }
  const mul = matchXY(node, MUL_WORD);
  if (mul) {
    const a = log10Hi(mul.x, depth + 1);
    const b = log10Hi(mul.y, depth + 1);
    if (a !== null && b !== null) return a + b;
  }
  return null;
}

function log10Lo(node: Node, depth: number): number | null {
  if (depth > 6) return null;
  const dec = decadeOf(node);
  if (dec !== undefined) return dec;
  const expArg = factsOf(node).builtFrom?.expArg;
  if (expArg) {
    const k = approxValue(expArg);
    if (k && k.im === 0 && Number.isFinite(k.re)) return k.re / Math.log(10) - 1e-6;
  }
  const known = approxValue(node);
  if (known) {
    const m = Math.hypot(known.re, known.im);
    if (m > 0 && Number.isFinite(m)) return Math.log10(m) - 1e-6;
  }
  const div = matchXY(node, DIV_WORD);
  if (div) {
    const a = log10Lo(div.x, depth + 1);
    const b = log10Hi(div.y, depth + 1);
    if (a !== null && b !== null) return a - b;
  }
  const mul = matchXY(node, MUL_WORD);
  if (mul) {
    const a = log10Lo(mul.x, depth + 1);
    const b = log10Lo(mul.y, depth + 1);
    if (a !== null && b !== null) return a + b;
  }
  return null;
}

/** ceil(3·log10|z|) from a decimal magnitude, one decade loose, for a float that underflowed to 0. */
function tinyTailExp(node: Node): number | null {
  const hi = log10Hi(node, 0);
  if (hi === null || !Number.isFinite(hi)) return null;
  return Math.ceil(3 * hi) + 1;
}

function magnitudeExp(node: Node): number | null {
  const dec = decadeOf(node);
  if (dec !== undefined) return dec + 1;
  const v = approxValue(node) ?? floatOf(node);
  if (!v) return null;
  const m = Math.hypot(v.re, v.im);
  if (!Number.isFinite(m) || m === 0) return null;
  return Math.ceil(Math.log10(m));
}

function propagateMulSeriesError(out: Node, a: Node, b: Node): Node {
  const errA = maxSeriesErrorExp(a);
  const errB = maxSeriesErrorExp(b);
  if (errA !== undefined) {
    const expB = magnitudeExp(b);
    if (expB === null) {
      if (!exactZero(b)) markUnverified(out);
    } else if (expB > 0) {
      markSeriesError(out, errA + expB);
    }
  }
  if (errB !== undefined) {
    const expA = magnitudeExp(a);
    if (expA === null) {
      if (!exactZero(a)) markUnverified(out);
    } else if (expA > 0) {
      markSeriesError(out, errB + expA);
    }
  }
  return out;
}

/** Operands of a quotient word, so a series-error check can read them after the float magnitude underflows. */
const divOperands = new WeakMap<Node, { num: Node; den: Node }>();

/** Sign of a real quotient, or of the negation of one. Null when the enclosure does not decide. */
function quotientFactorSign(node: Node): -1 | 1 | null {
  const of = (part: Node): -1 | 1 | null => {
    const ops = divOperands.get(part);
    return ops ? realDivSign(ops.num, ops.den) : null;
  };
  const direct = of(node);
  if (direct !== null) return direct;
  const neg = factsOf(node).builtFrom?.negOf ?? factsOf(node).builtFrom?.negationOf;
  if (!neg) return null;
  const inner = of(neg);
  return inner === null ? null : inner === 1 ? -1 : 1;
}

/** Drop the recorded quotient operands. The load-bearing harness calls this; nothing else does. */
export function suspendDivOperands(node: Node): { restore: () => void; stripped: boolean } {
  const prev = divOperands.get(node);
  if (!prev) return { stripped: false, restore() {} };
  divOperands.delete(node);
  return {
    stripped: true,
    restore() {
      divOperands.set(node, prev);
    },
  };
}

/**
 * |node| > 10^exp, from a finite magnitude or from ln of a known decade.
 * A float of ln(10^(−320)) is −∞; the exact modulus is still about 737.
 */
function provenAbsAtLeast(node: Node, exp: number, depth: number): boolean {
  if (depth > 8) return false;
  const direct = magnitudeExp(node);
  // ceil(log10|z|) >= exp + 1 means |z| > 10^exp.
  if (direct !== null && direct > exp) return true;
  const arg = factsOf(node).builtFrom?.lnArg;
  if (arg) {
    const d = decadeOf(arg);
    if (d !== undefined && d <= -2) {
      // |x| < 10^(d+1), so |ln x| > −(d+1)·ln 10.
      const minAbs = -(d + 1) * Math.LN10;
      if (minAbs > 10 ** exp) return true;
    } else if (d !== undefined && d >= 1) {
      const minAbs = d * Math.LN10;
      if (minAbs >= 10 ** exp) return true;
    }
  }
  const div = divOperands.get(node);
  if (div && provenAbsAtLeast(div.num, exp + 1, depth + 1) && provenAbsAtMost(div.den, 0, depth + 1)) return true;
  const neg = factsOf(node).builtFrom?.negOf ?? factsOf(node).builtFrom?.negationOf;
  if (neg) return provenAbsAtLeast(neg, exp, depth + 1);
  return false;
}

/** |node| ≤ 10^exp. */
function provenAbsAtMost(node: Node, exp: number, depth: number): boolean {
  if (depth > 8) return false;
  const direct = magnitudeExp(node);
  if (direct !== null && direct <= exp) return true;
  const d = decadeOf(node);
  if (d !== undefined && d < exp) return true;
  const neg = factsOf(node).builtFrom?.negOf ?? factsOf(node).builtFrom?.negationOf;
  if (neg) return provenAbsAtMost(neg, exp, depth + 1);
  return false;
}

function propagateDivSeriesError(out: Node, a: Node, b: Node): Node {
  const errA = maxSeriesErrorExp(a);
  if (errA !== undefined) {
    let expB = magnitudeExp(b);
    // Float64 turns ln(10^(−320))/(10^(−130)−0.5) into ∞/finite. The modulus is
    // finite and at least 1, so the dropped term does not grow. Leave it on the
    // numerator; copying a refusal here made the whole quotient unverified.
    if (expB === null && provenAbsAtLeast(b, 0, 0)) expB = 0;
    if (expB === null) markUnverified(out);
    else if (expB < 0) markSeriesError(out, errA - expB);
  }
  return out;
}

function expArgument(node: Node): Node | null {
  if (node.type === "eml" && node.b.type === "one") return node.a;
  return null;
}

function moderateExponent(node: Node): boolean {
  const re = rangeOf(node).re;
  if (provenInteger(node) !== undefined) return true;
  if (!re) return false;
  return Math.abs(re.lo) < 40 && Math.abs(re.hi) < 40;
}

/**
 * Annex G quotient by an infinity, as a signed zero, or null when a sign is not
 * certified. A real ±∞ with no explicit imaginary zero divides each part and a
 * real numerator stays real. Every other infinite denominator uses the _Cdivd box.
 */
const annexZeros = new WeakSet<Node>();

/** A zero whose signs Annex G's infinity quotient already fixed. The parser must not refuse it. */
export function certifiedInfQuotient(node: Node): boolean {
  return annexZeros.has(node);
}

function annexZero(reNeg: boolean, imNeg: boolean): Node {
  const leaf = freshInput({ re: reNeg ? -0 : 0, im: imNeg ? -0 : 0 }, reNeg || imNeg ? "-0" : "0");
  if (imNeg) {
    markComplexZero(leaf);
    markNegImagComplexZero(leaf);
  }
  annexZeros.add(leaf);
  return leaf;
}

function annexInfQuotient(a: Node, b: Node): Node | null {
  const va = a.type === "one" ? { re: 1, im: 0 } : a.type === "input" ? a.value : floatOf(a);
  const vb = b.type === "input" ? b.value : floatOf(b);
  if (!va || !vb) return null;
  if (!Number.isFinite(va.re) || !Number.isFinite(va.im)) return null;
  if (Number.isNaN(vb.re) || Number.isNaN(vb.im)) return null;
  const cInf = !Number.isFinite(vb.re);
  const dInf = !Number.isFinite(vb.im);
  if (!cInf && !dInf) return null;
  const clear = (x: number) => !Number.isFinite(x) || x === 0 || Math.abs(x) > 1e-8;
  if (!clear(va.re) || !clear(va.im) || !clear(vb.re) || !clear(vb.im)) return null;
  // A real over a pure imaginary infinity stays on the imaginary-zero word. A signed
  // input there is a complex zero: its reciprocal became a real ∞ and z^0 became 1.
  // A negated real (−3) carries imag −0. It is still a real numerator: the pure-imaginary
  // infinity case is left to the refusal below, which does not trust the gates' −0.
  // A complex zero (−0 − 0i) is not a real. Both parts infinite is not one axis.
  const imagZero = va.im === 0 || Object.is(va.im, -0);
  const realNonzero = Number.isFinite(va.re) && va.re !== 0 && !Object.is(va.re, -0);
  const numReal = imagZero && (!Object.is(va.im, -0) || realNonzero);
  const denPureImag = dInf && !cInf && (vb.re === 0 || Object.is(vb.re, -0));
  const denPureReal = cInf && !dInf && vb.im === 0 && !Object.is(vb.im, -0);
  // i/(±∞) and 1/(±i∞) stay on the axis word. 0 − i is C(0, −1), not I(−1),
  // so only a pure imaginary factor is skipped, not every zero real part.
  if ((numReal && denPureImag) || (isUnitImag(a) && denPureReal) || (cInf && dInf)) return null;
  const quot = (p: number, u: number): number => ((p < 0 || Object.is(p, -0)) !== (u < 0) ? -0 : 0);
  if (cInf && !dInf && vb.im === 0 && !Object.is(vb.im, -0) && !explicitImagOnInf.has(b)) {
    const re = quot(va.re, vb.re);
    if (va.im === 0 && !Object.is(va.im, -0)) return Object.is(re, -0) ? negativeZero() : tZero();
    return annexZero(Object.is(re, -0), Object.is(quot(va.im, vb.re), -0));
  }
  const cPrime = cInf ? Math.sign(vb.re) : Object.is(vb.re, -0) ? -0 : 0;
  const dPrime = dInf ? Math.sign(vb.im) : Object.is(vb.im, -0) ? -0 : 0;
  const reComb = va.re * cPrime + va.im * dPrime;
  const imComb = va.im * cPrime - va.re * dPrime;
  if (!Number.isFinite(reComb) || !Number.isFinite(imComb)) return null;
  const zt = (comb: number): number | null => {
    if (Object.is(comb, -0) || comb === 0) return comb;
    if (Math.abs(comb) < 1e-6) return null;
    return comb < 0 ? -0 : 0;
  };
  const re = zt(reComb);
  const im = zt(imComb);
  if (re === null || im === null) return null;
  return annexZero(Object.is(re, -0), Object.is(im, -0));
}

export function tDiv(a: Node, b: Node): Node {
  const out = quotientWord(a, b, tDivBuild(a, b));
  // A nonzero real over a certified ±0 is a real ±∞ with the IEEE sign.
  const zDen = certifiedZeroSign(b);
  const sa = zDen !== null && certifiedZeroSign(a) === null ? (a.type === "one" ? 1 : nonzeroRealSign(a)) : null;
  if (zDen !== null && sa !== null && provenFinite(a)) {
    notePoleSign(out, sa === zDen ? 1 : -1);
    // An integer over a zero: the div word reads the sign. cos(2)/0 reads it only from the note.
    if (a.type === "one" || provenInteger(a) !== undefined) bareSafe.add(out);
  }
  return out;
}

function holdsNode(root: Node, target: Node): boolean {
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  while (stack.length) {
    const n = stack.pop() as Node;
    if (n === target) return true;
    if (seen.has(n)) continue;
    seen.add(n);
    if (n.type === "eml") stack.push(n.a, n.b);
  }
  return false;
}

/** −i∞ made by a positive real over +0i: its real zero is +0. */
const plainImagInfinity = new WeakSet<Node>();

function tDivBuild(a: Node, b: Node): Node {
  // I(y) / r scales the imaginary sign. 1/I(±0) is an imaginary infinity, not a real one.
  if (imagAxisZeros.has(a) && !imagAxisZeros.has(b)) {
    const s = b.type === "one" ? 1 : (nonzeroRealSign(b) ?? realFactorSign(b));
    if (s !== null && factorIsReal(b) && provenFinite(b) && !mayBeInfinite(b)) {
      const imNeg = complexImagSign(a) === -1;
      return imagAxisZero(s === 1 ? imNeg : !imNeg);
    }
  }
  if (imagAxisZeros.has(b) || imagAxisZeros.has(a)) return markMaybeInfinite(refuseUnsignedZero(imagAxisZeros.has(b) ? a : b), a, b);
  // Dividing by an unsigned 0 (from finite/(±∞i) or pure-imag/(±∞)) cannot certify
  // a real ±∞; dividing an unsigned 0 by a proven finite nonzero or infinity stays
  // unsigned 0 rather than certifying a real −0.
  if (unsignedZeros.has(b)) return markMaybeInfinite(refuseUnsignedZero(a), a, b);
  if (unsignedZeros.has(a)) {
    const dirDen = directionOf(b);
    const poleDen = dirDen ? null : realInfinitySign(b);
    if (
      !hasVar(b) &&
      !isUnverified(b) &&
      !isExactUnsure(b) &&
      !dependsOnUnverified(b) &&
      (dirDen ||
        poleDen !== null ||
        (provenFinite(b) &&
          !mayBeInfinite(b) &&
          (nonzeroRealSign(b) !== null || factorQuarter(b) === 1 || factorQuarter(b) === 3)))
    ) {
      return a;
    }
    return markMaybeInfinite(refuseUnsignedZero(b), a, b);
  }
  // A finite numerator over a directed infinity is 0. The quotient word can
  // leave a signed zero in the opposite direction. Over ±∞, a real numerator
  // gives the IEEE sign: 1/ln(0) is −0. A real numerator whose sign is not
  // certified is refused; a non-real one keeps the 0. A recorded real pole such as
  // 1/(−0) is the same real infinity: x²/(1/(−x)) at x = 0 is +0/(−∞) = −0.
  // A finite numerator over a complex infinity (one infinite part beside a nonzero
  // finite one), such as ln(−0) = −∞ + iπ or 2·ln(−0), is a zero whose parts take
  // their signs from Annex G's complex quotient: 1/ln(−0) is −0 − 0i and
  // −1/ln(−0) is +0 + 0i. The div word printed 0 and −0, the other way round, and
  // a recorded direction on 2·ln(−0) says only "−∞". That zero is refused. A real
  // infinity (∞ − ln 0) keeps the reading below.
  const numFloatFinite = (node: Node): boolean => {
    if (node.type === "one") return true;
    if (node.type === "input") return Number.isFinite(node.value.re) && Number.isFinite(node.value.im);
    const v = floatOf(node);
    return !!v && Number.isFinite(v.re) && Number.isFinite(v.im);
  };
  // (1/0)·i reads a real +∞ in float, and the quotient's zero signs were taken from that: (2·i)/((1/0)·i)
  // printed −0 for +0, and so did −2 over it. An imaginary or negative real numerator over such a divisor is refused.
  if (mayBeInfinite(b) && !directionOf(b) && !hasVar(a) && !hasVar(b) && (pureImagFactor(a) || nonzeroRealSign(a) === -1) && holdsNode(b, tI()) && floatOf(b)?.im === 0) return refusedForSign(markUnverified(rawDiv(a, b)));
  // A small decimal over an off-axis leaf is built as a reciprocal and its zero's sign is lost: 10^(−5)/(−∞ + i)
  // printed +0 for −0 − 0i. Refused; a corrected zero here would be read by later roots and logs.
  const small = offAxisInfLeaf(b) !== null && provenInteger(a) === undefined ? exactDecimalOf(a) : null;
  if (small && small.n !== BigInt(0) && Math.abs(Number(small.n) / 10 ** small.s) < 0.01) return refusedForSign(markUnverified(rawDiv(a, b)));
  if ((mayBeInfinite(b) || directionOf(b) || realInfinitySign(b) !== null) && !hasVar(a) && !hasVar(b) && (provenFinite(a) || numFloatFinite(a)) && factsOf(b).infinity?.kind !== "overflow") {
    // 1/tan(π/2 + kπ) = cot(π/2 + kπ) = 0, independent of whether float64's π rounds off-axis at the pole.
    if (isSymbolicTanPoleReciprocal(a, b)) return tZero();
    const annexed = annexInfQuotient(a, b);
    if (annexed) return annexed;
    let vb: { re: number; im: number } | null = null;
    try {
      vb = evaluateReport(b).value;
    } catch {
      vb = null;
    }
    const offAxis = (x: number) => Number.isNaN(x) || (Number.isFinite(x) && x !== 0);
    if (!vb || (!Number.isFinite(vb.re) && offAxis(vb.im)) || (!Number.isFinite(vb.im) && offAxis(vb.re))) return refusedForSign(markUnverified(rawDiv(a, b)));
    // 2·ln(−0) and ln(−0)/2 read −∞: the angle is inside, and the quotient's sign with it.
    if (!Number.isFinite(vb.re) || !Number.isFinite(vb.im)) {
      if (holdsAngledLn(b)) return refusedForSign(markUnverified(rawDiv(a, b)));
      // ln(0)/2 is −∞ with no recorded sign, and the quotient word printed 0 for
      // 1/(ln(0)/2). A zero that should be negative, or of unknown sign, is refused.
      if (!directionOf(b) && realInfinitySign(b) === null && !Number.isFinite(vb.re) && factorIsReal(a)) {
        const sa = certifiedZeroSign(a) ?? (a.type === "one" ? 1 : realFactorSign(a));
        // The float reading of an infinity not certified real ((i/0)/(−2) reads −∞) cannot say which axis it is on.
        if (sa === null || !(sa * Math.sign(vb.re) >= 0) || !factorIsReal(b)) return refusedForSign(markUnverified(rawDiv(a, b)));
      }
      // A real over an imaginary infinity with no recorded direction (i/0) is an imaginary zero whose real part is +0
      // (G.5.1): the quotient word's gates give −0 for a negative or unsigned numerator ((−3)/(i/0)), so refused unless +.
      if (!directionOf(b) && realInfinitySign(b) === null && Number.isFinite(vb.re) && !Number.isFinite(vb.im) && factorIsReal(a)) {
        const sa = certifiedZeroSign(a) ?? (a.type === "one" ? 1 : realFactorSign(a));
        if (sa !== 1) return refusedForSign(markUnverified(rawDiv(a, b)));
      }
    }
  }
  // A finite numerator over an infinity not certified real, with no direction or pole recorded ((i/0)/(−3π/2)): the zero's
  // parts take signs the gates read their own way, so it is refused.
  if (mayBeInfinite(b) && !directionOf(b) && realInfinitySign(b) === null && !factorIsReal(b) && !hasVar(a) && !hasVar(b) && !mayBeInfinite(a) && !isNonfiniteNode(a) && certifiedZeroSign(a) === null && !isUnverified(a) && !isExactUnsure(a) && !dependsOnUnverified(a) && !isUnverified(b) && !isExactUnsure(b) && !dependsOnUnverified(b)) {
    let vq: { re: number; im: number } | null = null;
    try {
      vq = evaluateReport(b).value;
    } catch {
      vq = null;
    }
    if (vq && (!Number.isFinite(vq.re) || !Number.isFinite(vq.im)) && !(vq.re === 0 && !Number.isNaN(vq.im)) && !(vq.im === 0 && Math.abs(vq.re) === Infinity && vq.re > 0)) return refusedForSign(markUnverified(rawDiv(a, b)));
  }
  const dirB = directionOf(b);
  const poleB = dirB ? null : realInfinitySign(b);
  const exactSign = exactRealSign(a);
  if (
    (dirB || poleB !== null) &&
    !directionOf(a) &&
    realInfinitySign(a) === null &&
    (provenFinite(a) || exactSign !== null || parsedFinite.has(a)) &&
    !isUnverified(a) &&
    !isExactUnsure(a) &&
    !dependsOnUnverified(a)
  ) {
    const quarter = dirB ? ((dirB.quarter % 4) + 4) % 4 : poleB === -1 ? 2 : 0;
    if ((quarter === 0 || quarter === 2) && (factorIsReal(a) || certifiedZeroSign(a) !== null || exactSign !== null)) {
      const sa = certifiedZeroSign(a) ?? realFactorSign(a) ?? exactSign;
      if (sa === null) return markUnverified(rawDiv(a, b));
      return sa === (quarter === 0 ? 1 : -1) ? tZero() : negativeZero();
    }
    // A real over ±i∞ is an imaginary zero (G.5.1), and its real part is whatever the divisor's real zero and the
    // numerator's sign make it: over −sqrt(ln(0)) = −0 − i∞ it is −0 for a positive real. The unsigned zero this
    // makes is only offered for a finite numerator with a range over the infinity 1/(+0i) (pinned by check 243);
    // an exact numerator (3π/2) or any other imaginary infinity is refused, so it cannot feed a sum or a cut.
    if ((quarter === 1 || quarter === 3) && !pureImagFactor(a) && (factorIsReal(a) || exactSign !== null)) {
      const sa = certifiedZeroSign(a) ?? realFactorSign(a) ?? exactSign;
      // A directed ±i∞ whose magnitude is a plain +∞ (i·±∞), not −sqrt(ln 0).
      const dir = directionOf(b);
      const mag = dir?.magnitude;
      const plainMag = mag?.type === "input" && mag.value.re === Infinity && mag.value.im === 0 && !Object.is(mag.value.im, -0);
      if (sa !== null && provenFinite(a) && plainMag) {
        const imagNeg = quarter === 1 ? sa === 1 : sa === -1;
        return imagAxisZero(imagNeg);
      }
      const plain = plainImagInfinity.has(b) && (certifiedZeroSign(a) ?? realFactorSign(a)) === 1 && provenFinite(a);
      if (!provenFinite(a) || (quarter === 3 && !plain)) return refusedForSign(markUnverified(rawDiv(a, b)));
    }
    if (quarter === 1 || quarter === 3 || pureImagFactor(a)) return unsignedZero();
    return tZero();
  }
  // A numerator with no range, no exact value and no parsed sign over a real infinity: the
  // quotient word's zero is signed by its gates, not by the numerator ((3π/2)/(−∞) printed 0,
  // and (−π/2)/(−∞) printed −0). The sign of that zero is not known: refused.
  if (
    (dirB || poleB !== null) &&
    !hasVar(a) &&
    !directionOf(a) &&
    realInfinitySign(a) === null &&
    // An overflowed finite real (exp(800)) has no certified sign here: its quotient's zero is refused too.
    !(isNonfiniteNode(a) && factsOf(a).infinity?.kind !== "overflow") &&
    !mayBeInfinite(a) &&
    certifiedZeroSign(a) === null &&
    !isUnverified(a) &&
    !isExactUnsure(a) &&
    !dependsOnUnverified(a) &&
    !provenFinite(a) &&
    rangeOf(a).re === null
  ) {
    const q = dirB ? ((dirB.quarter % 4) + 4) % 4 : poleB === -1 ? 2 : 0;
    if (q === 0 || q === 2) return refusedForSign(markUnverified(rawDiv(a, b)));
  }
  // An imaginary π-difference such as πi − πi is +0i (Annex G.5.2): a nonzero
  // real over +0i is ∓∞i (quarter 3 or 1), not a real pole.
  const angB = factsOf(b).angle;
  if (
    angB?.unit === "imag" &&
    angB.q.n === BigInt(0) &&
    !directionOf(a) &&
    poleSignOf(a) === null &&
    certifiedZeroSign(a) === null &&
    provenFinite(a) &&
    factorIsReal(a) &&
    !isUnverified(a) &&
    !isExactUnsure(a) &&
    !dependsOnUnverified(a)
  ) {
    const sa = a.type === "one" ? 1 : nonzeroRealSign(a);
    if (sa === null) return markUnverified(rawDiv(a, b));
    const plainInf = rememberDirection(tDiv(ONE, tZero()), sa === 1 ? 3 : 1);
    if (sa === 1) plainImagInfinity.add(plainInf);
    return plainInf;
  }
  // Any other quotient by an imaginary zero ((3π/2·2)/(10^400i − 10^400i) is −i∞) is an infinity on the imaginary axis whose
  // sign is not followed: the gates print ∞.
  if (angB?.unit === "imag" && angB.q.n === BigInt(0) && !hasVar(a) && !hasVar(b) && !isUnverified(a) && !isExactUnsure(a) && !dependsOnUnverified(a)) {
    return refusedForSign(markUnverified(rawDiv(a, b)));
  }
  // ±0 over a finite nonzero real: the sign is the product of the signs.
  // The quotient word prints an unsigned 0, so 0/(−(e^0.5)^2) was 0 and not −0.
  // A real denominator whose sign is not certified is refused.
  const zNum = certifiedZeroSign(a);
  if (zNum !== null && !dirB && certifiedZeroSign(b) === null && !mayBeInfinite(b) && !isUnverified(b) && !isExactUnsure(b) && !dependsOnUnverified(b)) {
    const sb = nonzeroRealSign(b);
    if (sb !== null) return zNum === sb ? tZero() : negativeZero();
    if (factorIsReal(b) && provenFinite(b)) return markUnverified(rawDiv(a, b));
  }
  // A real directed infinity over exact ±i (or a pure imaginary finite factor)
  // turns by −quarterB: +∞/i = −∞i (quarter 3), −∞/i = +∞i (quarter 1).
  // Odd-direction numerators such as (∞i)/2 and (∞i)/i stay unverified below.
  const dirA = directionOf(a);
  if (
    dirA &&
    !dirB &&
    !mayBeInfinite(b) &&
    !isUnverified(a) &&
    !isExactUnsure(a) &&
    !dependsOnUnverified(a) &&
    !isUnverified(b) &&
    !isExactUnsure(b) &&
    !dependsOnUnverified(b)
  ) {
    const qA = ((dirA.quarter % 4) + 4) % 4;
    const quarterB = factorQuarter(b);
    if ((qA === 0 || qA === 2) && (quarterB === 1 || quarterB === 3)) {
      return rememberDirection(dirA.magnitude, qA - quarterB);
    }
    // A real infinity over a finite nonzero real keeps its direction, turned by the divisor's sign.
    if ((qA === 0 || qA === 2) && (quarterB === 0 || quarterB === 2) && realFactorOrExact(b)) {
      return rememberDirection(dirA.magnitude, qA - quarterB);
    }
  }
  // (∞i)/2 is not the real infinity the quotient word prints.
  if (oddDirection(a) && !directionOf(b) && provenFinite(b)) return markUnverified(rawDiv(a, b));
  // exp(u)/exp(v) = exp(u − v) when the exponents are integers or small,
  // so exp(800)/exp(799) is e and not ∞/∞. A large complex exponent keeps
  // the quotient: rewriting it overflows.
  const u = expArgument(a);
  const v = expArgument(b);
  // An abs word is an exponential too. Rewriting it as its exponent leaves ±z.
  if (u && v && moderateExponent(u) && moderateExponent(v) && !isMarkedAbs(a) && !isMarkedAbs(b)) return tExp(tSub(u, v));
  const quotient = integerQuotient(a, b);
  if (quotient) return propagateDivSeriesError(quotient, a, b);
  const divided = derive("div", carryTinyScale(rawDiv(a, b), a, b, "div"), a, b);
  divOperands.set(divided, { num: a, den: b });
  return propagateDivSeriesError(divided, a, b);
}

/** A proven integer exponent, including negatives. A float that is not integral is not one. */
function integerExponent(node: Node): bigint | null {
  const tagged = provenInteger(node);
  if (tagged !== undefined) return tagged;
  const v = node.type === "input" ? node.value : knownValue(node);
  if (!v || v.im !== 0 || !Number.isInteger(v.re)) return null;
  return BigInt(v.re);
}

/** A positive integer power of a positive real. The power word drops that sign. */
function notePositivePower(node: Node, base: Node, exp: Node): void {
  if (isUnverified(node) || isExactUnsure(node)) return;
  const n = integerExponent(exp);
  if (n === null || n <= BigInt(0) || n > BigInt(32)) return;
  if (!factorIsReal(base)) return;
  const sign = realFactorSign(base);
  // An even power of a negative is positive too. Recording it made 0 times a
  // quotient certify 0 where that quotient's sign is not the same on every path.
  if (sign !== 1) return;
  const range = rangeOf(base).re;
  if (!range || range.lo === 0 || range.hi === 0) return;
  positiveReals.add(node);
}

/** A nonzero real to an integer power keeps a certified sign: (−π)^3 is negative, exp(0.5)^2 positive. */
function noteIntegerPowerSign(node: Node, base: Node, exp: Node): void {
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node)) return;
  const n = integerExponent(exp);
  if (n === null || n === BigInt(0) || n > BigInt(1_000_000) || n < BigInt(-1_000_000)) return;
  const sign = nonzeroRealSign(base);
  if (sign === null) return;
  noteRealSign(node, sign === -1 && n % BigInt(2) !== BigInt(0) ? -1 : 1);
}

/**
 * tanh of a positive real is positive, and the quotient that builds it has no
 * range. +0 times it is the product word's 0. A negative image is not recorded:
 * +0 times that image is −0, and (0·π)·tanh(−1) is the product word's 0.
 */
function notePositiveImage(node: Node, arg: Node, fn: (x: number) => number, lipschitz: number): void {
  if (isUnverified(node) || isExactUnsure(node)) return;
  const range = rangeOf(arg);
  if (!range.re || !range.im || range.im.lo !== 0 || range.im.hi !== 0) return;
  const lo = range.re.lo;
  const hi = range.re.hi;
  if (!Number.isFinite(lo) || !Number.isFinite(hi) || hi < lo) return;
  const width = hi - lo;
  if (width > 1e-4) return;
  const mid = (lo + hi) / 2;
  if (Math.abs(mid) > 1e8) return;
  const y = fn(mid);
  if (!Number.isFinite(y) || !Number.isFinite(lipschitz) || lipschitz < 0) return;
  const slack = width * lipschitz + 1e-12;
  if (y > slack && y - slack > 0) positiveReals.add(node);
}

/** A base whose value is finite, including a past-cap real known only by its decade. */
function finitePowerBase(a: Node): boolean {
  if (directionOf(a) || isNonfiniteNode(a) || realInfinitySign(a) !== null) return false;
  if (provenFinite(a)) return true;
  if (isUnverified(a) || isExactUnsure(a) || dependsOnUnverified(a)) return false;
  return decadeOf(a) !== undefined;
}

export function tPow(a: Node, b: Node): Node {
  if (imagAxisZeros.has(a)) return markMaybeInfinite(refuseUnsignedZero(b), a, b);
  // e^(−∞) is exp(−∞): the power word has no zero sign for 1/ln(e^(−∞)) to read.
  if (a === tE() && !isUnverified(b) && !isExactUnsure(b) && realInfinitySign(b) === -1) return tExp(b);
  const hidden = integerExponent(b) === null ? hiddenBank(a, "negative") : null;
  if (hidden) return hidden;
  if (unsignedZeros.has(a)) {
    if (!isComplexZero(b) && (exactZero(b) || signedZero(b))) return recognized(ONE);
    if (!hasVar(b) && !isUnverified(b) && !isExactUnsure(b) && !dependsOnUnverified(b)) {
      const exp = integerExponent(b);
      if (exp !== null && exp > BigInt(0)) return a;
      const rb = exactRationalOf(b);
      if (rb && rb.n > BigInt(0)) return a;
    }
    return markMaybeInfinite(refuseUnsignedZero(b), a, b);
  }
  // A non-integer power of a negative real stamped Im −0 reads the lower bank (lowerBankCut).
  if (lowerBankCut(a) && integerExponent(b) === null) {
    const m = belowCutMagnitude(a);
    return m ? onBank(tMul(tPow(m, b), tExp(tNeg(tMul(tI(), tMul(tPi(), b)))))) : noteFn(markUnverified(applyProgram("pow", { x: a, y: b })), "pow", a, b);
  }
  // x^0 = 1 for every finite x, 0^0 included: the IEEE pow convention, and v1.1's.
  // The power word evaluates ln(0) for a zero base and printed 0^0 as undefined.
  // An infinite base (ln(0)^0) keeps the word and stays undefined.
  // −0 is that zero too: IEEE pow(0, −0) is 1, and 0^−0 printed undefined.
  // A past-cap power of ten has a decade and no float range, so provenFinite
  // missed it and (tan(atan(10^(−400))))^0 stayed the power word.
  if ((exactZero(b) || signedZero(b) || zeroExponents.has(b)) && finitePowerBase(a)) return recognized(ONE);
  // (−0)^b. A positive odd integer keeps −0; every other positive real exponent is +0.
  // A negative odd integer of −0 is −∞; every other negative real exponent is +∞.
  // The power word evaluates exp(b·ln(−0)) and loses the sign, so (−0)^(−1) printed +∞.
  const baseZero = certifiedZeroSign(a);
  if (baseZero !== null && !isUnverified(b) && !isExactUnsure(b) && !dependsOnUnverified(b)) {
    const exp = integerExponent(b);
    if (exp !== null && exp > BigInt(0)) {
      return recognized(baseZero === -1 && exp % BigInt(2) === BigInt(1) ? negativeZero() : tZero());
    }
    if (exp !== null && exp < BigInt(0)) {
      const odd = exp % BigInt(2) !== BigInt(0);
      const negative = baseZero === -1 && odd;
      return safePole(notePoleSign(tInv(negative ? negativeZero() : tZero()), negative ? -1 : 1));
    }
    const rb = exactRationalOf(b);
    if (rb && rb.n > BigInt(0)) return recognized(tZero());
    if (rb && rb.n < BigInt(0)) return safePole(notePoleSign(tInv(tZero()), 1));
    // The sign is the range's: sqrt(2)^2 − 2 reads positive in float64 and is 0.
    const sb = approxValue(b) ? realDirection(b) : null;
    if (sb === 1) return recognized(tZero());
    if (sb === -1) return safePole(notePoleSign(tInv(tZero()), 1));
  }
  // An integer power multiplies the quarter turn. ^2 was the only case, so
  // (∞i)^3 stayed the power word and came out a real infinity.
  // A negative integer power is the same zero as 1 over that power. On the real
  // axis the zero keeps its sign: (−∞)^(−1) is −0, and (−∞)^(−2) is +0.
  // Off the axis it is the unsigned 0, the same 0 as 1/(∞i).
  // directionOf misses a pole (±1/±0). The power word then drops the sign,
  // so (−1/0)^3 printed +∞.
  // Any other exponent is not a quarter turn and must not be certified.
  const dir = directionOf(a);
  const pole = dir ? null : poleSignOf(a);
  // A positive integer power of an infinity whose sign is not read by its own circuit: the
  // power word drops or garbles it, and a compensating error elsewhere would pass for a value.
  if (!bareSafeInfinity(a) && (dir || pole !== null || mayBeInfinite(a) || isNonfiniteNode(a) || realInfinitySign(a) !== null)) {
    const e = integerExponent(b);
    if (e !== null && e > BigInt(0)) {
      // Keep the circuit the earlier rule built (a directed word, or the power word), so the
      // word opened fresh reads as it did before. Only the certificate is withdrawn.
      if (dir) {
        const turn = axisTurn(dir.quarter * Number(e % BigInt(4)));
        return markUnverified(markInfiniteSource(E(E(positiveRealInfinity(dir.magnitude), turn), ONE)));
      }
      return noteFn(markUnverified(markInfiniteSource(applyProgram("pow", { x: a, y: b }))), "pow", a, b);
    }
  }
  if (dir || pole !== null) {
    const exp = integerExponent(b);
    const quarter = dir ? dir.quarter : pole === -1 ? 2 : 0;
    if (exp !== null && exp > BigInt(0)) {
      // a is bareSafe here (the guard above refused every other infinity).
      const magnitude = dir ? dir.magnitude : pole === -1 ? domainNeg(a) : a;
      bareSafe.add(magnitude);
      return rememberDirection(magnitude, quarter * Number(exp % BigInt(4)));
    }
    if (exp !== null && exp < BigInt(0)) {
      const turn = Number((exp % BigInt(4) + BigInt(4)) % BigInt(4));
      const q = ((((quarter % 4) + 4) % 4) * turn) % 4;
      if (q === 2) return negativeZero();
      if (q === 1 || q === 3) return unsignedZero();
      return tZero();
    }
    if (dir) return noteFn(markUnverified(markInfiniteSource(applyProgram("pow", { x: a, y: b }))), "pow", a, b);
  }
  // (±i)^n is 1, i, −1 or −i. The power word leaves a residue: i^2 + 1 said "couldn't verify".
  const unit = factsOf(a).imaginaryUnit;
  if (unit) {
    const exp = integerExponent(b);
    if (exp !== null) return unitPower(Number((exp * BigInt(unit)) % BigInt(4)));
  }
  if (closedConstant(a) && closedConstant(b)) {
    // e^2 is a K 21 word without ln 0; the power word on e is K 45.
    if (a === tE() && provenInteger(b) === BigInt(2)) {
      const word = shortestWord(applyProgram("pow", { x: a, y: b }), ["e^2"]);
      if (word) return tagReal(word, Math.E ** 2);
    }
    // A small integer power is that integer when the integer is shorter: 2^2 is the K 39 word for 4.
    const ia = provenInteger(a);
    const ib = provenInteger(b);
    if (!buildingInteger() && ia !== undefined && ib !== undefined && ia >= BigInt(-64) && ia <= BigInt(64) && ib >= BigInt(0) && ib <= BigInt(64)) {
      const value = ia ** ib;
      if (value !== BigInt(0) && value >= BigInt(-64) && value <= BigInt(64)) {
        const int = integerNode(Number(value));
        if (preferShorter(applyProgram("pow", { x: a, y: b }), int) === int) return int;
      }
    }
  }
  const node = noteFn(applyProgram("pow", { x: a, y: b }), "pow", a, b);
  const errB = maxSeriesErrorExp(b);
  if (errB !== undefined && errB >= -14) return markUnverified(node);
  const errA = maxSeriesErrorExp(a);
  if (errA !== undefined) {
    const expA = magnitudeExp(a);
    const expB = magnitudeExp(b);
    if (expA === null || expB === null || errA + expB - expA >= -14) return markUnverified(node);
  }
  const ia = provenInteger(a);
  const ib = provenInteger(b);
  if (ia !== undefined && ib !== undefined && ib >= BigInt(0) && ib <= BigInt(10000) && intPowerFits(ia, ib, CIRCUIT_INT_DIGITS_MAX)) {
    return tagInteger(node, ia ** ib);
  }
  derivePow(node, a, b);
  notePositivePower(node, a, b);
  noteIntegerPowerSign(node, a, b);
  const va = approxValue(a);
  const vb = approxValue(b);
  if (va && vb && va.im === 0 && vb.im === 0 && va.re > 0 && Number.isFinite(vb.re)) {
    const re = va.re ** vb.re;
    // A float underflow is 0, and tagReal would store that as the integer 0.
    // The power is not that integer. The decade lets a later cancellation see it.
    // A float power is not the integer it may round to: 8^(3.3333333333333333e−1) is not 2.
    // A positive real to a real power is a positive real, even where float64 shows 0 or ∞.
    // The float alone read sqrt(2)^2 − 2 as a positive base: the ranges must show it.
    if (provenPositive(a) && provenReal(b)) noteRealSign(node, 1);
    // 10^(−k) with k a proven integer is exactly the decade −k, the same value the literal
    // 1e−k stores. Float64 still holds 10^(−300), so this is not only the underflow branch:
    // the exact decimal lets a residual tail see a point, not a one-ulp ball.
    const exactTen = ia === BigInt(10) && ib !== undefined && ib < BigInt(0) && ib >= BigInt(-1_000_000);
    if (exactTen && ib !== undefined) {
      noteDecade(node, Number(ib));
      if (ib >= BigInt(-DECIMAL_SCALE_MAX)) noteExactDecimal(node, { n: BigInt(1), s: Number(-ib) });
    }
    if (Number.isFinite(re) && re !== 0) tagFloat(node, { re, im: 0 }, positivePowerRange(a, b));
    else if (re === 0 && !exactTen) {
      const log10 = Math.log10(va.re) * vb.re;
      const decade = Math.floor(log10 + 1e-10);
      // Past 480 digits any other power spelling stays unresolved. Inside the cap, the
      // decade is what lets 1 ± 10^(−k) keep the small term. The ball adds the shortcut's
      // remainder, so the answer does not rest on 480 digits.
      // No decade past the cap: a series shortcut must not resolve tan(10^(−5000)).
      // The mark only refuses a later result that collapsed to a confident 0.
      if (Number.isFinite(decade) && -decade + 48 <= 480) noteDecade(node, decade);
      else if (Number.isFinite(decade)) noteLostTiny(node);
    }
  }
  return node;
}

function provenReal(node: Node): boolean {
  if (provenInteger(node) !== undefined || exactDecimalOf(node) !== null || exactRationalOf(node) !== null || factsOf(node).real) return true;
  const im = rangeOf(node).im;
  return !!im && im.lo === 0 && im.hi === 0;
}

function provenPositive(node: Node): boolean {
  const re = rangeOf(node).re;
  return provenReal(node) && !!re && re.lo > 0;
}

/** [lo, hi] grown by `ulps` of each end: the error of a float function of a few operations. */
function roundedOut(lo: number, hi: number, ulps: number): { lo: number; hi: number } {
  const by = (x: number) => (x === 0 ? 0 : Math.max(Math.abs(x) * Number.EPSILON, Number.MIN_VALUE) * ulps);
  return { lo: lo - by(lo), hi: hi + by(hi) };
}

/** a^b for a positive real a and a real b is monotone in each, so the corners bound it. Else null. */
function positivePowerRange(a: Node, b: Node): Range | null {
  const ra = rangeOf(a).re;
  const rb = rangeOf(b).re;
  if (!ra || !rb || !provenPositive(a) || !provenReal(b)) return null;
  const corners = [ra.lo ** rb.lo, ra.lo ** rb.hi, ra.hi ** rb.lo, ra.hi ** rb.hi];
  if (!corners.every((c) => Number.isFinite(c) && c > 0)) return null;
  return { re: roundedOut(Math.min(...corners), Math.max(...corners), 8), im: { lo: 0, hi: 0 } };
}

/**
 * The principal square root over a box off the cut, else null. Each part is
 * monotone there, apart from the real part at Im 0.
 */
function sqrtRange(range: Range): Range | null {
  const { re, im } = range;
  if (!re || !im || ![re.lo, re.hi, im.lo, im.hi].every((end) => Number.isFinite(end))) return null;
  const zero = { lo: 0, hi: 0 };
  if (im.lo === 0 && im.hi === 0) {
    if (re.lo >= 0) return { re: roundedOut(Math.sqrt(re.lo), Math.sqrt(re.hi), 2), im: zero };
    if (re.hi <= 0) return { re: zero, im: roundedOut(Math.sqrt(-re.hi), Math.sqrt(-re.lo), 2) };
    return null;
  }
  if (re.lo < 0 && im.lo <= 0 && im.hi >= 0) return null;
  const parts: { re: number; im: number }[] = [];
  const ys = im.lo < 0 && im.hi > 0 ? [im.lo, 0, im.hi] : [im.lo, im.hi];
  for (const x of [re.lo, re.hi]) {
    for (const y of ys) {
      const s = Math.sqrt((Math.abs(x) + Math.hypot(x, y)) / 2);
      const d = s === 0 ? 0 : Math.abs(y) / (2 * s);
      if (!Number.isFinite(s) || (y !== 0 && d === 0)) return null;
      const turn = y < 0 ? -1 : 1;
      parts.push(x >= 0 ? { re: s, im: turn * d } : { re: d, im: turn * s });
    }
  }
  const hull = (values: number[]) => roundedOut(Math.min(...values), Math.max(...values), 8);
  return { re: hull(parts.map((p) => p.re)), im: hull(parts.map((p) => p.im)) };
}

export function tSqr(t: Node): Node {
  // (±0)² is +0, as the typed x^2. The mul word of −0 certified no sign, and 1/ln of it printed 0.
  if (certifiedZeroSign(t) === -1) return tZero();
  const dir = directionOf(t);
  if (dir) return rememberDirection(dir.magnitude, dir.quarter * 2);
  const node = derive("mul", applyProgram("sqr", { x: t }), t, t);
  const v = approxValue(t);
  if (!v) return node;
  // A square that underflowed to 0 is not the integer 0.
  const tiny = (x: number, y: number) => x !== 0 && y !== 0 && x * y === 0;
  if (tiny(v.re, v.re) || tiny(v.im, v.im) || tiny(v.re, v.im)) return node;
  const square = { re: v.re * v.re - v.im * v.im, im: 2 * v.re * v.im };
  const int = provenInteger(t);
  if (int !== undefined && Number.isSafeInteger(square.re) && int * int === BigInt(square.re)) return tagExact(node, square);
  return tagFloat(node, square, rangeProduct(rangeOf(t), rangeOf(t)), int !== undefined);
}

export const tMinusOne = memo(() => tagReal(programNode("-1"), -1));

export const tTwo = memo(() => tagReal(programNode("2"), 2));

export const tHalf = memo(() => noteExactDecimal(tagExact(programNode("1/2"), { re: 0.5, im: 0 }), { n: BigInt(5), s: 1 }));

export const tThree = memo(() => tagReal(programNode("3"), 3));

export const tTwoThirds = memo(() => tDiv(tTwo(), tThree()));

/**
 * Tag a value computed in float64, inside `range` (by default a few ulps around
 * it). It is a point only when the node's exact rational is that float. Otherwise
 * a real result that lands on a whole number is not tagged at all: 2^(10^(−30))
 * read 1, and its arccos was a certified 0. `whole` keeps the square of an integer.
 */
function tagFloat(node: Node, value: { re: number; im: number }, range?: Range | null, whole = false): Node {
  if (value.im === 0) {
    const q = exactRationalOf(node);
    if (q && sameFloat(value.re, q)) return tagExact(node, value);
    if (!whole && Number.isSafeInteger(value.re)) return node;
  }
  return tagNear(node, value, range);
}

/** True when the float x is the rational n/d exactly. */
function sameFloat(x: number, q: Rational): boolean {
  const most = BigInt(Number.MAX_SAFE_INTEGER);
  const small = (v: bigint) => v <= most && v >= -most;
  return small(q.n) && small(q.d) && (q.d & (q.d - BigInt(1))) === BigInt(0) && x === Number(q.n) / Number(q.d);
}

export function tSqrt(t: Node): Node {
  const hidden = hiddenBank(t, "negative");
  if (hidden) return hidden;
  if (unsignedZeros.has(t)) return t;
  const v = t.type === "input" ? t.value : approxValue(t);
  // sqrt(−∞) is +∞i. The principal value has a non-negative real part, as sqrt(−1) = +i.
  // sqrt(+∞) stays +∞. The square-root word drops the angle, so the direction is recorded.
  if (v && imagZero(v) && v.re === Number.POSITIVE_INFINITY) return Object.is(v.im, -0) ? realInfinityImag(t, true) : rememberDirection(t, 0);
  if (v && imagZero(v) && v.re === Number.NEGATIVE_INFINITY) {
    // √(−∞ − 0i) = +0 − ∞i. The direction's magnitude must be a clean +∞:
    // the signed-zero input itself has no positive magnitude.
    if (Object.is(v.im, -0)) return rememberDirection(noteNonfinite(freshInput({ re: Infinity, im: 0 }, "inf"), 1), 3);
    return rememberDirection(t, 1);
  }
  // A directed real ±∞ (−inf, inf·(−1)) has no float ±∞, so the checks above miss it.
  // The square-root word then has no quarter, and a later product certifies a real ∞.
  // The turn is the same one a typed ±∞ takes, on the positive magnitude.
  const dir = directionOf(t);
  if (dir) {
    const q = ((dir.quarter % 4) + 4) % 4;
    if (q === 0) return rememberDirection(dir.magnitude, 0);
    if (q === 2) return rememberDirection(dir.magnitude, 1);
  }
  // A real pole (1/0, −1/0, 1/(−0)) is ±∞ with neither a float ∞ nor a quarter.
  // The pole fact on an imaginary quotient such as i/0 is not this sign.
  const pole = realInfinitySign(t);
  if (pole === 1) return rememberDirection(t, 0);
  if (pole === -1) return rememberDirection(domainNeg(t), 1);
  // sqrt(−0) is −0. The short word returns +0, and 1 over that is the wrong infinity.
  // An unverified −0 is not that leaf: returning it would certify the sign.
  if (v && Object.is(v.re, -0) && imagZero(v) && !isUnverified(t) && !isExactUnsure(t) && !dependsOnUnverified(t)) return negativeZero();
  // sqrt of an imaginary infinity is off the axis. The square-root word prints a real infinity.
  if (oddDirection(t)) return noteFn(markUnverified(applyProgram("sqrt", { x: t })), "sqrt", t);
  if (lowerBankCut(t)) {
    const m = belowCutMagnitude(t);
    return m ? onBank(tMul(tNeg(tI()), tSqrt(m))) : noteFn(markUnverified(applyProgram("sqrt", { x: t })), "sqrt", t);
  }
  const node = noteFn(applyProgram("sqrt", { x: t }), "sqrt", t);
  // Exact rational square root: sqrt(p^2 / q^2) = p / q, and sqrt(-1) = +i.
  const rq = exactRationalOf(t);
  if (rq && rq.n >= BigInt(0)) {
    const rn = exactNthRoot(rq.n, 2);
    const rd = exactNthRoot(rq.d, 2);
    if (rn !== null && rd !== null) learn(node, { rational: { n: rn, d: rd } });
  } else if ((rq && rq.n === BigInt(-1) && rq.d === BigInt(1)) || provenInteger(t) === BigInt(-1)) {
    learn(node, { imaginaryUnit: 1 });
  }
  const plusInner = factsOf(t).builtFrom?.onePlus;
  const minusInner = plusInner ? undefined : factsOf(t).builtFrom?.oneMinus;
  if (plusInner && tinyResidualArg(plusInner)) noteBuiltFrom(node, { sqrtArg: plusInner });
  else if (minusInner && tinyResidualArg(minusInner)) noteBuiltFrom(node, { sqrtArg: tNeg(minusInner) });
  if (!v) return node;
  if (v.im === 0 && v.re >= 0) {
    // Only the root of a proven integer square is that integer: sqrt(4.0000000000000001e0) is not 2.
    const root = Math.sqrt(v.re);
    const int = provenInteger(t);
    if (int !== undefined && Number.isSafeInteger(root) && BigInt(root) * BigInt(root) === int) return tagReal(node, root);
    return tagFloat(node, { re: root, im: 0 }, sqrtRange(rangeOf(t)));
  }
  const ax = Math.abs(v.re);
  const ay = Math.abs(v.im);
  const s = Math.sqrt((ax + Math.hypot(v.re, v.im)) / 2);
  const d = s === 0 ? 0 : ay / (2 * s);
  return tagNear(node, v.re >= 0 ? { re: s, im: Math.sign(v.im) * d } : { re: d, im: Math.sign(v.im || 1) * s }, sqrtRange(rangeOf(t)));
}

export const tSqrt2 = memo(() => tagReal(programNode("sqrt2"), Math.SQRT2));

export const tI = memo(() => learn(tagExact(programNode("i"), { re: 0, im: 1 }), { imaginaryUnit: 1 }));

export const tPi = memo(() => {
  const node = tagReal(programNode("pi"), Math.PI);
  learn(node, { angle: { q: { n: BigInt(1), d: BigInt(1) }, unit: "real" } });
  return node;
});

export function tHalfOf(t: Node): Node {
  return rawMul(t, tHalf());
}

export function tSigmoid(t: Node): Node {
  if (mayBeInfinite(t) || isNonfiniteNode(t) || isUnverified(t) || isExactUnsure(t) || dependsOnUnverified(t)) {
    return tInv(tAdd(ONE, tExp(tNeg(t))));
  }
  return applyProgram("sigma-strict", { x: t });
}

/**
 * Linear shortcut for tiny `sinh` / `atanh` (|z| < 10^(−6)), where the dropped cubic is dust.
 * The result is the circuit 1·t, never `t` itself: the series marks and the error bound belong
 * to the result, and `t` may be a stack value that must read as it did before the key press.
 * The 1 is a fresh one, so the node is not the one a user's 1·t, or the other function of the
 * same t, would build; wire.ts keeps it apart in the worker.
 */
function smallHyperbolic(t: Node, fn: "sinh" | "atanh", mag: number): Node {
  // A product or quotient whose float underflowed (i·10^(−479), 1/10^1200) has no float and no decade,
  // so its structural bound |t| < 10^hi gives the dropped tail, under |t|³ (lowering.ts modulusBoundExp).
  const bound = modulusBoundExp(t);
  const scale = tinyScale(t, -7);
  const err = mag > 0 ? Math.ceil(3 * Math.log10(mag)) : (tinyTailExp(t) ?? (bound ? 3 * bound.hi : scale !== null ? 3 * scale + 3 : null));
  const out = noteSeriesMeaning(markSeries(rawMul(freshOne(), t), SMALL_NOTE), fn, t);
  if (err !== null) markSeriesError(out, err);
  if (decadeOf(t) === undefined && isLostTiny(t)) noteLostTiny(out);
  return noteFn(out, fn, t);
}

export function tSinh(t: Node): Node {
  const zero = oddAtZero(t);
  if (zero) return zero;
  // sinh(i·kπ) = 0 and sinh(i·(k + 1/2)π) = ±i.
  const ang = factsOf(t).angle;
  if (ang && ang.unit === "imag") {
    if (ang.q.d === BigInt(1)) return recognized(tZero());
    if (ang.q.d === BigInt(2)) {
      const m = Number(((ang.q.n % BigInt(4)) + BigInt(4)) % BigInt(4));
      return recognized(m === 1 ? tI() : tNeg(tI()));
    }
  }
  const known = tightValue(t);
  // sinh z = z + z³/6. Below about 10^(−6) the cubic is dust, and the exp formula is not.
  // The dropped cubic is not exact, so the node is marked as a series shortcut with its cubic error
  // scale: any cancellation exposing the dropped z³/6 term is refused rather than certified.
  const mag = known ? Math.hypot(known.re, known.im) : Number.NaN;
  if (mag < 1e-6 || structurallyTiny(t, -7) || tinyScale(t, -7) !== null) return smallHyperbolic(t, "sinh", mag);
  // exp(t)/2 · (1 − exp(−2t)). Subtracting the real 1 keeps exp(t) out of the exponent.
  const em2 = tExp(tNeg(tAdd(t, t)));
  return noteFn(tHalfOf(tMul(tExp(t), tSub(ONE, em2))), "sinh", t);
}

export function tCosh(t: Node): Node {
  const em2 = tExp(tNeg(tAdd(t, t)));
  const node = noteFn(tHalfOf(tMul(tExp(t), tSub(ONE, tNeg(em2)))), "cosh", t);
  noteBuiltFrom(node, { coshArg: t });
  return node;
}

export function tTanh(t: Node): Node {
  const zero = oddAtZero(t);
  if (zero) return zero;
  // tanh(i·kπ) = 0, tanh(i·(k + 1/4)π) = ±i, and tanh(i·(k + 1/2)π) = pole.
  const ang = factsOf(t).angle;
  if (ang && ang.unit === "imag") {
    if (ang.q.d === BigInt(1)) return recognized(tZero());
    if (ang.q.d === BigInt(2)) return tTan(tMul(tNeg(tI()), t));
    if (ang.q.d === BigInt(4)) {
      const m = Number(((ang.q.n % BigInt(4)) + BigInt(4)) % BigInt(4));
      return recognized(m === 1 ? tI() : tNeg(tI()));
    }
  }
  const small = tinyRealArgument(t, "tanh");
  if (small) return small;
  const series = oddSeries(t, TANH_ODD, SERIES_WIDE, "tanh");
  if (series) {
    notePositiveImage(series, t, Math.tanh, 1);
    return noteFn(series, "tanh", t);
  }
  // (e^{2t} − 1) / (e^{2t} + 1). The +1 is a subtraction of −1, so the huge term is not exponentiated again.
  // subGates, not tSub: the exclusive expm1 lead drops the square, and the quotient
  // then certifies a real part of size |t|² for a pure-imaginary t.
  const e2 = tExp(tAdd(t, t));
  const out = tDiv(subGates(e2, ONE), subGates(e2, tMinusOne()));
  // Past |Re t| ≈ 100 the distance from ±1, 2e^(−2|t|), is below the working precision
  // and the quotient rounds to an exact ±1. Not certified.
  // A literal 10^20 has no tagged float, and exp(800) overflows one, so the float
  // value decides. Without it, e^(2t) overflowed and tanh(10^20) printed undefined (∞/∞).
  const known = approxValue(t) ?? floatOrNull(t);
  const built = known && !Number.isNaN(known.re) && Math.abs(known.re) > 100 ? markExactUnsure(out) : out;
  notePositiveImage(built, t, Math.tanh, 1);
  return noteFn(built, "tanh", t);
}

/** The float value of a subtree, or null when it cannot be evaluated. */
function floatOrNull(t: Node): { re: number; im: number } | null {
  try {
    return evaluateReport(t).value;
  } catch {
    return null;
  }
}

/**
 * Remember the argument. The pole and large-angle flags are decided from its
 * value at evaluation, so tan(3π/2) is a pole even when the product has no range.
 */
function flagAngle(node: Node, arg: Node, tan: boolean): Node {
  notePrecision(node, { kind: tan ? "pole" : "trig", arg });
  let known = approxValue(arg);
  if (!known) {
    try {
      known = evaluateReport(arg).value;
    } catch {
      known = null;
    }
  }
  if (known && Number.isFinite(known.re) && Math.abs(known.im) <= 1 && Math.abs(known.re) > HUGE_ANGLE) hugeAngleBuilt = true;
  return node;
}

/** Past this a 120-digit π no longer reduces the angle reliably. */
const HUGE_ANGLE = 1e15;
let hugeAngleBuilt = false;

/**
 * Whether the expression being compiled took sin, cos, or tan of an angle past
 * 10^15. A later sum can rebuild the trig node away, so its note is not enough.
 */
export function builtHugeAngle(): boolean {
  return hugeAngleBuilt;
}

/**
 * sin, tan, tanh, and arctan of a real x equal x once x³ is past the 480-digit
 * cap, which is |x| ≤ 10^(−241). A larger argument keeps the circuit. The mark
 * stops a later x − f(x) from certifying the shortcut's zero.
 */
function tinyRealArgument(t: Node, fn: "sin" | "tan" | "tanh" | "arctan" | "arcsin" | "asinh"): Node | null {
  const scale = tinyScale(t, SERIES_ODD);
  // A quotient or product whose float underflowed (1/10^1200, 3·10^(−1000)/7) has no decade.
  // Its structural bound |x| < 10^hi gives the same dropped tail, under |x|³.
  const bound = scale === null ? modulusBoundExp(t) : null;
  if (scale === null && (!bound || bound.hi > SERIES_ODD)) return null;
  // A fresh 1·t, not t itself: sub(f(t), t) can see two nodes. The dropped tail is under
  // |x|³ < 10^(3d+3). The bound stays on this node, so a fold that removes it keeps the error.
  const err = scale !== null ? 3 * scale + 3 : 3 * (bound as { hi: number }).hi;
  const out = markSeries(rawMul(freshOne(), t), LEAD_NOTE);
  markSeriesError(out, err);
  // The fresh product is t, so it keeps t's decade. (tan(atan(10^(−400))))^0 is 1
  // because that decade says the base is finite; the product alone has no float.
  const decade = decadeOf(t);
  if (decade !== undefined) noteDecade(out, decade);
  else if (isLostTiny(t)) noteLostTiny(out);
  // Not t's exact decimal. f(t) is t only up to the dropped tail, and stamping
  // that decimal made derive treat sin(10^(−400)) and tan(10^(−400)) as the same point.
  noteSeriesMeaning(out, fn, t);
  return noteFn(out, fn === "arctan" ? "atan" : fn === "arcsin" ? "asin" : fn, t);
}

type SignedRatio = { num: string; den: string; sign: -1 | 1 };

/**
 * How many powers to keep so the next one is past the 480-digit cap.
 * Each extra power of x² sits 2|log10 x| digits below the previous one.
 * Null when the coefficient list runs out while that next term is still visible.
 */
function termCount(decade: number, maxTerms: number): number | null {
  const depth = -decade;
  let terms = 1;
  while (depth * 2 * terms <= 480 && terms < maxTerms) terms += 1;
  if (depth * 2 * terms <= 480) return null;
  return terms;
}

function rationalNode(num: string, den: string): Node {
  const top = num === "1" ? ONE : digitsToInteger(1, num);
  return tDiv(top, digitsToInteger(1, den));
}

/**
 * Add or subtract a correction that may sit far below `acc`.
 * Lift both by a power of ten so the exact circuit can see the small term,
 * then scale back. The lift's own cancellation is not the result's work.
 */
function retainSum(acc: Node, term: Node, leadDecade: number, subtract: boolean): Node {
  const k = Math.max(0, -leadDecade);
  if (k === 0) return subtract ? naiveSub(acc, term) : naiveSub(acc, rawMul(tMinusOne(), term));
  const scale = pow10(Math.min(k, 900));
  const liftedA = rawMul(acc, scale);
  const liftedB = rawMul(term, scale);
  const mixed = subtract ? naiveSub(liftedA, liftedB) : naiveSub(liftedA, rawMul(tMinusOne(), liftedB));
  return shieldLift(rawDiv(mixed, scale), [acc, term]);
}

/**
 * x plus the next odd powers. The leading term alone is only past the cap for
 * |x| ≤ 10^(−241). This is an accelerator: a zero that comes out of it is not certified.
 */
function oddSeries(t: Node, corrections: SignedRatio[], limit: number, fn: "sin" | "tan" | "tanh" | "arctan"): Node | null {
  const scale = tinyScale(t, limit);
  if (scale === null || scale <= SERIES_ODD) return null;
  const count = termCount(scale, corrections.length + 1);
  if (count === null || count < 2) return null;
  let acc = t;
  let power = t;
  for (let i = 0; i < count - 1; i += 1) {
    const coeff = corrections[i];
    if (!coeff) return null;
    power = rawMul(power, rawMul(t, t));
    const term = rawMul(rationalNode(coeff.num, coeff.den), power);
    acc = retainSum(acc, term, scale, coeff.sign < 0);
  }
  // Coefficients and the lift are not the expression's cancellation. The argument is.
  // The ball reads f(t) from this record, not the truncated circuit (ball-series.ts).
  const out = noteSeriesMeaning(markSeries(noteTinyReal(shieldLift(acc, [t]), scale, tinyImage(t, "odd")), POLY_NOTE), fn, t);
  return noteFn(out, fn === "arctan" ? "atan" : fn, t);
}

/** sin x = x − x³/6 + x⁵/120 − x⁷/5040 + … */
const SIN_ODD: SignedRatio[] = [
  { num: "1", den: "6", sign: -1 },
  { num: "1", den: "120", sign: 1 },
  { num: "1", den: "5040", sign: -1 },
];

/**
 * tan x = x + (1/3)x³ + (2/15)x⁵ + … through x²⁵.
 * The fractions are the Taylor coefficients; every sign is positive.
 */
const TAN_ODD: SignedRatio[] = [
  { num: "1", den: "3", sign: 1 },
  { num: "2", den: "15", sign: 1 },
  { num: "17", den: "315", sign: 1 },
  { num: "62", den: "2835", sign: 1 },
  { num: "1382", den: "155925", sign: 1 },
  { num: "21844", den: "6081075", sign: 1 },
  { num: "929569", den: "638512875", sign: 1 },
  { num: "6404582", den: "10854718875", sign: 1 },
  { num: "443861162", den: "1856156927625", sign: 1 },
  { num: "18888466084", den: "194896477400625", sign: 1 },
  { num: "113927491862", den: "2900518163668125", sign: 1 },
  { num: "58870668456604", den: "3698160658676859375", sign: 1 },
];

/** tanh has the same absolute coefficients, with the x³ term negative. */
const TANH_ODD: SignedRatio[] = TAN_ODD.map((coeff, i) => ({ ...coeff, sign: i % 2 === 0 ? -1 : 1 }));

/** arctan x = x − x³/3 + x⁵/5 − x⁷/7 + … through x²⁵. */
const ARCTAN_ODD: SignedRatio[] = Array.from({ length: 12 }, (_, i) => ({
  num: "1",
  den: String(2 * (i + 1) + 1),
  sign: (i % 2 === 0 ? -1 : 1) as -1 | 1,
}));

/**
 * An odd function at an exact zero is that zero, and at −0 it is −0, as in IEEE.
 * Their circuits cancel to a 0 that exact mode cannot certify, or that a series
 * shortcut produced: tan(0), sinh(0), tanh(−0), arctan(0) and artanh(0) said
 * "couldn't verify", and arcsin(−0) was undefined in float.
 */
function oddAtZero(t: Node): Node | null {
  if (isUnverified(t) || isExactUnsure(t) || dependsOnUnverified(t)) return null;
  if (provenInteger(t) === BigInt(0)) return recognized(tZero());
  if (t.type === "input" && Object.is(t.value.re, -0) && t.value.im === 0) return recognized(t);
  return null;
}

export function tSin(t: Node): Node {
  const zero = oddAtZero(t);
  if (zero) return zero;
  const special = sinAtPiMultiple(piTwelfths(t));
  if (special) return special;
  const small = tinyRealArgument(t, "sin");
  if (small) return small;
  const series = oddSeries(t, SIN_ODD, SERIES_POLY, "sin");
  if (series) return series;
  const it = tMul(tI(), t);
  const num = tSub(tExp(it), tExp(tNeg(it)));
  return noteFn(noteRealImage(flagAngle(tDiv(num, tMul(tTwo(), tI())), t, false), t, Math.sin, 1), "sin", t);
}

export function tCos(t: Node): Node {
  // cos is even. A certified −0 times i is unverified, so cos of that zero is
  // cos of +0, which is the same value, before that product is built.
  if (certifiedZeroSign(t) === -1) return tCos(tZero());
  // A field's real zero is a second copy of the integer 0, so i·x refused.
  // cos of a real zero is the real 1: it is cos of the integer 0.
  if (fieldZero(t)) return tCos(tZero());
  // cos x = sin(x + π/2).
  const twelfths = piTwelfths(t);
  const special = sinAtPiMultiple(twelfths === null ? null : (twelfths + 6) % 24);
  if (special) return special;
  const it = tMul(tI(), t);
  const node = flagAngle(tHalfOf(tAdd(tExp(it), tExp(tNeg(it)))), t, false);
  noteBuiltFrom(node, { cosArg: t });
  return noteFn(noteRealImage(node, t, Math.cos, 1), "cos", t);
}

export function tTan(t: Node): Node {
  const zero = oddAtZero(t);
  if (zero) return zero;
  // tan(kπ) is 0 and tan(π/4 + kπ/2) is ±1. The pole at π/2 + kπ is handled below.
  const twelfths = piTwelfths(t);
  if (twelfths !== null && twelfths % 12 === 0) return recognized(tZero());
  if (twelfths !== null && twelfths % 12 === 3) return recognized(ONE);
  if (twelfths !== null && twelfths % 12 === 9) return recognized(tMinusOne());
  // tan(±∞i) = ±i along the imaginary axis; real ±∞ remains undefined.
  const dir = recordedDirection(t);
  if (dir && !isUnverified(t) && !isExactUnsure(t) && !dependsOnUnverified(t)) {
    const q = ((dir.quarter % 4) + 4) % 4;
    if (q === 1) return recognized(tI());
    if (q === 3) return recognized(tNeg(tI()));
  }
  const small = tinyRealArgument(t, "tan");
  if (small) return small;
  const series = oddSeries(t, TAN_ODD, SERIES_WIDE, "tan");
  if (series) return series;
  // tan(z) = −i tanh(i z), and tanh(w) = 1 − 2/(exp(2w)+1).
  // A large positive exponent overflows to +∞ and the quotient vanishes,
  // so the same circuit covers both signs of Im(z). sin/cos does not.
  const w = tMul(tI(), t);
  // At the pole exp(2w) is exp(iπ). Recognized as −1 it would make this 2/0 − a real
  // infinity; the gates keep the large finite value the pole is built from below.
  const grown = isSymbolicTanPole(t) ? expGates(tMul(tTwo(), w)) : tExp(tMul(tTwo(), w));
  const tanh = tSub(ONE, tDiv(tTwo(), tAdd(grown, ONE)));
  const built = flagAngle(tMul(tNeg(tI()), tanh), t, true);
  if (!isSymbolicTanPole(t)) return noteFn(noteTanImage(built, t), "tan", t);
  // Those gates are a large finite, so tan(π/2) − tan(π/2) would be 0.
  // Dividing by 0 makes this pole a real infinity. The difference is then ∞ − ∞.
  return noteFn(markInfiniteSource(flagAngle(rawDiv(built, tZero()), t, true)), "tan", t);
}

/**
 * tan's real image, only away from its poles. sec² bounds tan's slope, and on an
 * interval at distance d from the nearest odd multiple of π/2 that is at most
 * 1/sin²(d). Near a pole the float says nothing: tan(acos(−10^(−40))) is −10^40,
 * and Math.tan of the float argument is +1.6×10^16. A range from that float picked
 * the wrong sign for the branch builders, and the +1 the 600-token scaled sum.
 */
function noteTanImage(node: Node, t: Node): Node {
  const range = rangeOf(t);
  if (!range.re || !range.im || range.im.lo !== 0 || range.im.hi !== 0) return node;
  const { lo, hi } = range.re;
  if (!Number.isFinite(lo) || !Number.isFinite(hi) || hi < lo || Math.abs(hi) > 1e8 || Math.abs(lo) > 1e8) return node;
  const half = Math.PI / 2;
  // The float π/2 is within 10^(−16) of the true one at these magnitudes; the margin covers that and the rounding of lo and hi.
  const margin = 1e-9 * Math.max(1, Math.abs(lo), Math.abs(hi));
  const k = Math.round((lo + hi) / 2 / Math.PI);
  let dist = Number.POSITIVE_INFINITY;
  for (const pole of [(2 * k - 1) * half, (2 * k + 1) * half, (2 * k + 3) * half, (2 * k - 3) * half]) {
    const gap = pole < lo ? lo - pole : pole > hi ? pole - hi : 0;
    dist = Math.min(dist, gap);
  }
  dist -= margin;
  if (!(dist > 1e-6)) return node;
  return noteRealImage(node, t, Math.tan, 1 / Math.sin(Math.min(dist, half)) ** 2);
}

/** The sign of Im(t) when the range proves it. 0 is a proven real. null is unknown. */
/**
 * provenImagSign for arcsin and arccos. An argument the parser stamped Im −0
 * (noteCutImag) is read as the limit from below, so the circuit takes the
 * bank the ball template certifies, and a word that loses the stamp walks the
 * same bank.
 */
function cutSide(t: Node): 1 | -1 | 0 | null {
  return cutImagOf(t) === -1 ? -1 : provenImagSign(t);
}

/** i·t for a proven real t of known sign (arsinh's argument): its imaginary sign, which a float that overflowed cannot show. */
const pureImag = new WeakMap<Node, 1 | -1>();

export function provenImagSign(t: Node): 1 | -1 | 0 | null {
  const pure = pureImag.get(t);
  if (pure !== undefined && !isUnverified(t) && !isExactUnsure(t) && !dependsOnUnverified(t)) return pure;
  if (provenInteger(t) !== undefined || exactDecimalOf(t) !== null || exactRationalOf(t) !== null || factsOf(t).real || realSigns.has(t)) return 0;
  const range = rangeOf(t);
  if (range.im) {
    if (range.im.lo === 0 && range.im.hi === 0) return 0;
    if (range.im.lo > 0) return 1;
    if (range.im.hi < 0) return -1;
    return null;
  }
  const f = factsOf(t).builtFrom;
  if (f?.coshArg && provenImagSign(f.coshArg) === 0) return 0;
  if (f?.cosArg && provenImagSign(f.cosArg) === 0) return 0;
  if (f?.expArg && provenImagSign(f.expArg) === 0) return 0;
  if (f?.negOf && provenImagSign(f.negOf) === 0) return 0;
  return null;
}

/**
 * The sign of a proven real that has no float range (exp(800) + 0.1, −exp(1000)), from how it was built: past ±1,
 * an exp of a real, a sum of two of one sign, a negation. 0 when the build does not say.
 */
function provenRealSign(t: Node, depth: number): -1 | 0 | 1 {
  if (depth > 8 || isUnverified(t) || isExactUnsure(t) || dependsOnUnverified(t) || provenImagSign(t) !== 0) return 0;
  const rb = realBounds(t);
  if (rb && rb.lo > 0) return 1;
  if (rb && rb.hi < 0) return -1;
  if (provenAboveOne(t)) return 1;
  if (provenBelowNegOne(t)) return -1;
  const f = factsOf(t).builtFrom;
  if (f?.expArg && provenImagSign(f.expArg) === 0) return 1;
  const neg = f?.negOf ?? f?.negationOf;
  if (neg) return (-provenRealSign(neg, depth + 1)) as -1 | 0 | 1;
  const sum = f?.realSum;
  if (sum) {
    const l = provenRealSign(sum.left, depth + 1);
    return l !== 0 && l === provenRealSign(sum.right, depth + 1) ? l : 0;
  }
  return 0;
}

/**
 * The float reading of t is infinite because it overflowed (10^400, sqrt(10^800), exp(800)). Every
 * rule added for such arguments asks this first: a variable or an ordinary value with no range is
 * not one, and keeps the reading it always had.
 */
export function floatOverflowed(t: Node): boolean {
  const infinite = factsOf(t).infinity;
  if (infinite && infinite.kind !== "overflow") return false;
  const v = readingOf(t);
  return !!v && (Math.abs(v.re) === Number.POSITIVE_INFINITY || Math.abs(v.im) === Number.POSITIVE_INFINITY);
}

/**
 * Overflowed, or finite and past 10^65 (sqrt(10^200)): far past ±1 with no range to show it. Used
 * only to give such a real its Im +0 bank, never to refuse.
 */
export function floatHuge(t: Node): boolean {
  if (floatOverflowed(t)) return true;
  const v = readingOf(t);
  return !!v && Math.hypot(v.re, v.im) > 1e65;
}

/** A proven real past the float64 range (10^400, 1/10^(−400)): its exact sign, past ±MAX, or null. */
export function hugeRealBounds(t: Node): { lo: number; hi: number } | null {
  if (isUnverified(t) || isExactUnsure(t) || dependsOnUnverified(t)) return null;
  const int = provenInteger(t);
  if (int !== undefined) return Number.isFinite(Number(int)) ? null : pastFloat(int < BigInt(0) ? -1 : 1);
  const dec = exactDecimalOf(t);
  if (dec && dec.n !== BigInt(0) && !Number.isFinite(Number(dec.n) * 10 ** -dec.s) && digitCount(dec.n) - dec.s > 309) return pastFloat(dec.n < BigInt(0) ? -1 : 1);
  const gauss = factsOf(t).gaussian;
  const rat = exactRationalOf(t) ?? (gauss && gauss.im.n === BigInt(0) ? gauss.re : null);
  if (rat && rat.n !== BigInt(0) && !Number.isFinite(Number(rat.n) / Number(rat.d)) && digitCount(rat.n) - digitCount(rat.d) > 310) return pastFloat(rat.n < BigInt(0) ? -1 : 1);
  return null;
}

function realBounds(t: Node): { lo: number; hi: number } | null {
  const int = provenInteger(t);
  if (int !== undefined) {
    const n = Number(int);
    return Number.isFinite(n) ? { lo: n, hi: n } : hugeRealBounds(t);
  }
  const re = rangeOf(t).re;
  if (re) return re;
  const dec = exactDecimalOf(t);
  if (dec) {
    const v = Number(dec.n) * 10 ** -dec.s;
    if (Number.isFinite(v)) return roundedOut(v, v, 4);
  }
  const rat = exactRationalOf(t);
  if (rat) {
    const v = Number(rat.n) / Number(rat.d);
    if (Number.isFinite(v)) return roundedOut(v, v, 4);
  }
  // An exact value whose float is infinite (10^400) has a proved sign and magnitude.
  return hugeRealBounds(t);
}

function digitCount(n: bigint): number {
  return (n < BigInt(0) ? -n : n).toString().length;
}

/**
 * A real proved beyond the float64 range: past +MAX (or below −MAX), with no finite upper
 * bound. The float reading of such a value is ±∞ and says nothing, so the sign and the
 * magnitude come from the exact value, as they do for 10^300.
 */
function pastFloat(sign: 1 | -1): { lo: number; hi: number } {
  return sign > 0 ? { lo: Number.MAX_VALUE, hi: Number.POSITIVE_INFINITY } : { lo: Number.NEGATIVE_INFINITY, hi: -Number.MAX_VALUE };
}

/** The raw sub program keeps a tiny imaginary part. It needs a moderate real subtrahend. */
function rawSubtrahendOk(t: Node): boolean {
  const int = provenInteger(t);
  if (int !== undefined) return int > BigInt(-700) && int < BigInt(700);
  const range = rangeOf(t);
  if (!range.re || !range.im) return false;
  const edge = Math.PI - 1e-3;
  return range.re.lo > -700 && range.re.hi < 700 && range.im.lo > -edge && range.im.hi < edge;
}

function minMagnitude(t: Node): number {
  const re = realBounds(t);
  // An exact real past float range has no imaginary range to read.
  const im = provenInteger(t) !== undefined || hugeRealBounds(t) ? { lo: 0, hi: 0 } : rangeOf(t).im;
  if (!re || !im) return 0;
  const gap = (iv: { lo: number; hi: number }) => (iv.lo > 0 ? iv.lo : iv.hi < 0 ? -iv.hi : 0);
  return Math.hypot(gap(re), gap(im));
}

function realAxisSign(node: Node): -1 | 0 | 1 | null {
  const direct = realSigns.get(node) ?? realDirection(node);
  if (direct !== null) return direct;
  const neg = factsOf(node).builtFrom?.negOf;
  if (neg) {
    const ns = realAxisSign(neg);
    if (ns !== null) return (ns === 0 ? 0 : -ns) as -1 | 0 | 1;
  }
  return null;
}

export function provenAboveOne(t: Node): boolean {
  const base = cutUnwrapped.get(t) ?? t;
  if (provenImagSign(base) !== 0) return false;
  const re = realBounds(base);
  if (re && re.lo > 1) return true;
  const f = factsOf(base).builtFrom;
  if (f?.onePlus && realAxisSign(f.onePlus) === 1) return true;
  if (f?.oneMinus && realAxisSign(f.oneMinus) === -1) return true;
  if (f?.expArg && realAxisSign(f.expArg) === 1) return true;
  if (f?.coshArg && provenImagSign(f.coshArg) === 0) {
    const cs = realAxisSign(f.coshArg);
    if (cs === 1 || cs === -1) return true;
  }
  if (re && re.lo >= 1 && re.hi >= 1) {
    const d = realBounds(tSub(base, ONE));
    if (d && d.lo > 0) return true;
  }
  return false;
}

/** A real t that is certainly not past 1. */
function provenAtMostOne(t: Node): boolean {
  const rational = exactRationalOf(t);
  if (rational) return rational.n <= rational.d;
  const f = factsOf(t).builtFrom;
  if (f?.onePlus && realAxisSign(f.onePlus) === -1) return true;
  if (f?.oneMinus && realAxisSign(f.oneMinus) === 1) return true;
  return !!f?.expArg && realAxisSign(f.expArg) === -1;
}

function provenBelowNegOne(t: Node): boolean {
  const base = cutUnwrapped.get(t) ?? t;
  if (provenImagSign(base) !== 0) return false;
  const re = realBounds(base);
  if (re && re.hi < -1) return true;
  const f = factsOf(base).builtFrom;
  if (f?.negOf && provenAboveOne(f.negOf)) return true;
  const sub = subOperandsOf(base);
  if (sub && provenInteger(sub.left) === BigInt(-1) && realAxisSign(sub.right) === 1) return true;
  const sum = sumOperandsOf(base);
  if (sum) {
    if (provenInteger(sum.left) === BigInt(-1) && realAxisSign(sum.right) === -1) return true;
    if (provenInteger(sum.right) === BigInt(-1) && realAxisSign(sum.left) === -1) return true;
  }
  return false;
}

/**
 * √(1 − t), principal. On the real cut t > 1 a real is Im +0, so the value is
 * −i√(t − 1), the bank reached from above (Annex G). Im < 0 is +i√(t − 1).
 * Otherwise −(t − 1).
 */
function sqrtOneMinus(t: Node): Node {
  const base = cutUnwrapped.get(t) ?? t;
  const re = realBounds(base);
  const side = cutSide(t);
  if (((re && re.lo > 1) || provenAboveOne(t)) && side !== null) {
    const turn = side < 0 ? tI() : tNeg(tI());
    return tMul(turn, tSqrt(naiveSub(base, ONE)));
  }
  if (re && re.hi < 1 && rawSubtrahendOk(base)) return tSqrt(naiveSub(ONE, base));
  // Real, and too close to 1 to prove a side: −i·√(t − 1) is √(1 − t) on both sides
  // of 1 for Im +0. √(−1·(t − 1)) took the other bank just past 1, and a sum read it.
  if (side === 0 && re && re.lo > 0.999 && re.hi >= 1 && !provenAtMostOne(base)) return tMul(tNeg(tI()), tSqrt(naiveSub(base, ONE)));
  // A proven real of unknown size (a float that overflowed: sqrt(10^800), 10^400/3) is the
  // same: −i·√(t − 1) is √(1 − t) for Im +0 on both sides of 1, so no sign of t − 1 is read.
  if (side === 0 && !re && floatHuge(base)) return tMul(tNeg(tI()), tSqrt(naiveSub(base, ONE)));
  return tSqrt(rawMul(tMinusOne(), naiveSub(base, ONE)));
}

/** √(1 + t), principal. On the real cut t < −1 the value is +i√(−1 − t). */
function sqrtOnePlus(t: Node): Node {
  const base = cutUnwrapped.get(t) ?? t;
  const re = realBounds(base);
  const side = cutSide(t);
  if (((re && re.hi < -1) || provenBelowNegOne(t)) && side !== null) {
    const turn = side < 0 ? tNeg(tI()) : tI();
    const m = rawSubtrahendOk(base) ? naiveSub(tMinusOne(), base) : rawMul(tMinusOne(), naiveSub(base, tMinusOne()));
    return tMul(turn, tSqrt(m));
  }
  return tSqrt(naiveSub(base, tMinusOne()));
}

/**
 * Factored Horner series for arcsin(z) = z * (1 + z²*(1/6)*(1 + z²*(9/20)*(...))).
 * Picks enough terms for the omitted tail to lie past 124 digits at |z| <= box,
 * keeping float64 accuracy for |z| < 1e-4 without losing exact-mode digits.
 */
function arcsinSeries(t: Node, box: number): Node {
  const z2 = tSqr(t);
  const logBox = box > 0 ? -Math.log10(box) : 60;
  const terms = Math.max(2, Math.min(16, Math.ceil(62 / Math.max(4, logBox))));
  let acc: Node = ONE;
  for (let k = terms; k >= 1; k -= 1) {
    const num = (2 * k - 1) * (2 * k - 1);
    const den = 2 * k * (2 * k + 1);
    const factor = tDiv(integerNode(num), integerNode(den));
    acc = tAdd(ONE, tMul(z2, tMul(factor, acc)));
  }
  return tMul(t, acc);
}

/**
 * Principal arcsin, the same circuit in both modes.
 * Annex G: a real is Im +0, so arcsin(x) = π/2 + i·arcosh(x) for x > 1 and
 * −π/2 + i·arcosh(−x) for x < −1. Im < 0 is the other bank. S = √(1 − t)·√(1 + t),
 * not the square root of the product, so each cut keeps its own side. A variable
 * has no proven half-plane, so the sign is csgn(ln(it + S) + 10i). A float
 * disagreement next to the cut is flagged against the exact value. It is not
 * given another formula.
 */
export function tArcsin(t: Node): Node {
  const hidden = hiddenBank(t, "real");
  if (hidden) return hidden;
  const zero = oddAtZero(t);
  if (zero) return zero;
  const small = tinyRealArgument(t, "arcsin");
  if (small) return small;
  const near = approxValue(t);
  // Below about 10^(−60) the x³/6 term is not kept beside x: not certified.
  const tiny = near ? Math.hypot(near.re, near.im) : Number.NaN;
  if (tiny > 0 && tiny < 1e-60) {
    const err = Math.ceil(3 * Math.log10(tiny));
    const out = noteSeriesMeaning(markSeries(rawMul(freshOne(), t), SMALL_NOTE), "arcsin", t);
    markSeriesError(out, err);
    return noteFn(out, "asin", t);
  }
  const base = cutUnwrapped.get(t) ?? t;
  const known = knownValue(base);
  if (known && (known.im === 0 || Object.is(known.im, -0)) && (known.re === 1 || known.re === -1)) {
    const half = tHalfOf(tPi());
    const value = known.re < 0 ? tNeg(half) : half;
    // A real is Im +0, and ±π/2 already has that imag sign. Im −0 has to stay
    // on the marked inverse so the ball can attach the other zero.
    if (Object.is(known.im, -0) || cutImagOf(t) === -1) return noteInvMeaning(rawMul(freshOne(), value), "asin", t);
    return recognized(value);
  }
  if (provenInteger(base) === BigInt(0)) return recognized(tZero());
  const box = asinhBox(t);
  // Below 10^(−4), the adaptive factored Horner series avoids float64 cancellation
  // while keeping the truncation tail past 124 digits. Below 10^(−60) the x³/6
  // term is not kept beside x: not certified.
  if (box !== null && box < 1e-4) {
    const series = arcsinSeries(t, box);
    // A float range of 0 collapses the product onto the shared integer 0.
    // Stamping that node unverified poisons π/2, which was built first.
    // π/2 − 0 folds back to that half, so in-process acos stays certified.
    // The wire rebuilds the half after the mark, and the refusal climbs.
    // The collapsed value is the same exact 0 a proven integer takes above.
    // A refused argument collapses onto that same 0. The refusal has to live
    // on a fresh node, or arsinh of an overflowed sum is certified 0.
    if (provenInteger(series) === BigInt(0)) {
      if (isUnverified(t) || isExactUnsure(t) || dependsOnUnverified(t)) return markUnverified(E(t, ONE));
      return recognized(series);
    }
    // Below 10^(−60) the polynomial keeps few terms beside x. Its dropped tail is still bounded:
    // arcsin's coefficients are at most 1, so after `terms` terms it is under
    // 2·|z|^(2·terms+3) for |z| ≤ box < 10^(−60). Record that (with two decades of slack for the
    // float box) instead of refusing; a box that underflowed to 0 bounds nothing and stays refused.
    // At or above 10^(−60) the polynomial is arcsin(t): record that so the ball hulls the circuit
    // with the Taylor enclosure (ball-series.ts).
    if (!(box > 0)) return markUnverified(series);
    if (box < 1e-60) {
      const terms = Math.max(2, Math.min(16, Math.ceil(62 / Math.max(4, -Math.log10(box)))));
      const err = Math.ceil((2 * terms + 3) * Math.log10(box) + Math.log10(2)) + 2;
      return noteFn(markSeriesError(markSeries(series, SMALL_NOTE), err), "asin", t);
    }
    return noteFn(noteSeriesMeaning(markSeries(series, SMALL_NOTE), "arcsin", t), "asin", t);
  }
  const re = realBounds(base);
  const side = cutSide(t);
  const above = provenAboveOne(t);
  // side === 0 is Im +0. On x > 1 that is the above bank, the same formula as Im > 0.
  // A proven real with no float bound (it overflowed) takes the same bank on the whole real
  // line: i·Log(√(1−t)·√(1+t) − it) is Annex G's Im +0 reading for any real t, and nothing
  // in it cancels. The generic sign-picking formula below read the other bank through a sum.
  const unbounded = side === 0 && !re && !isUnverified(t) && !isExactUnsure(t) && !dependsOnUnverified(t) && floatHuge(t);
  const lower = side === 1 || (side === 0 && ((!!re && re.hi < 0) || above)) || unbounded;
  // Asymptotic ±i(ln 2 + ln(∓iz)) drops O(1/z²); only switch once 1/z² is past 120 digits (|z| > 10^65).
  const minMag = minMagnitude(base);
  if (side !== null && minMag > 1e65) {
    const asym = lower
      ? tMul(tI(), tAdd(tLn(tTwo()), tLn(tMul(tNeg(tI()), base))))
      : tMul(tNeg(tI()), tAdd(tLn(tTwo()), tLn(tMul(tI(), base))));
    return noteFn(noteSeriesMeaning(markSeries(asym, "series shortcut: large-argument asymptotic"), "asinAsym", t, lower ? "L" : "U"), "asin", t);
  }
  const rad = tMul(sqrtOneMinus(t), sqrtOnePlus(t));
  const it = tMul(tI(), base);
  const upper = side === -1 || (side === 0 && !!re && re.lo >= 0 && !above);
  // Off the real axis the sign of the imaginary part picks the bank, and x past 1 or a
  // negative x was proved above. Anything else may be a real past 1 in either formula.
  const proved = side === 1 || side === -1 || above || unbounded || (side === 0 && !!re && re.hi < 0) || provenAtMostOne(t);
  const open = (out: Node): Node => {
    if (!proved) bankUnproved.set(out, { arg: base, negativeAgrees: side === 0 });
    return out;
  };
  if (lower) return noteFn(noteInvMeaning(noteRealImage(tMul(tI(), tLn(tSub(rad, it))), t, Math.asin, 2), "asin", t), "asin", t);
  if (upper) return open(noteFn(noteInvMeaning(noteRealImage(tMul(tNeg(tI()), tLn(tAdd(it, rad))), t, Math.asin, 2), "asin", t), "asin", t));
  const lnP = tLn(tAdd(it, rad));
  const z = tAdd(lnP, tMul(integerNode(10), tI()));
  const sigma = tDiv(tSqrt(tSqr(z)), z);
  return open(noteFn(noteInvMeaning(noteRealImage(tMul(tMul(tNeg(tI()), sigma), tLn(tAdd(tMul(sigma, it), rad))), t, Math.asin, 2), "asin", t), "asin", t));
}

/** −i·Log(z + i·√(1 − z)·√(1 + z)), for z next to 1, where it does not cancel. */
function arccosNearOne(t: Node): Node {
  const base = cutUnwrapped.get(t) ?? t;
  const rad = tMul(sqrtOneMinus(t), sqrtOnePlus(t));
  return noteFn(noteInvMeaning(tMul(tNeg(tI()), tLn(tAdd(base, tMul(tI(), rad)))), "acos", t), "acos", t);
}

export function tArccos(t: Node): Node {
  const hidden = hiddenBank(t, "real");
  if (hidden) return hidden;
  const base = cutUnwrapped.get(t) ?? t;
  const exact = knownValue(base);
  const negZeroIm = (exact && Object.is(exact.im, -0)) || cutImagOf(t) === -1;
  // Annex G: acos(±1 + 0i) has imag −0, acos(±1 − 0i) has imag +0. A real
  // argument is the real function (G.7): acos(1) is +0. The inv mark stays so
  // the ball can read the real argument; Im −0 is already the real value.
  if (exact && imagZero(exact) && exact.re === 1) {
    return negZeroIm ? recognized(tZero()) : noteInvMeaning(recognized(tZero()), "acos", t);
  }
  if (exact && imagZero(exact) && exact.re === -1) {
    return negZeroIm ? recognized(tPi()) : noteInvMeaning(recognized(tPi()), "acos", t);
  }
  // 2/2 is the exact rational 1, but it has no float knownValue, so the near-1
  // form ran and a loaded word printed 0 − 0i. The real function is +0.
  const rat = exactRationalOf(base);
  if (rat && rat.n === rat.d) {
    return negZeroIm ? recognized(tZero()) : noteInvMeaning(recognized(tZero()), "acos", t);
  }
  if (rat && rat.n === -rat.d) {
    return negZeroIm ? recognized(tPi()) : noteInvMeaning(recognized(tPi()), "acos", t);
  }
  if (exact && imagZero(exact) && exact.re === 0) {
    return noteFn(noteInvMeaning(tHalfOf(tPi()), "acos", t), "acos", t);
  }
  // Near +1 the range midpoint cannot tell 1 from 1 + 10^(−16): returning 0 printed
  // 0 for arccos(1 + 10^(−16)), which is 1.414×10^(−8) i. π/2 − arcsin cancels to a
  // zero exact mode cannot certify at 2/2, so the value is −i·Log(z + i·S).
  // Near −1, π − arccos(−z) is the other bank: negation flips Im +0 to −0, and
  // Annex G's acos of the positive side is already negative imag, so the
  // difference comes out positive. The ball template reads the argument.
  const known = tightValue(base);
  if (known && imagZero(known) && known.re === 1) return arccosNearOne(t);
  // acos = π/2 − asin, so a real x > 1 has negative imaginary part (Annex G).
  return noteFn(noteInvMeaning(noteRealImage(tSub(tHalfOf(tPi()), tArcsin(t)), t, Math.acos, 2), "acos", t), "acos", t);
}

export function tArctan(t: Node): Node {
  const hidden = hiddenBank(t, "imag");
  if (hidden) return hidden;
  // On the imaginary axis past ±i arctan is on its cut, and Annex G takes the bank
  // from the sign of the real zero (catan(±0 − 2i) = ±π/2 − 0.549i). The closed form
  // takes Re = sign(y)·π/2 there. With the sign the parser gave (noteAxisReal) and
  // a certified sign of y the bank is known; otherwise the value is refused.
  const re = realBounds(t);
  const realInfinite = realInfinitySign(t) === 1 || realInfinitySign(t) === -1;
  if (!(re && (re.lo > 0 || re.hi < 0)) && !factsOf(t).imaginaryUnit && !realInfinite) {
    const v = readingOf(t);
    const onAxis = re ? re.lo <= 0 && re.hi >= 0 : !!v && Math.abs(v.re) <= Math.abs(v.im) * 1e-12;
    // A sign from the parser says t is on the axis even where the float is NaN.
    if ((onAxis && v && Number.isFinite(v.im)) || (axisRealZero.has(t) && (!v || !Number.isFinite(v.re) || !Number.isFinite(v.im)))) {
      const at = imagSide(t);
      const sign = axisRealZero.get(t);
      // With no typed sign and a float well between −i and i, the closed form stands
      // (atan(tan(πi/2 + 10^(−200))) is off the axis). The float never moves a bank.
      const floatInside = sign === undefined && !!v && Math.abs(v.im) < 0.99;
      if (at.side !== "inside" && !floatInside) {
        const built = tArctanBuild(t);
        // The closed form's bank is Annex G's where the signs agree, past ±i or not.
        if (sign !== undefined && at.sign === sign) return built;
        if (sign === undefined) return refusedForSign(markUnverified(built));
        if (at.sign === 0 || at.side !== "past") {
          if (mayBeInfinite(t) || directionOf(t)) return refusedForSign(markUnverified(built));
          return onBank(noteFn(sign > 0 ? arctanRight(t) : tNeg(arctanRight(tNeg(t))), "atan", t));
        }
        return noteFn(at.sign > 0 ? tSub(built, tPi()) : tAdd(built, tPi()), "atan", t);
      }
    }
  }
  return tArctanBuild(t);
}

/**
 * arctan on the closed right half-plane: π/4 + arctan((t − 1)/(t + 1)). That
 * quotient is in the unit disk, off arctan's cuts, so on the imaginary axis this is
 * Annex G's catan(+0 + iy) on both sides of ±i, with no cut read and no sign of y
 * needed. With a −0 real part the value is −arctanRight(−t), catan being odd.
 */
function arctanRight(t: Node): Node {
  const w = tDiv(tSub(t, ONE), tAdd(t, ONE));
  return tAdd(tHalfOf(tHalfOf(tPi())), tMul(tNeg(tI()), tArtanhClosed(tMul(tI(), w), "mpmath")));
}

function tArctanBuild(t: Node): Node {
  // arctan(±∞) = ±π/2. The closed form evaluates ∞ − ∞ and printed undefined:
  // atan(1/0) and atan(ln(0)) are ±π/2.
  const infinite = realInfinitySign(t);
  if (infinite === 1) return tDiv(tPi(), tTwo());
  if (infinite === -1) return tNeg(tDiv(tPi(), tTwo()));
  const zero = oddAtZero(t);
  if (zero) return zero;
  const small = tinyRealArgument(t, "arctan");
  if (small) return small;
  const series = oddSeries(t, ARCTAN_ODD, SERIES_WIDE, "arctan");
  if (series) return series;
  // arctan has its poles at ±i, where it is ±∞i: arctan(iy) = i·artanh(y) and y → 1.
  // −i·artanh(i·i) did not see i·i as −1, so the infinity lost its quarter turn and
  // came out a real ∞: exp(−arctan(i)) was 0, and 1 + exp(−arctan(i)) a certified 1.
  // As a directed infinity, exp of it is undefined, as exp(ln(0)·i) already is.
  const tf = factsOf(t);
  const imUnit =
    t === tI()
      ? 1
      : t === tNeg(tI())
        ? -1
        : tf.imaginaryUnit ??
          (tf.imagRational && tf.imagRational.d === BigInt(1) && (tf.imagRational.n === BigInt(1) || tf.imagRational.n === BigInt(-1))
            ? Number(tf.imagRational.n)
            : 0);
  if (imUnit === 1) return tMul(tI(), tNeg(tLn(tZero())));
  if (imUnit === -1) return tMul(tI(), tLn(tZero()));
  // Exact reflection for huge real arguments: atan(x) = sgn(x)·π/2 − atan(1/x).
  // Threshold 10^242 (exp(560) > 10^243) keeps 1/x below SERIES_ODD (−241), so
  // atan(1/x) uses tinyRealArgument with a wire-carried seriesErrorExp and avoids
  // near-cut cancellation in −i·artanh(ix) for huge real x such as exp(800).
  const range = rangeOf(t);
  if (range.re && range.im && range.im.lo === 0 && range.im.hi === 0 && (range.re.lo > 1e242 || range.re.hi < -1e242)) {
    const sign = range.re.lo > 1e242 ? 1 : -1;
    const halfPi = sign > 0 ? tHalfOf(tPi()) : tNeg(tHalfOf(tPi()));
    return noteFn(noteRealArctan(tSub(halfPi, tArctan(tInv(t))), t), "atan", t);
  }
  const expArg = tf.builtFrom?.expArg;
  if (expArg && !isUnverified(t) && !isExactUnsure(t) && !dependsOnUnverified(t) && provenImagSign(expArg) === 0) {
    const ur = realBounds(expArg);
    if (ur && Number.isFinite(ur.lo) && Number.isFinite(ur.hi) && ur.lo > 560) {
      return noteFn(noteRealArctan(tSub(tHalfOf(tPi()), tArctan(tExp(tNeg(expArg)))), t), "atan", t);
    }
  }
  // A pure imaginary iy with |y| > 1 is i·artanh(y) on mpmath's cut.
  // artanh_mpmath(−2) = −artanh_mpmath(2), so arctan(−2i) = −π/2 − (artanh 2) i.
  if (range.re && range.im && Math.abs(range.re.lo) < 1e-6 && Math.abs(range.re.hi) < 1e-6 && (range.im.lo > 1 || range.im.hi < -1)) {
    return noteFn(noteInvMeaning(tMul(tI(), tArtanhClosed(tMul(tNeg(tI()), t), "mpmath")), "atan", t), "atan", t);
  }
  // arctan z = −i·artanh(iz), which holds on both cuts using mpmath's atanh.
  // Bypass tArtanh's < 1e-6 linear shortcut here: tArctan already
  // handled tiny arguments via tinyRealArgument / oddSeries above, so 1e-20 < |z| < 1e-6
  // stays on the exact closed form instead of dropping z³/3.
  return noteFn(noteInvMeaning(noteRealArctan(tMul(tNeg(tI()), tArtanhClosed(tMul(tI(), t), "mpmath")), t), "atan", t), "atan", t);
}

function asinhBox(t: Node): number | null {
  const range = rangeOf(t);
  if (!range.re || !range.im) return null;
  const ends = [range.re.lo, range.re.hi, range.im.lo, range.im.hi];
  if (!ends.every((end) => Number.isFinite(end))) return null;
  const re = Math.max(Math.abs(range.re.lo), Math.abs(range.re.hi));
  const im = Math.max(Math.abs(range.im.lo), Math.abs(range.im.hi));
  return Math.hypot(re, im);
}

/** True when every value in the range has magnitude at least `limit`. */
function asinhOutside(t: Node, limit: number): boolean {
  const range = rangeOf(t);
  if (!range.re || !range.im) return false;
  return range.re.lo >= limit || range.re.hi <= -limit || range.im.lo >= limit || range.im.hi <= -limit;
}

/**
 * ln(t + √(t − i)·√(t + i)): arsinh on the closed right half-plane. On the imaginary
 * axis it is Annex G's casinh(+0 + iy) for every y, and neither root nor the logarithm
 * is near its cut there, so a sum reads the same bank and rounding cannot move it.
 * With a −0 real part the value is −arsinhRight(−t), casinh being odd.
 */
function arsinhRight(t: Node): Node {
  return tLn(tAdd(t, tMul(tSqrt(tSub(t, tI())), tSqrt(tAdd(t, tI())))));
}

/**
 * arsinh(t) = −i·arcsin(i·t). With arcsin's counter-clockwise cut, this is
 * arcosh(y) + iπ/2 for iy with y > 1, and the odd value for −iy.
 * ±i are matched only as the i program itself: a float near ±i is not that node.
 */
export function tArsinh(t: Node): Node {
  const hidden = hiddenBank(t, "imag");
  if (hidden) return hidden;
  const zero = oddAtZero(t);
  if (zero) return zero;
  const known = knownValue(t);
  const zeroSign = certifiedZeroSign(t);
  if (zeroSign === -1) return recognized(negativeZero());
  if (zeroSign === 1) return recognized(tZero());
  if (!isUnverified(t) && !isExactUnsure(t) && !dependsOnUnverified(t) && known && known.re === 0 && (known.im === 0 || Object.is(known.im, -0))) {
    // A point whose real part is −0 is arsinh(−0) = −0. The +0 point already returned above.
    return recognized(Object.is(known.re, -0) ? negativeZero() : tZero());
  }
  const unit = factsOf(t).imaginaryUnit;
  if (unit) {
    const quarter = tMul(tI(), tHalfOf(tPi()));
    return recognized(unit === 1 ? quarter : tNeg(quarter));
  }
  // arsinh x = x − x³/6 + …: for a real of known decade at or below 10^(−241) the leading term is
  // the shortcut every odd function takes, and the ball adds its remainder. Without it a decade past
  // float range reached arcsin's series with an empty float box and was refused.
  const small = tinyRealArgument(t, "asinh");
  if (small) return small;
  // On the imaginary axis past ±i, arsinh is on its cut, and Annex G takes the
  // bank from the sign of the real zero: casinh(±0 − yi) = ±arcosh(y) − iπ/2 and
  // casinh(±0 + yi) = ±arcosh(y) + iπ/2. arsinh(t) = −i·asin(i·t), and the real
  // zero of t is the imaginary zero of i·t, so asin's cutImag reading gives the
  // bank. Only the parser and the keys know that sign (noteAxisReal); without
  // it the value is refused, since either bank could be the answer.
  const re = realBounds(t);
  const im = rangeOf(t).im;
  const scaled = tMul(tI(), t);
  if (provenImagSign(t) === 0 && !isUnverified(t) && !isExactUnsure(t) && !dependsOnUnverified(t) && cutImagOf(t) !== -1 && floatHuge(t)) {
    const rb = realBounds(t);
    const sgn = rb && rb.lo > 0 ? 1 : rb && rb.hi < 0 ? -1 : provenRealSign(t, 0);
    if (sgn !== 0) pureImag.set(scaled, sgn);
  }
  let asinArg = scaled;
  // ±i themselves are branch points, not on the cut: an exact |Im| ≤ 1 is off it.
  const kv = knownValue(t);
  const pastUnit = kv ? Math.abs(kv.im) > 1 : !im || im.lo < -1 || im.hi > 1;
  // A real part that may be 0 but is not proven so ((−0 − 3i)/1, acos(2)·(−3)) is
  // on the cut too. The parser's type can still give its sign (2i/(−1) is
  // imaginary, real part +0); without one the value is refused.
  // A certified nonzero real part is off the axis, and then t is not read.
  const av = re && (re.lo > 0 || re.hi < 0) ? null : readingOf(t);
  const avPast = !!av && Number.isFinite(av.im) && Math.abs(av.im) > 1;
  const exactAxis = !!re && re.lo === 0 && re.hi === 0;
  const mayBeAxis = !exactAxis && (re ? re.lo <= 0 && re.hi >= 0 : !!av && Math.abs(av.re) <= Math.abs(av.im) * 1e-12);
  const sign = axisRealZero.get(t);
  // The sign came with a type that puts t on the axis, so no float is needed for it
  // (acosh(−0.5) has none). The stamp is read only on the cut.
  if (sign !== undefined && !(re && (re.lo > 0 || re.hi < 0)) && (pastUnit || avPast)) asinArg = noteCutImag(scaled, sign);
  else if ((exactAxis && pastUnit) || (mayBeAxis && avPast)) {
    return refusedForSign(markUnverified(noteFn(noteRealImage(tMul(tNeg(tI()), tArcsin(scaled)), t, Math.asinh, 1), "asinh", t)));
  }
  const node = noteRealImage(tMul(tNeg(tI()), tArcsin(asinArg)), t, Math.asinh, 1);
  // Where the signs differ, the sum of arcsin's circuit is on a cut: near ±i it reads
  // the other bank (asinh(−i − i·e^(−50)) + 1), a value with no range cannot be placed
  // (asinh(−4i/2)), and a multiple of π was refused (asinh(−πi)). arsinhRight is on the
  // bank of the sign with no cut to read. Elsewhere arcsin's circuit is kept: it
  // cancels exactly (asinh(−2i) + asinh(2i) has no imaginary bound).
  if (sign !== undefined && asinArg !== scaled && imagSide(t).sign !== sign) {
    // The certified range, not the float: cancellation noise can look far from ±i.
    const imRange = rangeOf(t).im;
    const farFromUnit = !!imRange && (imRange.lo > 1.001 || imRange.hi < -1.001);
    if (!farFromUnit || axisAngle.has(t)) {
      if (mayBeInfinite(t) || directionOf(t)) return refusedForSign(markUnverified(node));
      const right = sign > 0 ? arsinhRight(t) : tNeg(arsinhRight(tNeg(t)));
      if (!asinhOutside(t, 1e-4)) notePrecision(right, { kind: "asinh", arg: t });
      // Far from ±i this is the same kind of value as asinh(−2i), off both axes.
      return farFromUnit ? noteFn(right, "asinh", t) : onBank(noteFn(right, "asinh", t));
    }
  }
  if (!asinhOutside(t, 1e-4)) notePrecision(node, { kind: "asinh", arg: t });
  return noteFn(node, "asinh", t);
}

/** ∞ aimed along the real axis, quarter turn 0 (+∞) or 2 (−∞), including a typed ±inf. */
function directedRealInfinity(t: Node, quarter: 0 | 2): boolean {
  const dir = recordedDirection(t);
  if (!dir) return false;
  const q = ((dir.quarter % 4) + 4) % 4;
  return q === quarter;
}

/** Principal arcosh: ln(z + sqrt(z−1)·sqrt(z+1)). sqrt(z²−1) flips the real part for Re(z) < −1. */
export function tArcosh(t: Node): Node {
  const hidden = hiddenBank(t, "real");
  if (hidden) return hidden;
  const base = cutUnwrapped.get(t) ?? t;
  const lowerBank = cutImagOf(t) === -1;
  // At t = 1, arcosh(1) = 0; without an early return, tLn(tAdd(t, tZero()))
  // folds onto the shared tZero() node and stamps arcosh(t) onto it, which
  // creates a cycle whenever t itself contains tZero() (e.g. sqrt(1)).
  if (provenInteger(base) === BigInt(1) && !isUnverified(base) && !isExactUnsure(base) && !dependsOnUnverified(base)) {
    return recognized(tZero());
  }
  // At t = ±1 one root is an exact 0 and the radical is 0. Multiplying that
  // computed 0 by sqrt(−2) is refused as a signed zero, which refused arcosh(−1) = iπ.
  const below = tSub(base, ONE);
  const above = tAdd(base, ONE);
  const rad = certifiedZeroSign(below) !== null || certifiedZeroSign(above) !== null ? tZero() : tMul(tSqrt(below), tSqrt(above));
  const raw = tLn(tAdd(base, rad));
  // Never annotate the shared tZero() node or any node reachable inside t.
  const canAnnotate = raw !== tZero() && !wouldCreateFactCycle(raw, t);
  const node = canAnnotate ? noteInvMeaning(raw, "acosh", t) : raw;
  // The float product can land just below the cut. Exact keeps this circuit.
  if (canAnnotate) notePrecision(node, { kind: "arcosh", arg: t });
  // arcosh(−∞) is +∞ + πi and arcosh(+∞) is +∞. The circuit is ∞ − ∞ and was certified undefined.
  if (realSignedInfinity(base) !== null || directedRealInfinity(base, 0) || directedRealInfinity(base, 2)) return markUnverified(node);
  const re = realBounds(base);
  if (re && re.lo > 1 && provenImagSign(base) === 0) {
    noteRealImage(node, base, Math.acosh, 1 / Math.sqrt(Math.max(1e-12, re.lo * re.lo - 1)));
  }
  // A lower-bank acosh(x - 0i) on x < 1 has upper-bank gates; mark it bank-built so
  // bare words are withheld and later cuts on it do not read the wrong bank.
  const finish = (out: Node): Node => (lowerBank && !(re && re.lo >= 1) ? onBank(out) : out);
  // Annex G's cacosh has a real part ≥ +0, so one on the imaginary axis (acosh(−0) =
  // +0 + iπ/2) has the real zero +0, which asinh and atan read past ±i.
  if (!isUnverified(node) && !isExactUnsure(node)) {
    // A certified real in [−1, 1] gives +0 ± i·acos x, and acos x is past 1 below
    // cos 1 = 0.5403…; the float may be NaN there (acosh(−0.5)).
    const x = provenImagSign(base) === 0 ? re : null;
    const onUnit = !!x && x.lo >= -1 && x.hi < 0.54;
    // The result is on the axis only for an argument that may be a real in [−1, 1],
    // and only then is it read: a float reading can cost seconds (check 208).
    const mayBeUnit = !(re && (re.lo > 1 || re.hi < -1)) && !provenImagSign(base);
    const v = !onUnit && mayBeUnit ? readingOf(node) : null;
    if (onUnit || (v && Number.isFinite(v.im) && Math.abs(v.im) > 1 && Math.abs(v.re) <= Math.abs(v.im) * 1e-12)) {
      const wrapped = noteAxisReal(node, 1);
      if (onUnit) imagSideOf.set(wrapped, { side: "past", sign: lowerBank ? -1 : 1 });
      // A complex +0 ± yi, not an imaginary: its negation has the real part −0.
      complexAxis.add(wrapped);
      return finish(wrapped);
    }
  }
  return finish(node);
}

/**
 * ½ ln|(1+x)/(1−x)| + imagSign·iπ/2 for a real x > 1.
 * Annex G catanh(x + 0i) uses +iπ/2; catanh(x − 0i) uses −iπ/2.
 * mpmath's atanh (used by tArctan) uses −iπ/2 for x > 1.
 */
function artanhAboveOne(base: Node, imagSign: -1 | 1, arg?: Node): Node {
  const ratio = tDiv(tAdd(base, ONE), tSub(base, ONE));
  const re = tHalfOf(tLn(tAbs(ratio)));
  const im = tMul(tI(), tHalfOf(tPi()));
  const out = imagSign > 0 ? tAdd(re, im) : tSub(re, im);
  return arg ? noteInvMeaning(out, "atanh", arg) : out;
}

/** −½ ln|(1−x)/(−1−x)| + imagSign·iπ/2 for a real x < −1 (Annex G catanh). */
function artanhBelowNegOne(base: Node, imagSign: -1 | 1, arg: Node): Node {
  const neg = tNeg(base);
  const ratio = tDiv(tAdd(neg, ONE), tSub(neg, ONE));
  const re = tNeg(tHalfOf(tLn(tAbs(ratio))));
  const im = tMul(tI(), tHalfOf(tPi()));
  return noteInvMeaning(imagSign > 0 ? tAdd(re, im) : tSub(re, im), "atanh", arg);
}

function tArtanhClosed(t: Node, bank: "annexG" | "mpmath" = "annexG"): Node {
  const base = cutUnwrapped.get(t) ?? t;
  // artanh(±1) is ±∞, kept as ln 0 so it has a direction. The quotient of square
  // roots divides by a 0 and gives an infinity with none, which i·artanh(1) turned
  // into a real ∞.
  const unit = provenInteger(base);
  if (unit === BigInt(1)) return tNeg(tLn(tZero()));
  if (unit === BigInt(-1)) return tLn(tZero());
  // The real-axis circuit is for a proven real with the whole range past ±1. A range
  // midpoint read Im ∈ [0, 5·10^(−324)] as 0, and atanh(2 + e^(−2000) i) took the other bank.
  const re = realBounds(base);
  const real = provenImagSign(base) === 0;
  if (bank === "mpmath") {
    if (real && re && re.lo > 1) return noteFn(artanhAboveOne(base, -1), "atanh", t);
    if (real && re && re.hi < -1) return noteFn(tNeg(artanhAboveOne(tNeg(base), -1)), "atanh", t);
    return noteFn(tLn(tDiv(tSqrt(tAdd(ONE, base)), tSqrt(tSub(ONE, base)))), "atanh", t);
  }
  const side = cutSide(t);
  if (real && (side === 0 || cutImagOf(t) === -1)) {
    const imagSign: -1 | 1 = side === -1 ? -1 : 1;
    if (provenAboveOne(t)) return noteFn(artanhAboveOne(base, imagSign, t), "atanh", t);
    if (provenBelowNegOne(t)) return noteFn(artanhBelowNegOne(base, imagSign, t), "atanh", t);
  }
  // Log(√(1+z) / √(1−z)) with the principal √ and Log. For a proven real with Im +0
  // near +1 (unproved side), −i·√(z − 1) matches √(1 − z) on both sides of 1 so a
  // gate-walk fallback (e.g. when the ball touches 1) still reads Annex G's +iπ/2
  // past 1 instead of −iπ/2. Symmetrically, −i·√(−1 − z) matches √(1 + z) on both
  // sides of −1 for a proven real with Im −0.
  const num =
    real && side === -1 && (!re || (re.hi < -0.999 && re.lo <= -1))
      ? tMul(tNeg(tI()), tSqrt(tSub(tMinusOne(), base)))
      : tSqrt(tAdd(ONE, base));
  const den =
    real && side === 0 && (!re || (re.lo > 0.999 && re.hi >= 1)) && !provenAtMostOne(base)
      ? tMul(tNeg(tI()), tSqrt(tSub(base, ONE)))
      : tSqrt(tSub(ONE, base));
  const out = noteFn(noteInvMeaning(tLn(tDiv(num, den)), "atanh", t), "atanh", t);
  if (side !== 1 && side !== -1 && !provenAtMostOne(t)) bankUnproved.set(out, { arg: base, negativeAgrees: side === 0 });
  return out;
}

export function tArtanh(t: Node): Node {
  const hidden = hiddenBank(t, "real");
  if (hidden) return hidden;
  const zero = oddAtZero(t);
  if (zero) return zero;
  const known = tightValue(t);
  // artanh z = z + z³/3: the dropped cubic is not exact, as in tSinh.
  const mag = known ? Math.hypot(known.re, known.im) : Number.NaN;
  if (mag < 1e-6 || structurallyTiny(t, -7) || tinyScale(t, -7) !== null) return smallHyperbolic(t, "atanh", mag);
  return tArtanhClosed(t);
}

/** Exact rational log_base(value) = p/q when base^p = value^q for small integers |p| <= 64, 1 <= q <= 8. */
function exactRationalLog(base: Rational, value: Rational): Rational | null {
  if (base.n <= BigInt(0) || value.n <= BigInt(0) || base.n === base.d) return null;
  if (value.n === value.d) return { n: BigInt(0), d: BigInt(1) };
  // Normalize base > 1 by inverting if base < 1 (flips sign of log).
  let bn = base.n;
  let bd = base.d;
  let flipBase = false;
  if (bn < bd) {
    [bn, bd] = [bd, bn];
    flipBase = true;
  }
  let vn = value.n;
  let vd = value.d;
  let flipVal = false;
  if (vn < vd) {
    [vn, vd] = [vd, vn];
    flipVal = true;
  }
  const sign = flipBase === flipVal ? BigInt(1) : BigInt(-1);
  // Check value^q === base^p for 1 <= q <= 8 and 1 <= p <= 64 (strictly increasing powers).
  let vnq = BigInt(1);
  let vdq = BigInt(1);
  for (let q = 1; q <= 8; q += 1) {
    vnq *= vn;
    vdq *= vd;
    if (vnq.toString().length > 200 || vdq.toString().length > 200) break;
    let bnp = BigInt(1);
    let bdp = BigInt(1);
    for (let p = 1; p <= 64; p += 1) {
      bnp *= bn;
      bdp *= bd;
      if (bnp === vnq && bdp === vdq) return { n: sign * BigInt(p), d: BigInt(q) };
      if (bnp > vnq && bdp >= vdq) break;
      if (bnp.toString().length > 200 || bdp.toString().length > 200) break;
    }
  }
  return null;
}

/**
 * True when `t` is a certified finite nonzero: not an infinity, not a zero, and
 * some exact fact or a range puts it off 0. ln of the base of a lower-bank log
 * has to be this, or the quotient divides by 0.
 */
function certifiedNonzeroFinite(t: Node): boolean {
  if (isUnverified(t) || isExactUnsure(t) || dependsOnUnverified(t)) return false;
  if (mayBeInfinite(t) || isNonfiniteNode(t) || realInfinitySign(t) !== null || directionOf(t) !== null) return false;
  if (certifiedZeroSign(t) !== null || isKnownZero(t) || provenInteger(t) === BigInt(0)) return false;
  if (!provenFinite(t)) return false;
  if (realDirection(t) === 1 || realDirection(t) === -1 || pureImagDirection(t) !== null) return true;
  const n = provenInteger(t);
  if (n !== undefined && n !== BigInt(0)) return true;
  const q = exactRationalOf(t);
  if (q && q.n !== BigInt(0)) return true;
  const imq = factsOf(t).imagRational;
  if (imq && imq.n !== BigInt(0)) return true;
  const angle = factsOf(t).angle;
  if (angle && angle.q.n !== BigInt(0)) return true;
  const kv = knownValue(t);
  if (kv && Number.isFinite(kv.re) && Number.isFinite(kv.im) && (kv.re !== 0 || kv.im !== 0)) return true;
  const range = rangeOf(t);
  if (range.re && (range.re.lo > 0 || range.re.hi < 0)) return true;
  if (range.im && (range.im.lo > 0 || range.im.hi < 0)) return true;
  return false;
}

/** True when `base` is proved not equal to 1. A base that may be 1 has ln 0. */
function provedNotOne(base: Node): boolean {
  const n = provenInteger(base);
  if (n !== undefined) return n !== BigInt(1);
  const q = exactRationalOf(base);
  if (q) return q.n !== q.d;
  const kv = knownValue(base);
  if (kv && Number.isFinite(kv.re) && Number.isFinite(kv.im)) return !(kv.re === 1 && imagZero(kv));
  const range = rangeOf(base);
  if (range.re && range.im) {
    if (range.re.hi < 1 || range.re.lo > 1) return true;
    if (range.im.lo > 0 || range.im.hi < 0) return true;
  }
  // A certified negative on the lower bank (−2 − 0i) is not +1.
  if (lowerBankCut(base) && belowCutMagnitude(base)) return true;
  return false;
}

/**
 * The base of log is unusable when it may be 1 (ln may be 0), or 0, or infinite.
 * Anything not proved off those is refused: the quotient would divide by 0.
 */
function logBaseUnusable(base: Node): boolean {
  if (isUnverified(base) || isExactUnsure(base) || dependsOnUnverified(base)) return true;
  if (mayBeInfinite(base) || isNonfiniteNode(base) || realInfinitySign(base) !== null || directionOf(base) !== null) return true;
  if (certifiedZeroSign(base) !== null || isKnownZero(base) || provenInteger(base) === BigInt(0)) return true;
  return !provedNotOne(base);
}

export function tLogBase(base: Node, value: Node): Node {
  const hidden = hiddenBank(base, "negative") ?? hiddenBank(value, "negative");
  if (hidden) return hidden;
  // ln of a lower-bank operand is already certified (tLnBuild → belowCutMagnitude).
  // The log word takes the upper bank, so the quotient of those logarithms is the value.
  if (lowerBankCut(base) || lowerBankCut(value)) {
    if (logBaseUnusable(base)) return markUnverified(applyProgram("log", { x: base, y: value }));
    const lnB = tLn(base);
    const lnV = tLn(value);
    if (!certifiedNonzeroFinite(lnB) || isUnverified(lnV) || isExactUnsure(lnV) || dependsOnUnverified(lnV) || mayBeInfinite(lnV)) {
      return markUnverified(applyProgram("log", { x: base, y: value }));
    }
    return tDiv(lnV, lnB);
  }
  const node = applyProgram("log", { x: base, y: value });
  if (!isUnverified(base) && !isUnverified(value) && !isExactUnsure(base) && !isExactUnsure(value)) {
    const rb = exactRationalOf(base);
    const rv = exactRationalOf(value);
    if (rb && rv) {
      const q = exactRationalLog(rb, rv);
      if (q) learn(node, { rational: q });
    }
  }
  return node;
}

export function tAvg(a: Node, b: Node): Node {
  return tHalfOf(tAdd(a, b));
}

function tAbs(t: Node): Node {
  // abs(−0) is +0. −0 < 0 is false, so the sign test would return the −0 leaf.
  if (certifiedZeroSign(t) !== null) return tZero();
  const known = approxValue(t);
  const re = rangeOf(t).re;
  const im = rangeOf(t).im;
  if (
    known &&
    (known.im === 0 || Object.is(known.im, -0)) &&
    Object.is(known.re, -0) &&
    provenReal(t) &&
    re &&
    re.lo === 0 &&
    re.hi === 0 &&
    im &&
    im.lo === 0 &&
    im.hi === 0
  ) {
    return tZero();
  }
  // x or −x only for a sign the range holds.
  if (known && known.im === 0 && re && provenReal(t) && (known.re < 0 ? re.hi <= 0 : re.lo >= 0)) return known.re < 0 ? tNeg(t) : t;
  return tSqrt(tSqr(t));
}

/** |z| of a complex z is analytic nowhere, so no word computes it: refuse a value proved non-real. */
function refuseComplex(t: Node, name: string): void {
  const im = rangeOf(t).im;
  if (im && (im.lo > 0 || im.hi < 0)) {
    throw new EmlError(`${name} takes real values. |z| of a complex z is not an EML function: it is analytic nowhere.`);
  }
}

/**
 * The long negation word (`APP_WORDS.neg`), not the short `minus` program.
 * Two of them around √(z · z) are still ±z on the gates, and the shape is not
 * a square root a user wrote, so the ball engine can read it as |z|.
 */
const ABS_NEG_WORD = "111111111E1EEEE11EEEE1EExE1EE1E";
const absNegTemplate = memo(() => nodeFromCompact(ABS_NEG_WORD));

function absShape(t: Node): Node {
  const neg = (n: Node) => substitute(absNegTemplate(), { x: n });
  const node = neg(neg(tSqrt(tSqr(t))));
  markAbsModulus(node);
  return node;
}

/**
 * |x| for a real x. A proved real is x, −x, or √(x · x). A proved imaginary part
 * is refused. Anything else — a variable, a widened −i, a division, a non-integer
 * power — is the abs word. Its gates are still ±z; the ball engine reads that
 * shape as the real modulus.
 */
export function tAbsReal(t: Node): Node {
  refuseComplex(t, "abs");
  if (provenReal(t)) return tAbs(t);
  const node = absShape(t);
  // An operand that may be infinite and is not a proved real: the engine reads the
  // abs word only for a finite operand, and the gates are ±z. abs(∞i) printed ∞i,
  // and ln of it ∞ + iπ/2. Refuse rather than certify that. A certified real ±∞
  // (inf, −inf, a signed pole) keeps main's reading.
  if (mayBeInfinite(t) || isNonfiniteNode(t) || nonFiniteFactor(t) || realInfinitySign(t) !== null || directionOf(t) !== null) {
    if (realInfinitySign(t) !== null && !isUnverified(t) && !isExactUnsure(t) && !dependsOnUnverified(t)) return tAbs(t);
    return markUnverified(markInfiniteSource(node));
  }
  if (isUnverified(t) || dependsOnUnverified(t)) return markUnverified(node);
  if (isExactUnsure(t)) return markExactUnsure(node);
  return node;
}

/**
 * A finite real point whose value is safe to return as min or max.
 * Certified ±0 come from the sign, not from `knownValue`: a computed point
 * whose float is −0 is not a sign this engine will stand behind.
 * Returns −0 for a certified negative zero, and null when the node is not
 * that kind of point (a variable, a complex, an interval).
 */
function realExtremePoint(n: Node): number | null {
  if (isUnverified(n) || isExactUnsure(n) || dependsOnUnverified(n)) return null;
  const z = certifiedZeroSign(n);
  if (z === -1) return -0;
  if (z === 1) return 0;
  if (!provenReal(n)) return null;
  const v = knownValue(n);
  if (!v || !Number.isFinite(v.re) || v.im !== 0 || Object.is(v.im, -0) || v.re === 0) return null;
  return v.re;
}

/**
 * IEEE min/max when both operands are known real points. The formula's |a − b|
 * is the real absolute value, and that maps both zeros to +0, so min(+0, −0)
 * and max(−0, −0) came out as +0. −0 is below +0: min takes −0 if either
 * argument is −0, and max takes −0 only when both are.
 */
/**
 * A certified −0 that min or max produced, as its own leaf rather than the shared
 * −0 leaf. abs of it reads the real modulus, +0 (|−0| = +0), on every route.
 */
function extremeNegZero(): Node {
  return freshInput({ re: -0, im: 0 }, "-0");
}

function handedExtreme(node: Node): Node {
  return certifiedZeroSign(node) === -1 ? extremeNegZero() : node;
}

function pickExtreme(a: Node, b: Node, which: "min" | "max"): Node | null {
  const ar = realExtremePoint(a);
  const br = realExtremePoint(b);
  if (ar === null || br === null) return null;
  if (ar === 0 && br === 0) {
    const neg = which === "min" ? Object.is(ar, -0) || Object.is(br, -0) : Object.is(ar, -0) && Object.is(br, -0);
    return neg ? extremeNegZero() : tZero();
  }
  if (ar < br) return which === "min" ? handedExtreme(a) : handedExtreme(b);
  if (br < ar) return which === "min" ? handedExtreme(b) : handedExtreme(a);
  return handedExtreme(which === "min" ? a : b);
}

function extremeFormula(a: Node, b: Node, which: "min" | "max"): Node {
  return which === "min" ? tHalfOf(tSub(tAdd(a, b), tAbs(tSub(a, b)))) : tHalfOf(tAdd(tAdd(a, b), tAbs(tSub(a, b))));
}

/**
 * The formula on two distinct variables. A known range or an identical operand
 * folds it (a − a is 0, so min(z, z) became z, and a complex 1/(−i) took a
 * shorter sum). Those folds are the real absolute value, and on a complex
 * operand they certify a principal square root. Splicing the operands into the
 * unspecialized word keeps the shape the enclosure recognizes.
 */
let canonMin: Node | null = null;
let canonMax: Node | null = null;
onCircuitIsolate(() => {
  canonMin = null;
  canonMax = null;
});

function canonicalExtreme(which: "min" | "max"): Node {
  const cached = which === "min" ? canonMin : canonMax;
  if (cached) return cached;
  const built = extremeFormula(V("x"), V("y"), which);
  if (which === "min") canonMin = built;
  else canonMax = built;
  return built;
}

function unspecializedExtreme(a: Node, b: Node, which: "min" | "max"): Node {
  if (provenReal(a) && provenReal(b)) return extremeFormula(a, b, which);
  if (a.type === "var" && b.type === "var" && a !== b) return extremeFormula(a, b, which);
  const node = substitute(canonicalExtreme(which), { x: a, y: b });
  if (
    mayBeInfinite(a) ||
    mayBeInfinite(b) ||
    isNonfiniteNode(a) ||
    isNonfiniteNode(b) ||
    nonFiniteFactor(a) ||
    nonFiniteFactor(b) ||
    realInfinitySign(a) !== null ||
    realInfinitySign(b) !== null ||
    directionOf(a) !== null ||
    directionOf(b) !== null
  ) {
    return markUnverified(markInfiniteSource(node));
  }
  if (isUnverified(a) || isUnverified(b) || dependsOnUnverified(a) || dependsOnUnverified(b)) return markUnverified(node);
  if (isExactUnsure(a) || isExactUnsure(b)) return markExactUnsure(node);
  return node;
}

/** min(a, b) = (a + b − |a − b|)/2 for real a, b (`Eml.AppMinMax.min_real_correct`). */
export function tMinReal(a: Node, b: Node): Node {
  refuseComplex(a, "min");
  refuseComplex(b, "min");
  return pickExtreme(a, b, "min") ?? unspecializedExtreme(a, b, "min");
}

/** max(a, b) = (a + b + |a − b|)/2 for real a, b (`Eml.AppMinMax.max_real_correct`). */
export function tMaxReal(a: Node, b: Node): Node {
  refuseComplex(a, "max");
  refuseComplex(b, "max");
  return pickExtreme(a, b, "max") ?? unspecializedExtreme(a, b, "max");
}

export function tHypot(a: Node, b: Node): Node {
  // A refused operand's float and rational are placeholders, often 0. Taking one as a
  // zero dropped that operand: 2^hypot((10^400+π)−(10^400+e), 0·(1+i)) certified 1.
  const refused = (n: Node) => isUnverified(n) || isExactUnsure(n) || dependsOnUnverified(n);
  if (refused(a) || refused(b)) {
    // Float mode keeps its own reading when neither operand is more than exact-unsure.
    const node = rawMul(a, b);
    return dependsOnUnverified(a) || dependsOnUnverified(b) ? markUnverified(node) : markExactUnsure(node);
  }
  const ra = exactRationalOf(a);
  const rb = exactRationalOf(b);
  if (ra && rb) {
    if (ra.n === BigInt(0) && rb.n === BigInt(0) && !isUnverified(a) && !isUnverified(b) && !isExactUnsure(a) && !isExactUnsure(b) && !dependsOnUnverified(a) && !dependsOnUnverified(b)) return tZero();
    if (ra.n === BigInt(0)) return rb.n < BigInt(0) ? tNeg(b) : b;
    if (rb.n === BigInt(0)) return ra.n < BigInt(0) ? tNeg(a) : a;
  }
  const va = approxValue(a);
  const vb = approxValue(b);
  if (va && vb && va.im === 0 && vb.im === 0) {
    const zeroA = knownValue(a)?.re === 0;
    const zeroB = knownValue(b)?.re === 0;
    if (zeroA && zeroB && !isUnverified(a) && !isUnverified(b) && !isExactUnsure(a) && !isExactUnsure(b) && !dependsOnUnverified(a) && !dependsOnUnverified(b)) return tZero();
    const ma = Math.abs(va.re);
    const mb = Math.abs(vb.re);
    if (zeroA) return tAbs(b);
    if (zeroB) return tAbs(a);
    const moderate = ma < 1e150 && mb < 1e150 && ma > 1e-150 && mb > 1e-150;
    if (moderate) return tSqrt(tAdd(tSqr(a), tSqr(b)));
    const big = ma >= mb ? a : b;
    const small = ma >= mb ? b : a;
    return tMul(tAbs(big), tSqrt(tAdd(ONE, tSqr(tDiv(small, big)))));
  }
  return tSqrt(tAdd(tSqr(a), tSqr(b)));
}

const intCache = new Map<number, Node>();

/** Non-negative and negative integers, built from the constant 1. */
export function integerNode(n: number): Node {
  if (!Number.isInteger(n) || !Number.isSafeInteger(n)) {
    throw new Error(`Cannot build ${n} from 1.`);
  }
  const hit = intCache.get(n);
  if (hit) return hit;
  return isolateCircuit(() => integerNodeBuild(n));
}

function integerNodeBuild(n: number): Node {
  beginInteger(n);
  let node: Node;
  try {
    if (n === 0) node = tZero();
    else if (n === 1) node = ONE;
    else if (n === 2) node = tTwo();
    else if (n === -1) node = tMinusOne();
    else if (n === 3) node = tThree();
    else if (n < 0) node = tNeg(integerNode(-n));
    else if (n % 2 === 0) node = tMul(integerNode(n / 2), tTwo());
    else node = tAdd(integerNode(n - 1), ONE);
    // A stored word for this integer (−2, −3, 4), when it is shorter and adds no ln 0.
    const id = String(n);
    if (n < -1 || n > 3) {
      if (Object.hasOwn(SHORT_PROGRAMS, id)) node = preferShorter(node, programNode(id));
    }
  } finally {
    endInteger(n);
  }
  tagReal(node, n);
  intCache.set(n, node);
  return node;
}

installIntegerBuilder(integerNode);

/**
 * A decimal literal. Integers and short decimals become pure EML circuits.
 * Anything too large to build from 1 is an input terminal.
 */
function digitsToInteger(sign: number, digits: string): Node {
  const body = digits.replace(/^0+(?=\d)/, "") || "0";
  if (body.length > 40) throw new EmlError("That integer is too long to build from 1.");
  if (body.length <= 15) {
    const n = Number(body);
    if (Number.isSafeInteger(n)) return integerNode(sign * n);
  }
  let node = tZero();
  const ten = integerNode(10);
  for (const ch of body) node = tAdd(tMul(node, ten), integerNode(Number(ch)));
  return sign < 0 ? tNeg(node) : node;
}

function pow10(exp: number): Node {
  if (exp === 0) return ONE;
  let result: Node = ONE;
  let base = integerNode(10);
  let n = exp;
  while (n > 0) {
    if (n % 2 === 1) result = tMul(result, base);
    n = Math.floor(n / 2);
    if (n > 0) base = tMul(base, base);
  }
  return result;
}

export function literalNode(text: string): Node {
  return isolateCircuit(() => literalNodeBuild(text));
}

function literalNodeBuild(text: string): Node {
  const trimmed = text.trim();
  if (!trimmed) throw new EmlError(`Cannot read the number ${text}.`);
  if (/^[+-]?0[xob]/i.test(trimmed)) throw new EmlError(`Cannot read the number ${text}.`);
  if (/^-0(?:\.0+)?(?:[eE][+-]?\d+)?$/.test(trimmed)) return negativeZero();
  if (!Number.isFinite(Number(trimmed)) && /^[+-]?(?:inf|infinity)$/i.test(trimmed)) {
    const negative = trimmed.startsWith("-");
    return noteNonfinite(input({ re: negative ? -Infinity : Infinity, im: 0 }, trimmed), negative ? -1 : 1);
  }
  // The expression box reads .5e3 and 1.e5 as numbers, as it reads .5 and 5.
  const sci = /^([+-]?)(\d*)(?:\.(\d*))?[eE]([+-]?\d+)$/.exec(trimmed);
  if (sci && (sci[2] || sci[3])) {
    const sign = sci[1] === "-" ? -1 : 1;
    const exp = Number(sci[4]);
    const frac = sci[3] ?? "";
    const digits = `${sci[2]}${frac}`.replace(/^0+(?=\d)/, "") || "0";
    const expAdj = exp - frac.length;
    if (digits.length > 40) throw new EmlError("That integer is too long to build from 1.");
    if (!Number.isInteger(exp) || Math.abs(expAdj) > 1_000_000) {
      throw new EmlError("That exponent is too large to build.");
    }
    const magnitude =
      expAdj >= 0 ? tMul(digitsToInteger(1, digits), pow10(expAdj)) : tDiv(digitsToInteger(1, digits), pow10(-expAdj));
    const signed = sign < 0 ? tNeg(magnitude) : magnitude;
    if (digits !== "0") noteDecade(signed, expAdj + digits.length - 1);
    if (Math.abs(expAdj) <= DECIMAL_SCALE_MAX) {
      const n = BigInt(sign) * BigInt(digits) * (expAdj > 0 ? BigInt(10) ** BigInt(expAdj) : BigInt(1));
      noteExactDecimal(signed, { n, s: expAdj < 0 ? -expAdj : 0 });
    }
    const numeric = Number(trimmed);
    if (!Number.isFinite(numeric) || numeric === 0) return signed;
    // The float is the decimal only when it is an integer the float holds exactly:
    // 1.0000000000000001e0 rounds to 1, and tagging it the integer 1 made 1.0000000000000001e0 − 1 a certified 0.
    const whole = digits.replace(/0+$/, "") || "0";
    const shift = expAdj + (digits.length - whole.length);
    const integral = shift >= 0 && Number.isSafeInteger(numeric) && BigInt(whole) * BigInt(10) ** BigInt(shift) === BigInt(Math.abs(numeric));
    return integral ? tagReal(signed, numeric) : tagFloat(signed, { re: numeric, im: 0 });
  }
  if (/^[+-]?\d+$/.test(trimmed)) {
    return digitsToInteger(trimmed.startsWith("-") ? -1 : 1, trimmed.replace(/^[+-]/, ""));
  }
  const match = /^([+-]?)(\d*)(?:\.(\d*))?$/.exec(trimmed);
  if (match && (match[2] || match[3])) {
    const sign = match[1] === "-" ? -1 : 1;
    const whole = match[2] || "0";
    const frac = match[3] ?? "";
    const digits = `${whole}${frac}`.replace(/^0+(?=\d)/, "") || "0";
    if (!frac) {
      const wholeNode = digitsToInteger(sign, digits);
      return wholeNode;
    }
    if (digits.length <= 40 && frac.length <= 40) {
      const magnitude = tDiv(digitsToInteger(1, digits), pow10(frac.length));
      const signed = sign < 0 ? tNeg(magnitude) : magnitude;
      return noteExactDecimal(signed, { n: BigInt(sign) * BigInt(digits), s: frac.length });
    }
    // Zeros after the last significant digit are not digits: 0.000…0 is 0 and
    // 1.000…0 is 1. A short significand further right is the exponent form, with
    // the same limits (40 digits, scale up to 10^6). Past either limit the
    // refusal names it, instead of "Cannot read the number".
    // A trailing-zero regex backtracks over a long run of zeros that ends in
    // another digit, so walk back from the end (linear in the fraction).
    let end = frac.length;
    while (end > 0 && frac[end - 1] === "0") end -= 1;
    const fracSig = frac.slice(0, end);
    const digitsSig = `${whole}${fracSig}`.replace(/^0+(?=\d)/, "") || "0";
    if (!fracSig) {
      if (digitsSig === "0" && sign < 0) return negativeZero();
      return digitsToInteger(sign, digitsSig);
    }
    if (digitsSig.length > 40) throw new EmlError("That integer is too long to build from 1.");
    if (fracSig.length > 1_000_000) throw new EmlError("That exponent is too large to build.");
    const magnitude = tDiv(digitsToInteger(1, digitsSig), pow10(fracSig.length));
    const signed = sign < 0 ? tNeg(magnitude) : magnitude;
    // Within 40 places, the same construction as a short decimal. A trailing zero
    // must not add a decade the shorter spelling does not have.
    if (fracSig.length <= 40) {
      return noteExactDecimal(signed, { n: BigInt(sign) * BigInt(digitsSig), s: fracSig.length });
    }
    noteDecade(signed, digitsSig.length - 1 - fracSig.length);
    if (fracSig.length <= DECIMAL_SCALE_MAX) {
      noteExactDecimal(signed, { n: BigInt(sign) * BigInt(digitsSig), s: fracSig.length });
    }
    const numeric = Number(trimmed);
    if (!Number.isFinite(numeric) || numeric === 0) return signed;
    return tagFloat(signed, { re: numeric, im: 0 });
  }
  throw new EmlError(`Cannot read the number ${text}.`);
}

export const unaryBuilders: Record<string, (t: Node) => Node> = {
  exp: tExp,
  ln: tLn,
  inv: tInv,
  half: tHalfOf,
  minus: tNeg,
  sqr: tSqr,
  sqrt: tSqrt,
  sigma: tSigmoid,
  sin: tSin,
  cos: tCos,
  tan: tTan,
  arcsin: tArcsin,
  arccos: tArccos,
  arctan: tArctan,
  sinh: tSinh,
  cosh: tCosh,
  tanh: tTanh,
  arsinh: tArsinh,
  arcosh: tArcosh,
  artanh: tArtanh,
};

export const binaryBuilders: Record<string, (a: Node, b: Node) => Node> = {
  add: userAdd,
  sub: userSub,
  mul: tMul,
  div: tDiv,
  pow: tPow,
  log: tLogBase,
  avg: tAvg,
  hypot: tHypot,
};

const constantBuilders: Record<string, () => Node> = {
  "1": () => ONE,
  e: tE,
  "0": tZero,
  "-1": tMinusOne,
  "2": tTwo,
  "1/2": tHalf,
  "2/3": tTwoThirds,
  "sqrt(2)": tSqrt2,
  i: tI,
  pi: tPi,
};

const unaryCache = new Map<string, Node>();
const binaryCache = new Map<string, Node>();

export function constantNode(name: string): Node {
  const build = constantBuilders[name];
  if (!build) throw new Error(`Unknown constant ${name}.`);
  return isolateCircuit(build);
}

export function unaryNode(name: string): Node {
  const hit = unaryCache.get(name);
  if (hit) return hit;
  return isolateCircuit(() => {
    const build = unaryBuilders[name];
    if (!build) throw new Error(`Unknown function ${name}.`);
    const node = build(X);
    unaryCache.set(name, node);
    return node;
  });
}

export function binaryNode(name: string): Node {
  const hit = binaryCache.get(name);
  if (hit) return hit;
  return isolateCircuit(() => {
    const build = binaryBuilders[name];
    if (!build) throw new Error(`Unknown operation ${name}.`);
    const node = build(X, Y);
    binaryCache.set(name, node);
    return node;
  });
}

/** Build a unary program on a concrete argument. */
export function applyUnaryNode(name: string, arg: Node): Node {
  const build = unaryBuilders[name];
  if (!build) throw new Error(`Unknown function ${name}.`);
  return isolateCircuit(() => build(arg));
}

/** Build a binary program on concrete arguments. */
export function applyBinaryNode(name: string, a: Node, b: Node): Node {
  const build = binaryBuilders[name];
  if (!build) throw new Error(`Unknown operation ${name}.`);
  return isolateCircuit(() => build(a, b));
}

export const CONSTANT_KEYS: { id: string; label: string }[] = [
  { id: "e", label: "e" },
  { id: "pi", label: "π" },
  { id: "i", label: "i" },
  { id: "0", label: "0" },
  { id: "-1", label: "−1" },
  { id: "2", label: "2" },
  { id: "1/2", label: "½" },
  { id: "sqrt(2)", label: "√2" },
];

export const UNARY_KEYS: { id: string; label: string }[] = [
  { id: "exp", label: "exp" },
  { id: "ln", label: "ln" },
  { id: "sqrt", label: "√" },
  { id: "sqr", label: "x²" },
  { id: "inv", label: "1/x" },
  { id: "minus", label: "±" },
  { id: "sin", label: "sin" },
  { id: "cos", label: "cos" },
  { id: "tan", label: "tan" },
  { id: "arcsin", label: "asin" },
  { id: "arccos", label: "acos" },
  { id: "arctan", label: "atan" },
  { id: "sinh", label: "sinh" },
  { id: "cosh", label: "cosh" },
  { id: "tanh", label: "tanh" },
  { id: "arsinh", label: "asinh" },
  { id: "sigma", label: "σ" },
];

export const BINARY_KEYS: { id: string; label: string; hint: string }[] = [
  { id: "add", label: "+", hint: "x + y" },
  { id: "sub", label: "−", hint: "x − y" },
  { id: "mul", label: "×", hint: "x × y" },
  { id: "div", label: "÷", hint: "x ÷ y" },
  { id: "pow", label: "xʸ", hint: "x^y" },
  { id: "log", label: "logₓy", hint: "log base x of y" },
  { id: "avg", label: "avg", hint: "(x + y) / 2" },
  { id: "hypot", label: "hypot", hint: "√(x² + y²)" },
];

/**
 * A named variable. The number stays in the caller's environment, so a chained
 * stack of programs is still a 1-and-EML circuit and not a stored float.
 */
export function bindInput(_value: C, label: string): Node {
  return V(label);
}

/** A number, or the name pi, e, or i, as a stack terminal. */
export function scalarNode(text: string): Node {
  const key = text.trim().toLowerCase().replace(/π/g, "pi");
  if (key === "pi" || key === "e" || key === "i") return constantNode(key);
  if (key === "inf" || key === "infinity" || key === "+inf" || key === "+infinity") return literalNode("inf");
  if (key === "-inf" || key === "-infinity") return literalNode("-inf");
  if (!text.trim()) throw new EmlError("Enter a number, pi, e, i, or inf.");
  try {
    return literalNode(text.trim());
  } catch {
    throw new EmlError(`“${text.trim()}” is not a number.`);
  }
}
