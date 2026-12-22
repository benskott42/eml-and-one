/**
 * The ball engine's exact report (docs/design/ball-engine.md §4).
 *
 * One adaptive loop: enclose at 120 digits, double to 240 and 480, and stop as
 * soon as every part is decided (a part that contains 0 is held one doubling, to 240; a bound
 * accepted there is tried again at 480, see climbBound). A part is decided when
 *   - every candidate holds the same exact point there (an exact 0, ±∞, or a
 *     leaf or marked integer that no rounding touched), or
 *   - the union of the candidates' intervals excludes 0 and both of its ends
 *     print the same text (rounding is monotone, so every point between does),
 *   - or, from 240 digits on, the interval contains 0: then the claim is the
 *     absolute bound |part| < 10^(−N), shown as "|Re| < 10^−N" or "|Im| < 10^−N", never an exact 0.
 * Anything else is refused. There are no snaps, scrubs, gap retries or re-reads,
 * and nothing turns a ball near 0 or near an integer into that point. A bound part that the
 * circuit proves is exactly 0 (zero-part.ts, a proof that reads no digits near 0) prints as 0.
 */
import Decimal from "decimal.js";
import { LEAD_SHORTCUT, engineEnclose, type BallCompOut, type BallEncloseResult, type BallOut, type BallValue } from "./ball-engine";
import { formatExact } from "./exact-format";
import { registerFormatExact, type ExactReport } from "./report";
import { partsText, zeroBoundOf, type ExactPart, type ExactParts } from "./exact-parts";
import { besideSumOf, cutImagOf, decadeOf, dependsOnUnverified, invMeaningsOf, isExactUnsure, isMarkedExactInt, isSeriesShortcut, isUnverified, meaningsOf, provenInteger, seriesErrorExp, seriesMeaningsOf, seriesShortcutText, terminalZeroSign } from "./facts";
import { EmlLimitError, SINGULAR_LN0, SINGULAR_NONFINITE, freshInput, type EvalBudget, type Node } from "./node";
import { cancellationRewrite, tailCertificate } from "./tail-proof";

registerFormatExact(formatExact);

export const BALL_LADDER = [120, 240, 480] as const;
const DEFAULT_DEADLINE_MS = 15_000;
/** The precision from which a part that contains 0 is reported as a bound. */
const BOUND_PRECISION = 240;
/**
 * The most time the climb past an accepted bound may take. The row already has an answer,
 * so it does not get the rest of the evaluation's budget.
 */
const CLIMB_MS = 2_000;

/** A circuit the builder replaced by something that is not its value. The ball has no remainder for it. */
export function structuralRefusal(root: Node): string | null {
  return scanCircuit(root).refusal;
}

type Scan = {
  refusal: string | null;
  /** The node facts the walk reads (marked integers, beside-sums, series remainders), as text: part of the cache key. */
  facts: string;
  /** The precision a known decade asks for (design §2, `decades`): a hint, not a certificate. */
  need: number;
};

function scanCircuit(root: Node): Scan {
  if (dependsOnUnverified(root)) return { refusal: "unverified", facts: "", need: 0 };
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  const facts: string[] = [];
  let need = 0;
  const no = (refusal: string): Scan => ({ refusal, facts: "", need });
  while (stack.length) {
    const n = stack.pop() as Node;
    if (seen.has(n)) continue;
    seen.add(n);
    const decade = decadeOf(n);
    // Today's walk's rule: a known 10^(−k) past the first pass's reach asks for k + 48 digits.
    if (decade !== undefined && decade < -(BALL_LADDER[0] - 24)) need = Math.max(need, -decade + 48);
    const errExp = seriesErrorExp(n);
    const note = seriesShortcutText(n);
    if (errExp !== undefined || note !== undefined) facts.push(`S${n.id}:${errExp ?? ""}:${note ?? ""}`);
    if (isMarkedExactInt(n)) {
      facts.push(`M${n.id}:${provenInteger(n)}`);
      continue;
    }
    // A shortcut whose remainder the ball can bound is widened by it (ball-engine.ts remainderOf).
    // A shortcut that recorded f(arg) is the hull of its circuit and f's Taylor enclosure (ball-series.ts).
    const meanings = seriesMeaningsOf(n);
    for (const m of meanings) {
      facts.push(`F${n.id}:${m.fn}:${m.side ?? ""}:${m.arg.id}:${m.exclusive ? 1 : 0}`);
      if (m.arg !== n) stack.push(m.arg);
    }
    for (const m of invMeaningsOf(n)) {
      facts.push(`V${n.id}:${m.fn}:${m.arg.id}`);
      if (m.arg !== n) stack.push(m.arg);
    }
    if (isSeriesShortcut(n) && meanings.length === 0 && errExp === undefined && note !== LEAD_SHORTCUT) return no("series-shortcut");
    if (isUnverified(n)) return no("unverified");
    if (isExactUnsure(n)) return no("exact-unsure");
    if (n.type === "eml") {
      const beside = besideSumOf(n);
      if (beside) {
        facts.push(`B${n.id}:${beside.op}:${beside.huge.id}:${beside.other.id}`);
        stack.push(beside.huge, beside.other);
      } else {
        for (const m of meaningsOf(n)) {
          facts.push(`N${n.id}:${m.fn}:${m.arg.id}:${m.y?.id ?? ""}`);
          if (m.arg !== n) stack.push(m.arg);
          if (m.y && m.y !== n) stack.push(m.y);
        }
        stack.push(n.a, n.b);
      }
    }
  }
  return { refusal: null, facts: facts.sort().join(";"), need };
}

/**
 * The ball cache (design §5): an enclosure by root, precision, enclosure kind (operation
 * words or the plain gate walk), variable bindings, the node facts the walk reads, and the
 * node budget. The walk is a function of exactly these (node ids name its D and W atoms,
 * and they belong to the root's own nodes), so a hit is the ball the walk would build.
 * A timeout is thrown, never stored.
 */
const CACHE_PER_ROOT = 16;
const encCache = new WeakMap<Node, Map<string, BallEncloseResult>>();

/** Drop one root's enclosure cache so the next read walks the facts again. The strip harness calls this. */
export function dropEnclosureCache(root: Node): void {
  encCache.delete(root);
}

function envKey(env: Record<string, BallValue>): string {
  const part = (v: Decimal | number) => (typeof v === "number" ? (Object.is(v, -0) ? "-0" : String(v)) : (v.isNeg() ? "-" : "+") + v.abs().toString());
  return Object.keys(env)
    .sort()
    .map((k) => `${k}=${part((env[k] as BallValue).re)},${part((env[k] as BallValue).im)}`)
    .join(";");
}

function cachedEnclose(root: Node, env: Record<string, BallValue>, envText: string, facts: string, P: number, budget: { maxNodes?: number; deadline: number; words: boolean; signed?: boolean; cut?: boolean }): BallEncloseResult {
  const key = `${P}|${budget.words ? "w" : "g"}|${budget.signed ? "z" : ""}|${budget.cut ? "c" : ""}|${budget.maxNodes ?? ""}|${envText}|${facts}`;
  let byKey = encCache.get(root);
  const hit = byKey?.get(key);
  if (hit) return hit;
  const enc = engineEnclose(root, env, P, budget);
  if (!byKey) {
    byKey = new Map();
    encCache.set(root, byKey);
  }
  if (byKey.size >= CACHE_PER_ROOT) byKey.clear();
  byKey.set(key, enc);
  return enc;
}

type Part =
  | { kind: "exact"; v: Decimal }
  | { kind: "digits"; text: string; mid: Decimal; digits: number }
  | { kind: "bound"; n: number }
  | { kind: "loose" };

const X = Decimal.clone({ precision: 600, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
const X_LO = X.clone({ rounding: Decimal.ROUND_FLOOR });
const X_HI = X.clone({ rounding: Decimal.ROUND_CEIL });
const D30 = Decimal.clone({ precision: 30, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });

function isExactPow10(q: Decimal): boolean {
  const d = (q as unknown as { d: number[] }).d;
  if (!d || d.length !== 1) return false;
  const v = d[0]!;
  return v === 1 || v === 10 || v === 100 || v === 1_000 || v === 10_000 || v === 100_000 || v === 1_000_000;
}

/** Identical to Math.floor(q.log(10).toNumber()) for finite q > 0, without 600-digit log10. */
function fastLog10Floor(q: Decimal): number {
  if (q.isFinite() && q.gt(0)) {
    if (isExactPow10(q)) return q.e;
    const approx = new D30(q).log(10).toNumber();
    if (Number.isFinite(approx) && Math.abs(approx - Math.round(approx)) > 1e-12) {
      return Math.floor(approx);
    }
  }
  return Math.floor(q.log(10).toNumber());
}

function plain(abs: Decimal, places: number): string {
  return abs.toFixed(places, Decimal.ROUND_HALF_UP).replace(/(\.\d*?)0+$/, "$1").replace(/\.$/, "");
}

/** Thirteen significant digits, the screen's scientific form. */
function scientific(abs: Decimal): string {
  return abs.toExponential(12, Decimal.ROUND_HALF_UP).replace(/\.?0+e/, "e").replace("e+", "×10^").replace("e-", "×10^−");
}

/** The screen's rounding of a nonzero finite magnitude: twelve places, or thirteen significant digits. */
function magText(abs: Decimal): string {
  if (abs.lt("1e16") && abs.gte("1e-6")) return plain(abs, 12);
  return scientific(abs);
}

function exactText(v: Decimal): string {
  if (!v.isFinite()) return v.isNeg() ? "−∞" : "∞";
  if (v.isZero()) return v.isNeg() ? "−0" : "0";
  const sign = v.isNeg() ? "−" : "";
  if (v.isInt()) return sign + new X(v).abs().toFixed(0);
  return sign + magText(v.abs());
}

function decidePart(comps: BallCompOut[], P: number): Part {
  const first = comps[0] as BallCompOut;
  if (comps.every((c) => c.exact && c.v.eq(first.v) && c.v.isNeg() === first.v.isNeg() && !c.v.isNaN())) {
    return { kind: "exact", v: first.v };
  }
  // Every candidate an exact 0, with signs that differ (a word Lean proves only up to the sign
  // of a zero): the part is the number 0. Its sign is not claimed.
  if (comps.every((c) => c.exact && c.v.isZero())) return { kind: "exact", v: new Decimal(0) };
  if (comps.some((c) => c.v.isNaN() || !c.v.isFinite() || !c.r.isFinite())) return { kind: "loose" };
  let lo: Decimal | null = null;
  let hi: Decimal | null = null;
  for (const c of comps) {
    const l = new X_LO(c.v).sub(new X_LO(c.r));
    const h = new X_HI(c.v).add(new X_HI(c.r));
    if (!lo || l.lt(lo)) lo = l;
    if (!hi || h.gt(hi)) hi = h;
  }
  if (!lo || !hi) return { kind: "loose" };
  if (lo.gt(0) || hi.lt(0)) {
    const neg = hi.lt(0);
    const a = neg ? hi.abs() : lo;
    const b = neg ? lo.abs() : hi;
    let text = magText(a);
    if (text !== magText(b)) {
      // Fixed point stops at 10^16 and scientific form starts there. A radius
      // around exactly ±10^16 prints one end each way even when both ends are
      // the same thirteen significant digits (1×10^16).
      const sa = scientific(a);
      const sb = scientific(b);
      if (sa !== sb) return { kind: "loose" };
      text = sa;
    }
    // Twelve places can hide a tail the ball proves (1 − 10^(−72) would print as 1). Show the
    // digits that tell it apart, by the screen's rule: a text much rounder than the value.
    if (!text.includes("×")) {
      const shown = new X(text);
      const places = (text.split(".")[1] ?? "").length;
      const gap = shown.lt(a) ? new X(a).sub(shown) : shown.gt(b) ? shown.sub(b) : null;
      if (gap && !gap.isZero() && ((gap.e < -14 && places <= 9) || (gap.e < -17 && places <= 11) || (shown.isInt() && gap.e < -9))) {
        for (let k = 13; k <= P - 8; k += 1) {
          const ta = plain(a, k);
          if (ta !== plain(b, k)) break;
          if (ta !== text) {
            text = ta;
            break;
          }
        }
      }
    }
    const mid = new X(lo).add(hi).div(2);
    const half = new X(hi).sub(lo).div(2);
    const digits = half.isZero() ? P : Math.max(0, fastLog10Floor(mid.abs().div(half)));
    return { kind: "digits", text: (neg ? "−" : "") + text, mid: mid.toSignificantDigits(40), digits: Math.min(P, digits) };
  }
  const top = Decimal.max(lo.abs(), hi.abs());
  // |part| ≤ top < 10^(e+1), read from the exponent. A float log10 of 1.0…01×10^(−100)
  // rounds to −100 and would claim |part| < 10^(−100), which is false.
  const n = top.isZero() ? P : -top.e - 1;
  return { kind: "bound", n };
}

const PI_40 = Decimal.clone({ precision: 40 }).acos(-1);
const UP_40 = Decimal.clone({ precision: 40, rounding: Decimal.ROUND_UP, minE: -9e15, maxE: 9e15 });

/** A finite candidate whose whole imaginary interval is within 10^(−6) of +π or of −π. */
function onPiBank({ re, im }: BallOut): boolean {
  if (!re.v.isFinite() || !im.v.isFinite() || !im.r.isFinite()) return false;
  return new UP_40(im.v).abs().sub(PI_40).abs().add(im.r).lt("1e-6");
}

function refused(ln0: boolean, reason: string): ExactReport {
  return { value: { re: new Decimal(NaN), im: new Decimal(NaN) }, singular: null, touchedLn0: ln0, unverified: true, engine: "ball", text: "—", ballReason: reason };
}

/**
 * Enclosure failures that do not depend on working precision (exact infinity arithmetic,
 * Decimal's ±9e15 exponent range, or circuit-structure limits), so climbing 120 → 240 → 480
 * on the same enclosure mode cannot recover.
 */
function isPermanentFailure(reason: string): boolean {
  return (
    reason.startsWith("structural") ||
    reason === "maxNodes" ||
    reason === "missingVar" ||
    reason === "indeterminate" ||
    reason === "nonfinite" ||
    reason === "overflow" ||
    reason === "minmax"
  );
}

/**
 * ExactReport from balls alone. Same shape as exactReport; `text` is the display, `parts`
 * the per-part decision (lib/eml/exact-parts.ts), `zeroBound` the labelled parts. At a
 * bound part `value` holds 0 only as a placeholder: the claim is the bound, not that 0.
 */
export function ballExactReport(root: Node, env: Record<string, BallValue> = {}, budget: EvalBudget = {}): ExactReport {
  return ballExactReportInner(root, env, budget, true);
}

function ballExactReportInner(root: Node, env: Record<string, BallValue>, budget: EvalBudget, rewrite: boolean): ExactReport {
  // A refused zero product whose sign is certain (library.ts terminalZero), read as the
  // root itself: 0·10^400 is +0. Anything built on it stays refused.
  const zeroSign = terminalZeroSign(root);
  if (zeroSign !== null) return ballExactReport(freshInput({ re: zeroSign === 1 ? 0 : -0, im: cutImagOf(root) === -1 ? -0 : 0 }, zeroSign === 1 ? "0" : "-0"), env, budget);
  // Exponential tails past Decimal's exponent range. Tried before the structural
  // exact-unsure mark, which otherwise refuses 1 − tanh(10^100) rather than print 0.
  const tail = tailCertificate(root, env, budget);
  if (tail) return tail;
  const scan = scanCircuit(root);
  if (scan.refusal) return finishReport(root, refused(false, `structural:${scan.refusal}`), env, budget, rewrite);
  const deadline = budget.deadline ?? performance.now() + DEFAULT_DEADLINE_MS;
  const envText = envKey(env);
  // A known decade starts each loop at the first rung that reaches it (the cap at most),
  // so 10^(−400) does not pay for 120 and 240 first.
  let first = BALL_LADDER.findIndex((p) => p >= scan.need);
  if (first < 0) first = BALL_LADDER.length - 1;
  let ln0 = false;
  let reason = "undecided";
  // abs of a non-real value refused the modulus. The gate walk of that word is ±z,
  // so it is not a second opinion and must not be printed.
  let absBlocked = false;
  // A word walk of a circuit that holds an abs word failed. Its gate walk is ±z,
  // so that walk is not a second opinion. A later precision of the word walk still runs.
  let absGate = false;
  // The branch-cut note (the point report's nearCut): a finite result whose imaginary part
  // is within 10^(−6) of ±π and came from ln on the negative real axis. It is read after
  // the decision, by a separate gate walk, so it changes no value and no certificate.
  // A walk that fails or runs out of time leaves the note off.
  const nearCut = (balls: BallOut[], P: number): boolean => {
    if (!balls.every(onPiBank)) return false;
    try {
      const trace = cachedEnclose(root, env, envText, scan.facts, P, { maxNodes: budget.maxNodes, deadline, words: false, cut: true });
      return trace.ok && trace.cutIm === true;
    } catch (err) {
      if (err instanceof EmlLimitError) return false;
      throw err;
    }
  };
  // Two sound enclosures of the same circuit: with the operation words applied directly
  // (ball-engine.ts OP_WORDS), then the plain gate walk, whose keys some exact cancellations
  // need. Each certificate is proved on its own, so the first one that decides is printed.
  // zero-sign means a sign reader used a zero the word does not sign. The gate walk
  // rebuilds that zero as +0 and would certify the other sign or the upper bank, so it is not a second opinion.
  // zero-unknown means the word walk found an exact 0 whose sign no path proves. A
  // later walk may still show a part is not 0, but its own exact 0 is no better signed:
  // the gate walk keeps whichever sign its last gate made. So after it, an all-zero
  // result refuses.
  // infinite-product means a product met an infinity no limit rule decides. The gates keep
  // only its real direction ((x/0)·1 at x = i printed ∞ for ∞i), so they are not one either.
  // minmax means an operand is off the real axis. The same gates are the principal
  // square root of the real formula, and they would certify a complex value.
  let signBlocked = false;
  // The word walk failed outright (not merely undecided), so the gates stand alone.
  let wordWalkFailed = false;
  let zeroUnknown = false;
  let minmaxBlocked = false;
  let signedCouldDiffer = false;
  const unsignedZero = (balls: BallOut[]): boolean =>
    zeroUnknown && balls.length > 0 && balls.every((b) => b.re.exact && b.re.v.isZero() && b.im.exact && b.im.v.isZero());
  for (const words of [true, false]) {
    if (absBlocked || signBlocked || minmaxBlocked || (!words && absGate)) break;
    for (let step = first; step < BALL_LADDER.length; step += 1) {
      const P = BALL_LADDER[step] as number;
      const enc = cachedEnclose(root, env, envText, scan.facts, P, { maxNodes: budget.maxNodes, deadline, words });
      if (words && enc.signedDiff !== false) signedCouldDiffer = true;
      if (!enc.ok) {
        reason = enc.reason;
        if (words) wordWalkFailed = true;
        if (enc.reason === "abs") absBlocked = true;
        if (enc.reason === "abs-gate") absGate = true;
        // inf-sign: a real ±∞ times a ball the word cannot sign. The gates rebuild that
        // product and may keep the wrong sign, so they are not a second opinion either.
        if (enc.reason === "zero-sign" || enc.reason === "inf-sign" || enc.reason === "infinite-product") signBlocked = true;
        if (enc.reason === "minmax") minmaxBlocked = true;
        if (absBlocked || signBlocked || minmaxBlocked) break;
        if (enc.reason === "zero-unknown") zeroUnknown = true;
        if (isPermanentFailure(enc.reason)) break;
        continue;
      }
      if (unsignedZero(enc.balls)) {
        reason = "zero-unknown";
        break;
      }
      // The gates alone rebuild an infinity from its real direction: ln of ∞ + πi, then exp,
      // drops the πi (ln(ln(0)) + 0.2 loaded fresh printed ∞ for ∞ + πi). With no word walk
      // to agree, an infinite part from them is not a value.
      if (!words && wordWalkFailed && enc.balls.some((b) => !b.re.v.isFinite() || !b.im.v.isFinite())) {
        reason = "inf-sign";
        signBlocked = true;
        break;
      }
      ln0 = ln0 || enc.ln0;
      const decided = decide(enc.balls, P, P === BALL_LADDER[BALL_LADDER.length - 1]);
      if (decided === "more") {
        reason = "loose";
        continue;
      }
      if (decided === "refuse") {
        reason = "undecided";
        break;
      }
      return finishReport(root, applyImagStamp(root, ballSingular(provedZeros(climbBound({ ...decided, touchedLn0: ln0, ...(nearCut(enc.balls, P) ? { nearCut: true } : {}) }, P, root, env, envText, scan.facts, { maxNodes: budget.maxNodes, deadline, words }), enc.zero))), env, budget, rewrite);
    }
  }
  // The ordinary word walk sends an exact −0 to the gates, and a word whose
  // operands already have several candidates does too. Those gates log −0 and
  // overflow, or stop at the branch cap, so the row refuses. This third enclosure
  // is the same words with −0 carried and every candidate paired. It runs only
  // after both normal enclosures refuse, so a row they decide is unchanged.
  if (signedCouldDiffer && !absBlocked && !signBlocked && !minmaxBlocked && !absGate && performance.now() <= deadline) {
    for (let step = first; step < BALL_LADDER.length; step += 1) {
      const P = BALL_LADDER[step] as number;
      const enc = cachedEnclose(root, env, envText, scan.facts, P, { maxNodes: budget.maxNodes, deadline, words: true, signed: true });
      if (!enc.ok) {
        reason = enc.reason;
        if (isPermanentFailure(enc.reason)) break;
        continue;
      }
      if (unsignedZero(enc.balls)) {
        reason = "zero-unknown";
        break;
      }
      ln0 = ln0 || enc.ln0;
      const decided = decide(enc.balls, P, P === BALL_LADDER[BALL_LADDER.length - 1]);
      if (decided === "more") {
        reason = "loose";
        continue;
      }
      if (decided === "refuse") {
        reason = "undecided";
        break;
      }
      return finishReport(root, applyImagStamp(root, ballSingular(provedZeros(climbBound({ ...decided, touchedLn0: ln0, ...(nearCut(enc.balls, P) ? { nearCut: true } : {}) }, P, root, env, envText, scan.facts, { maxNodes: budget.maxNodes, deadline, words: true, signed: true }), enc.zero))), env, budget, rewrite);
    }
  }
  if (performance.now() > deadline) throw new EmlLimitError("Exact evaluation timed out.");
  if (!absBlocked && !signBlocked && !minmaxBlocked && !absGate && !zeroUnknown && WIDE_REASONS.has(reason)) {
    const wide = wideRead(root, env, envText, scan.facts, budget.maxNodes, deadline, ln0);
    if (wide) return finishReport(root, wide, env, budget, rewrite);
  }
  return finishReport(root, refused(ln0, reason), env, budget, rewrite);
}

/** A bound or a refusal may still be a cancellation whose rewritten form the walk certifies. */
function finishReport(root: Node, report: ExactReport, env: Record<string, BallValue>, budget: EvalBudget, rewrite: boolean): ExactReport {
  if (!rewrite) return report;
  if (!report.unverified && !report.zeroBound) return report;
  const next = cancellationRewrite(root, env, budget);
  if (!next || next === root) return report;
  const recovered = ballExactReportInner(next, env, budget, false);
  if (recovered.unverified || recovered.zeroBound) return report;
  return recovered;
}

/**
 * The one rung past the ladder. A row the 480-digit walk could not decide for want of digits
 * ((exp(1200) + 1) − exp(1200) needs 534) is enclosed once more at 960, by the same
 * walks and the same decision rule. A rung past the ladder cannot be reached by the decade
 * hint or the bound climb, so it changes no row the ladder decides. Decimal's logarithm stops
 * near 1,010 digits, so this is also the last rung. A walk that fails, runs out of its own
 * time, or does not decide leaves the row refused.
 * The seven long near-cut rows finish this walk in 2.0–2.4s here and inside
 * 3s on a fast GitHub runner. A runner about 1.8× slower cuts them off at 3s,
 * so the fact-tripwire snapshot counts six more rows uncertified. 12s is that
 * slower walk with room to finish. Rows that cannot decide return without
 * using the whole budget.
 */
const WIDE_PRECISION = 960;
const WIDE_MS = 12_000;
const WIDE_REASONS: ReadonlySet<string> = new Set(["fail", "loose", "undecided"]);

function wideRead(root: Node, env: Record<string, BallValue>, envText: string, facts: string, maxNodes: number | undefined, deadline: number, ln0: boolean): ExactReport | null {
  const until = Math.min(deadline, performance.now() + WIDE_MS);
  for (const words of [true, false]) {
    let enc: BallEncloseResult;
    try {
      enc = cachedEnclose(root, env, envText, facts, WIDE_PRECISION, { maxNodes, deadline: until, words });
    } catch (err) {
      if (err instanceof EmlLimitError) return null;
      if (err instanceof Error && /DecimalError/.test(err.message)) return null;
      throw err;
    }
    if (!enc.ok) {
      if (enc.reason === "abs" || enc.reason === "abs-gate" || enc.reason === "zero-sign" || enc.reason === "inf-sign" || enc.reason === "infinite-product" || enc.reason === "minmax" || enc.reason === "zero-unknown") return null;
      continue;
    }
    const decided = decide(enc.balls, WIDE_PRECISION, true);
    if (typeof decided === "string") continue;
    if (enc.balls.length > 0 && enc.balls.every((b) => b.re.exact && b.re.v.isZero() && b.im.exact && b.im.v.isZero())) return null;
    return applyImagStamp(root, ballSingular(provedZeros({ ...decided, touchedLn0: ln0 || enc.ln0 }, enc.zero)));
  }
  return null;
}

/**
 * A bound part the enclosure proved exactly 0 (zero-part.ts) prints as that 0, so 4i + 0.5i
 * reads 4.5i. Only beside a part that is not 0 and not a bound: a value that is 0 in both
 * parts would claim the sign of a zero, which these proofs do not follow.
 */
function provedZeros(report: ExactReport, zero: { re?: true; im?: true } | undefined): ExactReport {
  const parts = report.parts;
  if (!zero || !parts) return report;
  const nonzero = (p: ExactPart) => p.kind !== "bound" && p.text !== "0" && p.text !== "−0";
  const next: ExactParts = { re: parts.re, im: parts.im };
  if (zero.re && parts.re.kind === "bound" && nonzero(parts.im)) next.re = { kind: "exact", text: "0" };
  if (zero.im && parts.im.kind === "bound" && nonzero(parts.re)) next.im = { kind: "exact", text: "0" };
  if (next.re === parts.re && next.im === parts.im) return report;
  const bounds = zeroBoundOf(next);
  const out: ExactReport = { ...report, parts: next, text: partsText(next) };
  if (bounds) out.zeroBound = bounds;
  else delete out.zeroBound;
  return out;
}

/**
 * A bound accepted below the cap only says the radius there still covered the part:
 * −5−10^(−300)·i shows "|Im| < 10^−237" at 240 and its digits at 480. Enclose once
 * more at the cap, the same way, and print that unless it says less than `held` anywhere.
 * `held` also stands when the cap's walk fails, does not decide, or runs out of time.
 */
function climbBound(held: ExactReport, P: number, root: Node, env: Record<string, BallValue>, envText: string, facts: string, budget: { maxNodes?: number; deadline: number; words: boolean; signed?: boolean }): ExactReport {
  const cap = BALL_LADDER[BALL_LADDER.length - 1] as number;
  if (!held.zeroBound || P >= cap) return held;
  const deadline = Math.min(budget.deadline, performance.now() + CLIMB_MS);
  let enc: BallEncloseResult;
  try {
    enc = cachedEnclose(root, env, envText, facts, cap, { ...budget, deadline });
  } catch (err) {
    if (err instanceof EmlLimitError) return held;
    throw err;
  }
  if (!enc.ok) return held;
  const deeper = decide(enc.balls, cap, true);
  if (typeof deeper === "string" || !keeps(held.parts as ExactParts, deeper.parts as ExactParts)) return held;
  return { ...briefer(held, deeper), touchedLn0: held.touchedLn0 || enc.ln0, ...(held.nearCut ? { nearCut: true } : {}) };
}

/** The most characters a part may grow by on the climb before the shorter one is printed. */
const CLIMB_GROWTH = 40;

/**
 * More precision can turn a part that printed as −5 into −5.000… with hundreds of digits,
 * because it now sees the value is not −5. Such a part keeps what `held` printed, which is
 * still certified; the other part keeps its gain.
 */
function briefer(held: ExactReport, deeper: Omit<ExactReport, "touchedLn0">): Omit<ExactReport, "touchedLn0"> {
  const was = held.parts as ExactParts;
  const now = deeper.parts as ExactParts;
  const grew = (k: "re" | "im") => {
    const a = was[k];
    const b = now[k];
    return a.kind === "digits" && b.kind === "digits" && b.text.length > a.text.length + CLIMB_GROWTH;
  };
  const re = grew("re");
  const im = grew("im");
  if (!re && !im) return deeper;
  const parts: ExactParts = { re: re ? was.re : now.re, im: im ? was.im : now.im };
  const zeroBound = zeroBoundOf(parts);
  return {
    value: { re: re ? held.value.re : deeper.value.re, im: im ? held.value.im : deeper.value.im },
    singular: deeper.singular,
    engine: "ball",
    text: partsText(parts),
    digits: Math.min(held.digits as number, deeper.digits as number),
    parts,
    ...(zeroBound ? { zeroBound } : {}),
  };
}

/** Whether `next` says at least what `held` says, part by part. */
export function keeps(held: ExactParts, next: ExactParts): boolean {
  const part = (a: ExactPart, b: ExactPart): boolean => {
    // A bound is improved by a smaller bound, by digits, or by a point.
    if (a.kind === "bound") return b.kind !== "bound" || b.n >= a.n;
    if (a.kind === "exact") return b.kind === "exact" && b.text === a.text;
    if (b.kind === "bound") return false;
    return b.kind === "exact" || b.text === a.text || mantissa(b.text) > mantissa(a.text);
  };
  return part(held.re, next.re) && part(held.im, next.im);
}

/** The digits a printed part carries before its power of ten. */
function mantissa(text: string): number {
  return (text.split("×")[0] as string).replace(/\D/g, "").length;
}

/**
 * A parser stamp of Im ±0 on a value the ball promoted to +0. The screen of a
 * nonzero real is unchanged (the zero imag is not printed); the part sign is.
 * A nonzero imag (π) is left as it is.
 */
function applyImagStamp(root: Node, report: ExactReport): ExactReport {
  if (report.unverified || !report.parts) return report;
  const sign = cutImagOf(root);
  if (sign !== -1 && sign !== 1) return report;
  const im = report.parts.im;
  if (im.kind !== "exact" || (im.text !== "0" && im.text !== "−0")) return report;
  const want = sign === -1 ? "−0" : "0";
  if (im.text === want) return report;
  const parts: ExactParts = { ...report.parts, im: { kind: "exact", text: want } };
  return { ...report, parts, text: partsText(parts), value: { re: report.value.re, im: new Decimal(sign === -1 ? -0 : 0) } };
}

function decide(balls: BallOut[], P: number, atCap: boolean): Omit<ExactReport, "touchedLn0"> | "more" | "refuse" {
  const re = decidePart(balls.map((b) => b.re), P);
  const im = decidePart(balls.map((b) => b.im), P);
  if (re.kind === "loose" || im.kind === "loose") return atCap ? "refuse" : "more";
  // A zero whose candidates disagree on the sign of the real part (+0 vs −0):
  // printing "0" claims +0, which is false whenever the true value is −0.
  if (re.kind === "exact" && re.v.isZero() && im.kind === "exact" && im.v.isZero()) {
    const negRe = balls.some((b) => b.re.v.isNeg());
    const posRe = balls.some((b) => !b.re.v.isNeg());
    if (negRe && posRe) return atCap ? "refuse" : "more";
  }
  // A labelled bound is a decision (design §4). One doubling first, so a tiny part that a
  // 120-digit radius still covers (((1+10^(−130))−1)+i/2) shows its digits instead.
  if ((re.kind === "bound" || im.kind === "bound") && P < BOUND_PRECISION) return "more";
  // A bound that proves nothing small is not a decision; climb to the cap before refusing.
  if ((re.kind === "bound" && re.n < 1) || (im.kind === "bound" && im.n < 1)) return atCap ? "refuse" : "more";
  const val = (p: Part): Decimal => (p.kind === "exact" ? p.v : p.kind === "digits" ? new Decimal(p.mid) : new Decimal(0));
  const value = { re: val(re), im: val(im) };
  const infinite = !value.re.isFinite() || !value.im.isFinite();
  const parts: ExactParts = { re: wirePart(re), im: wirePart(im) };
  const zeroBound = zeroBoundOf(parts);
  const digits = Math.min(re.kind === "digits" ? re.digits : P, im.kind === "digits" ? im.digits : P);
  return {
    value,
    singular: infinite ? SINGULAR_NONFINITE : null,
    engine: "ball",
    text: partsText(parts),
    digits,
    parts,
    ...(zeroBound ? { zeroBound } : {}),
  };
}

function wirePart(p: Part): ExactPart {
  if (p.kind === "exact") return { kind: "exact", text: exactText(p.v) };
  if (p.kind === "digits") return { kind: "digits", text: p.text };
  if (p.kind === "bound") return { kind: "bound", n: p.n };
  throw new Error("a loose part is not a decision");
}

/** The singular text for an infinite result that passed through ln 0. */
export function ballSingular(report: ExactReport): ExactReport {
  if (report.singular === SINGULAR_NONFINITE && report.touchedLn0) return { ...report, singular: SINGULAR_LN0 };
  return report;
}
