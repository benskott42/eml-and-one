/**
 * The ball engine's exact report (docs/design/ball-engine.md §4).
 *
 * One adaptive loop: enclose at 120 digits, double to 240 and 480, and stop as
 * soon as every part is decided (a part that contains 0 is held one doubling, to 240). A part is decided when
 *   - every candidate holds the same exact point there (an exact 0, ±∞, or a
 *     leaf or marked integer that no rounding touched), or
 *   - the union of the candidates' intervals excludes 0 and both of its ends
 *     print the same text (rounding is monotone, so every point between does),
 *   - or, from 240 digits on, the interval contains 0: then the claim is the
 *     absolute bound |part| < 10^(−N), shown as "0 to N digits", never an exact 0.
 * Anything else is refused. There are no snaps, scrubs, gap retries or re-reads,
 * and nothing turns a ball near 0 or near an integer into that point.
 */
import Decimal from "decimal.js";
import { LEAD_SHORTCUT, engineEnclose, type BallCompOut, type BallOut, type BallValue } from "./ball-engine";
import type { ExactReport } from "./exact";
import { besideSumOf, dependsOnUnverified, isExactUnsure, isMarkedExactInt, isSeriesShortcut, isUnverified, seriesErrorExp, seriesShortcutText } from "./facts";
import { EmlLimitError, SINGULAR_LN0, SINGULAR_NONFINITE, type EvalBudget, type Node } from "./node";

export const BALL_LADDER = [120, 240, 480] as const;
const DEFAULT_DEADLINE_MS = 15_000;
/** The precision from which a part that contains 0 is reported as a bound. */
const BOUND_PRECISION = 240;

/** A circuit the builder replaced by something that is not its value. The ball has no remainder for it. */
export function structuralRefusal(root: Node): string | null {
  if (dependsOnUnverified(root)) return "unverified";
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  while (stack.length) {
    const n = stack.pop() as Node;
    if (seen.has(n)) continue;
    seen.add(n);
    if (isMarkedExactInt(n)) continue;
    // A shortcut whose remainder the ball can bound is widened by it (ball-engine.ts remainderOf).
    if (isSeriesShortcut(n) && seriesErrorExp(n) === undefined && seriesShortcutText(n) !== LEAD_SHORTCUT) return "series-shortcut";
    if (isUnverified(n)) return "unverified";
    if (isExactUnsure(n)) return "exact-unsure";
    if (n.type === "eml") {
      const beside = besideSumOf(n);
      if (beside) stack.push(beside.huge, beside.other);
      else stack.push(n.a, n.b);
    }
  }
  return null;
}

type Part =
  | { kind: "exact"; v: Decimal }
  | { kind: "digits"; text: string; mid: Decimal; digits: number }
  | { kind: "bound"; n: number }
  | { kind: "loose" };

const X = Decimal.clone({ precision: 600, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });

function plain(abs: Decimal, places: number): string {
  return abs.toFixed(places, Decimal.ROUND_HALF_UP).replace(/(\.\d*?)0+$/, "$1").replace(/\.$/, "");
}

/** The screen's rounding of a nonzero finite magnitude: twelve places, or thirteen significant digits. */
function magText(abs: Decimal): string {
  if (abs.lt("1e16") && abs.gte("1e-6")) return plain(abs, 12);
  return abs.toExponential(12, Decimal.ROUND_HALF_UP).replace(/\.?0+e/, "e").replace("e+", "×10^").replace("e-", "×10^−");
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
  const Lo = X.clone({ rounding: Decimal.ROUND_FLOOR });
  const Hi = X.clone({ rounding: Decimal.ROUND_CEIL });
  let lo: Decimal | null = null;
  let hi: Decimal | null = null;
  for (const c of comps) {
    const l = new Lo(c.v).sub(new Lo(c.r));
    const h = new Hi(c.v).add(new Hi(c.r));
    if (!lo || l.lt(lo)) lo = l;
    if (!hi || h.gt(hi)) hi = h;
  }
  if (!lo || !hi) return { kind: "loose" };
  if (lo.gt(0) || hi.lt(0)) {
    const neg = hi.lt(0);
    const a = neg ? hi.abs() : lo;
    const b = neg ? lo.abs() : hi;
    let text = magText(a);
    if (text !== magText(b)) return { kind: "loose" };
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
    const digits = half.isZero() ? P : Math.max(0, Math.floor(mid.abs().div(half).log(10).toNumber()));
    return { kind: "digits", text: (neg ? "−" : "") + text, mid: mid.toSignificantDigits(40), digits: Math.min(P, digits) };
  }
  const top = Decimal.max(lo.abs(), hi.abs());
  // |part| ≤ top < 10^(e+1), read from the exponent. A float log10 of 1.0…01×10^(−100)
  // rounds to −100 and would claim |part| < 10^(−100), which is false.
  const n = top.isZero() ? P : -top.e - 1;
  return { kind: "bound", n };
}

function refused(ln0: boolean, reason: string): ExactReport {
  return { value: { re: new Decimal(NaN), im: new Decimal(NaN) }, singular: null, touchedLn0: ln0, unverified: true, engine: "ball", text: "—", ballReason: reason };
}

/** ExactReport from balls alone. Same shape as exactReport; `text` is the display, `zeroBound` the labelled parts. */
export function ballExactReport(root: Node, env: Record<string, BallValue> = {}, budget: EvalBudget = {}): ExactReport {
  const structural = structuralRefusal(root);
  if (structural) return refused(false, `structural:${structural}`);
  const deadline = budget.deadline ?? performance.now() + DEFAULT_DEADLINE_MS;
  let ln0 = false;
  let reason = "undecided";
  // Two sound enclosures of the same circuit: with the operation words applied directly
  // (ball-engine.ts OP_WORDS), then the plain gate walk, whose keys some exact cancellations
  // need. Each certificate is proved on its own, so the first one that decides is printed.
  for (const words of [true, false]) {
    for (let step = 0; step < BALL_LADDER.length; step += 1) {
      const P = BALL_LADDER[step] as number;
      const enc = engineEnclose(root, env, P, { maxNodes: budget.maxNodes, deadline, words });
      if (!enc.ok) {
        reason = enc.reason;
        if (enc.reason.startsWith("structural") || enc.reason === "maxNodes" || enc.reason === "missingVar") break;
        continue;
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
      return ballSingular({ ...decided, touchedLn0: ln0 });
    }
  }
  if (performance.now() > deadline) throw new EmlLimitError("Exact evaluation timed out.");
  return refused(ln0, reason);
}

function decide(balls: BallOut[], P: number, atCap: boolean): Omit<ExactReport, "touchedLn0"> | "more" | "refuse" {
  const re = decidePart(balls.map((b) => b.re), P);
  const im = decidePart(balls.map((b) => b.im), P);
  if (re.kind === "loose" || im.kind === "loose") return atCap ? "refuse" : "more";
  // A labelled bound is a decision (design §4). One doubling first, so a tiny part that a
  // 120-digit radius still covers (((1+10^(−130))−1)+i/2) shows its digits instead.
  if ((re.kind === "bound" || im.kind === "bound") && P < BOUND_PRECISION) return "more";
  // A bound that proves nothing small is not a decision.
  if ((re.kind === "bound" && re.n < 1) || (im.kind === "bound" && im.n < 1)) return "refuse";
  const val = (p: Part): Decimal => (p.kind === "exact" ? p.v : p.kind === "digits" ? new Decimal(p.mid) : new Decimal(0));
  const value = { re: val(re), im: val(im) };
  const infinite = !value.re.isFinite() || !value.im.isFinite();
  const zeroBound: { re?: number; im?: number } = {};
  if (re.kind === "bound") zeroBound.re = re.n;
  if (im.kind === "bound") zeroBound.im = im.n;
  const digits = Math.min(re.kind === "digits" ? re.digits : P, im.kind === "digits" ? im.digits : P);
  return {
    value,
    singular: infinite ? SINGULAR_NONFINITE : null,
    engine: "ball",
    text: textOf(re, im),
    digits,
    ...(zeroBound.re !== undefined || zeroBound.im !== undefined ? { zeroBound } : {}),
  };
}

function partText(p: Part): string | null {
  if (p.kind === "exact") return exactText(p.v);
  if (p.kind === "digits") return p.text;
  return null;
}

function textOf(re: Part, im: Part): string {
  const r = partText(re);
  const i = partText(im);
  const isZeroText = (t: string | null) => t === null || t === "0" || t === "−0";
  // A part that is only a bound never prints as a bare 0.
  if ((r === null && isZeroText(i)) || (i === null && isZeroText(r))) {
    const n = Math.min(re.kind === "bound" ? re.n : Infinity, im.kind === "bound" ? im.n : Infinity);
    return `0 to ${n} digits`;
  }
  if (isZeroText(i)) return r === null ? "0" : r === "−0" && i === "0" ? "−0" : r;
  const imag = (t: string) => {
    const neg = t.startsWith("−");
    const body = neg ? t.slice(1) : t;
    return { neg, body: body === "1" ? "i" : body === "∞" ? "∞i" : `${body}i` };
  };
  const ii = imag(i as string);
  if (isZeroText(r)) return `${ii.neg ? "−" : ""}${ii.body}`;
  return `${r}${ii.neg ? " − " : " + "}${ii.body}`;
}

/** The singular text for an infinite result that passed through ln 0. */
export function ballSingular(report: ExactReport): ExactReport {
  if (report.singular === SINGULAR_NONFINITE && report.touchedLn0) return { ...report, singular: SINGULAR_LN0 };
  return report;
}
