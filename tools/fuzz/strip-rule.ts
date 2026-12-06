/**
 * Certified-value comparison for the permission/hint strip.
 *
 * A row fails only when both readings certify and the values differ.
 * A refusal does not. A weaker certificate does not: a bound that contains the
 * certified point, a looser zero bound, or a shorter digit string that is a
 * prefix of the longer one. A bound that does not contain the point is a
 * different value. A tighter reading of the same digits is not.
 */
import Decimal from "decimal.js";
import type { ExactPart } from "../../lib/eml/exact-parts";
import type { ExactReport } from "../../lib/eml/report";

const X = Decimal.clone({ precision: 80, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });

export type StripVerdict = "same" | "weaker" | "refined" | "refused" | "uncertified" | "different";

export function certified(report: ExactReport | null): boolean {
  return report !== null && report.unverified !== true && report.singular === null && report.parts !== undefined;
}

function norm(text: string): string {
  return text.replaceAll("−", "-");
}

type Sig = { neg: boolean; digits: string; exp: number };

function sigOf(text: string): Sig | "zero" | "negzero" | "inf" | "neginf" | null {
  const t = norm(text);
  if (t === "∞") return "inf";
  if (t === "-∞") return "neginf";
  if (t === "0") return "zero";
  if (t === "-0") return "negzero";
  const sci = /^(-?)(\d+(?:\.\d+)?)×10\^(-?\d+)$/.exec(t);
  const plain = /^(-?)(\d+(?:\.\d+)?)$/.exec(t);
  const hit = sci ?? plain;
  if (!hit) return null;
  const neg = hit[1] === "-";
  const exp10 = sci ? Number(sci[3]) : 0;
  const body = hit[2] ?? "";
  const dec = new X(body).times(new X(10).pow(exp10));
  if (!dec.isFinite() || dec.isZero()) return dec.isZero() ? (neg ? "negzero" : "zero") : null;
  const exp = dec.e;
  const shown = dec.abs().toExponential();
  const digits = (shown.split("e")[0] ?? "").replace(".", "").replace(/0+$/, "");
  if (!digits) return null;
  return { neg, digits, exp };
}

function samePoint(a: string, b: string): boolean {
  if (norm(a) === norm(b)) return true;
  const as = sigOf(a);
  const bs = sigOf(b);
  if (as === null || bs === null || typeof as === "string" || typeof bs === "string") return false;
  return as.neg === bs.neg && as.exp === bs.exp && as.digits === bs.digits;
}

/** True when one digit string is a proper prefix of the other, same sign and exponent. */
function truncated(a: string, b: string): boolean {
  const as = sigOf(a);
  const bs = sigOf(b);
  if (as === null || bs === null || typeof as === "string" || typeof bs === "string") return false;
  if (as.neg !== bs.neg || as.exp !== bs.exp) return false;
  const [shorter, longer] = as.digits.length <= bs.digits.length ? [as.digits, bs.digits] : [bs.digits, as.digits];
  return shorter !== longer && longer.startsWith(shorter);
}

function pointInsideBound(text: string, n: number): boolean {
  const s = sigOf(text);
  if (s === "zero" || s === "negzero") return true;
  if (s === null || typeof s === "string") return false;
  return s.exp < -n;
}

function partVerdict(before: ExactPart, after: ExactPart): "same" | "weaker" | "refined" | "different" {
  if (before.kind === "bound" && after.kind === "bound") {
    if (after.n === before.n) return "same";
    return after.n < before.n ? "weaker" : "refined";
  }
  if (after.kind === "bound") return before.kind !== "bound" && pointInsideBound(before.text, after.n) ? "weaker" : "different";
  if (before.kind === "bound") {
    return pointInsideBound(after.text, before.n) ? "refined" : "different";
  }
  if (samePoint(before.text, after.text)) return "same";
  if (truncated(before.text, after.text)) {
    return norm(after.text).length < norm(before.text).length ? "weaker" : "refined";
  }
  return "different";
}

function join(a: StripVerdict, b: "same" | "weaker" | "refined" | "different"): StripVerdict {
  if (a === "different" || b === "different") return "different";
  if (a === "weaker" || b === "weaker") return "weaker";
  if (a === "refined" || b === "refined") return "refined";
  return "same";
}

/** How the stripped reading relates to the original certificate. */
export function stripVerdict(before: ExactReport | null, after: ExactReport | null): StripVerdict {
  if (!certified(before)) return "uncertified";
  if (!certified(after) || !after?.parts || !before?.parts) return "refused";
  return join(partVerdict(before.parts.re, after.parts.re), partVerdict(before.parts.im, after.parts.im));
}

function part(kind: ExactPart["kind"], textOrN: string | number): ExactPart {
  if (kind === "bound") return { kind: "bound", n: textOrN as number };
  if (kind === "digits") return { kind: "digits", text: textOrN as string };
  return { kind: "exact", text: textOrN as string };
}

function report(re: ExactPart, im: ExactPart, unverified = false): ExactReport {
  return {
    value: { re: new X(0), im: new X(0) },
    singular: null,
    touchedLn0: false,
    unverified,
    parts: unverified ? undefined : { re, im },
    text: unverified ? "—" : "x",
  };
}

/** The rule, on reports that never touch the engine. Throws when a case is wrong. */
export function assertStripRule(): void {
  const zero = part("exact", "0");
  const negZero = part("exact", "−0");
  const three = part("exact", "3");
  const four = part("exact", "4");
  const piShort = part("digits", "3.141592653589");
  const piLong = part("digits", "3.1415926535897");
  const imag = part("exact", "0");
  const negInf = part("exact", "−∞");
  const posInf = part("exact", "∞");
  const bound = part("bound", 12);
  const loose = part("bound", 4);
  const expect = (name: string, got: StripVerdict, want: StripVerdict) => {
    if (got !== want) throw new Error(`${name}: got ${got}, want ${want}`);
  };
  expect("same", stripVerdict(report(three, imag), report(three, imag)), "same");
  expect("different", stripVerdict(report(three, imag), report(four, imag)), "different");
  expect("signed zero", stripVerdict(report(negZero, imag), report(zero, imag)), "different");
  expect("infinity", stripVerdict(report(negInf, imag), report(posInf, imag)), "different");
  expect("refusal", stripVerdict(report(three, imag), report(three, imag, true)), "refused");
  expect("uncertified", stripVerdict(report(three, imag, true), report(four, imag)), "uncertified");
  expect("bound excludes", stripVerdict(report(three, imag), report(bound, imag)), "different");
  expect("bound contains", stripVerdict(report(zero, imag), report(bound, imag)), "weaker");
  expect("looser bound", stripVerdict(report(bound, imag), report(loose, imag)), "weaker");
  expect("truncation", stripVerdict(report(piLong, imag), report(piShort, imag)), "weaker");
  expect("more digits", stripVerdict(report(piShort, imag), report(piLong, imag)), "refined");
}
