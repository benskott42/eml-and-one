import Decimal from "decimal.js";
import type { ExactPart } from "../exact-parts";
import { reportText, type ExactReport } from "../report";

const D = Decimal.clone({ precision: 100, minE: -9e15, maxE: 9e15 });

/**
 * `value` is what the float stack row is built from, and the text is decided from
 * `parts`. A bound part holds a 0 placeholder; any other part must be the number
 * its text prints, to the screen's twelve places.
 */
function agrees(v: Decimal, part: ExactPart): boolean {
  if (part.kind === "bound") return v.isZero();
  const text = part.text.replace(/−/g, "-").replace("×10^", "e");
  if (text === "∞" || text === "-∞") return !v.isFinite() && !v.isNaN() && v.isNeg() === text.startsWith("-");
  const want = new D(text);
  if (want.isZero()) return v.isZero() && v.isNeg() === want.isNeg();
  const tolerance = text.includes("e") ? want.abs().mul("6e-13") : new D("6e-13");
  return new D(v).sub(want).abs().lte(tolerance);
}

/**
 * The text a check judges: what the screen shows. A report whose `value` does not
 * match that text is marked, so an expected-text assertion also covers the value.
 */
export function shown(report: ExactReport): string {
  if (report.unverified) return "unverified";
  const text = reportText(report).replace(/​/g, "");
  const { parts, value } = report;
  if (!parts || (agrees(value.re, parts.re) && agrees(value.im, parts.im))) return text;
  return `${text} [value ${value.re.toString()}, ${value.im.toString()} disagrees]`;
}
