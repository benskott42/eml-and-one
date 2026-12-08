import Decimal from "decimal.js";
import type { ExactPart, ExactParts } from "../../lib/eml/exact-parts";

/**
 * Two certified readings of one circuit. A 480-digit climb that runs out of its
 * 2 s cap keeps the 240-digit bound ("0 to 230 digits"); a later reading that
 * finishes the climb prints a tighter bound or the digits inside it. Both are
 * true, so they are the same certificate. A different value, an exact 0 in place
 * of a bound, or digits outside the bound are not.
 */
export type Reading = {
  status: string;
  exact?: string;
  parts?: ExactParts;
};

export function readingsAgree(a: Reading, b: Reading): boolean {
  if (a.status !== b.status) return false;
  if (a.exact === b.exact) return true;
  if (a.status !== "certified" || !a.parts || !b.parts) return false;
  return partAgrees(a.parts.re, b.parts.re) && partAgrees(a.parts.im, b.parts.im);
}

function partAgrees(a: ExactPart, b: ExactPart): boolean {
  if (a.kind === "bound" && b.kind === "bound") return true;
  if (a.kind === "bound") return insideBound(b, a.n);
  if (b.kind === "bound") return insideBound(a, b.n);
  return a.kind === b.kind && a.text === b.text;
}

/** A nonzero finite part strictly inside |part| < 10^(−n). An exact 0 is not that claim. */
function insideBound(part: ExactPart, n: number): boolean {
  if (part.kind === "bound") return false;
  if (part.text === "0" || part.text === "−0") return false;
  const norm = part.text.replace(/−/g, "-").replace(/×10\^/g, "e");
  let value: Decimal;
  try {
    value = new Decimal(norm);
  } catch {
    return false;
  }
  if (!value.isFinite() || value.isZero()) return false;
  return value.abs().log(10).lt(-n);
}
