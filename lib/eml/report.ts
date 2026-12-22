import type Decimal from "decimal.js";
import type { C } from "./complex";
import type { ExactParts } from "./exact-parts";

/** Wide-exponent complex value. exact.ts re-exports this for its callers. */
export type Z = { re: Decimal; im: Decimal };

export interface ExactReport {
  value: Z;
  singular: string | null;
  touchedLn0: boolean;
  unverified?: boolean;
  /** Largest cancelling term size. A full-size lift is left out; a short lift is not. */
  workExp?: number;
  /** Per-component cancellation size. A part with no finite work was not a residue. */
  workRe?: number;
  workIm?: number;
  /**
   * Decade of the terms whose cancellation produced this component.
   * Set only when that residual is the component itself.
   */
  prodRe?: number;
  prodIm?: number;
  /** Precision the value was computed at. */
  digits?: number;
  /** A series shortcut was used. A zero from that shortcut is not certified. */
  sawLead?: boolean;
  /** A series lead cancelled to 0 under this result. The gates then treat that 0 as exact. */
  leadCancel?: boolean;
  /** Decades cancelled between a 10^k lift and its drop. */
  liftGap?: number;
  /** Decades of the largest angle turned: that many more decades of absolute noise. */
  trigGap?: number;
  /** Largest imaginary term rounded away beside its sum, in decades. */
  absorbIm?: number;
  /** Largest real term rounded away beside its sum, in decades, and its exponent. */
  absorbRe?: number;
  absorbReTerm?: number;
  absorb2?: number;
  /** True when a gate collapsed an absorbed-real subtree to 0 (e.g. ln(1 + 1e-200) -> 0). */
  absorbExposed?: boolean;
  /** True when a gate collapsed an absorbed-second-order subtree to 0 (e.g. 1 - cosh(z)^2 -> 0 inside asin). */
  absorb2Exposed?: boolean;
  /** Largest cancellation gap in any gate of the pass, in decades. */
  lossGap?: number;
  /** Largest gap of a log taken just off the negative real axis, or of a remembered huge sum (see passState.cutGap). */
  cutGap?: number;
  /** True when the displayed value's imaginary part comes from the lower-cut convention on the negative real axis. */
  nearCut?: boolean;
  /** True when a finite exp overflowed decimal.js range, or trig exceeded PI_PRECISION. */
  rangeLost?: boolean;
  /** True when a finite exp underflowed decimal.js minE to 0. */
  underflowLost?: boolean;
  /** Set by the ball engine (lib/eml/ball-report.ts): which engine decided this report. */
  engine?: "ball";
  /** Display text decided by the engine. When present it replaces formatExact(value). */
  text?: string;
  /**
   * Ball engine: a part whose ball contains 0 and is not an exact point. The value
   * holds 0 there, but the claim is only |part| < 10^(−N). Never an exact 0.
   */
  zeroBound?: { re?: number; im?: number };
  /** Ball engine: each part's decision (digits, an exact point, or a bound). See lib/eml/exact-parts.ts. */
  parts?: ExactParts;
  /** Ball engine: why it refused (structural mark, last enclosure failure, or an undecided part). */
  ballReason?: string;
  /**
   * Mantissa-and-exponent strings for a certified value past decimal.js's exponent
   * range. `value` is a 0 placeholder; the claim is `text` and these strings.
   */
  wide?: { re: string; im: string };
  /** The certified value is finite and nonzero, and float64 reads it as 0. */
  beyondFloat?: boolean;
};

type FormatExact = (v: Z) => string;
let pointFormat: FormatExact | null = null;

/**
 * Registered lazily by ball-report.ts so report.ts does not statically pull
 * decimal.js into the float bundle. A ball report always sets text directly.
 */
export function registerFormatExact(fn: FormatExact): void {
  pointFormat = fn;
}

function formatExact(v: Z): string {
  if (!pointFormat) throw new Error("exact format is not loaded");
  return pointFormat(v);
}

/** The text a report shows: the engine's own when it set one. */
export function reportText(report: ExactReport): string {
  return report.text ?? formatExact(report.value);
}

/** A float view of an exact value, for the stack and the recognizer. */
export function exactToFloat(v: Z): C {
  const re = v.re.isFinite() ? v.re.toNumber() : v.re.isNaN() ? NaN : v.re.isNeg() ? -Infinity : Infinity;
  const im = v.im.isFinite() ? v.im.toNumber() : v.im.isNaN() ? NaN : v.im.isNeg() ? -Infinity : Infinity;
  return { re, im };
}

/** A non-zero exact component that float64 turns into 0. cos(10^(−200)) − 1 is one. */
export function exactUnderflowsFloat(v: Z): boolean {
  const n = exactToFloat(v);
  const lost = (part: Decimal, num: number) => part.isFinite() && !part.isZero() && num === 0;
  return lost(v.re, n.re) || lost(v.im, n.im);
}

/** A finite exact component that overflows float64 to ±Infinity. exp(800) and 10^400 are examples. */
export function exactOverflowsFloat(v: Z): boolean {
  const n = exactToFloat(v);
  const over = (part: Decimal, num: number) => part.isFinite() && !Number.isFinite(num);
  return over(v.re, n.re) || over(v.im, n.im);
}

/**
 * What the exact worker posts for a report, and what the screen's in-process fallback
 * builds from the same report: one function, so both paths give the screen the same
 * answer. A bound part travels as `parts`; its float `re`/`im` slot holds the report's
 * 0 placeholder, which the screen reads only together with `parts`.
 */
export type ExactPayload = {
  text: string;
  re: number;
  im: number;
  singular: string | null;
  touchedLn0: boolean;
  nearCut: boolean;
  underflowedExact: boolean;
  overflowedExact: boolean;
  exactInfRe: -1 | 0 | 1;
  exactInfIm: -1 | 0 | 1;
  unverified: boolean;
  parts?: ExactParts;
};

export function exactPayload(report: ExactReport): ExactPayload {
  const floated = exactToFloat(report.value);
  const inf = (v: Decimal): -1 | 0 | 1 => (!v.isFinite() && !v.isNaN() ? (v.isNeg() ? -1 : 1) : 0);
  const payload: ExactPayload = {
    text: reportText(report),
    re: floated.re,
    im: floated.im,
    singular: report.singular,
    touchedLn0: report.touchedLn0,
    nearCut: report.nearCut === true,
    underflowedExact: report.beyondFloat === true || exactUnderflowsFloat(report.value),
    overflowedExact: exactOverflowsFloat(report.value),
    exactInfRe: inf(report.value.re),
    exactInfIm: inf(report.value.im),
    unverified: report.unverified === true,
  };
  if (report.parts && !payload.unverified) payload.parts = { re: { ...report.parts.re }, im: { ...report.parts.im } };
  return payload;
}
