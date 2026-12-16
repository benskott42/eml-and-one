import Decimal from "decimal.js";
import type { Z } from "./report";

const PRECISION = 120;
const D = Decimal.clone({ precision: PRECISION, minE: -9e15, maxE: 9e15 });

/**
 * Pass length for a value rounded back from a longer read. The coefficient can be
 * shorter than that read (the zeros between 5×10^99 and the following 1/6 count),
 * so the integer test cannot recover the length from sd().
 */
export const raisedDigits = new WeakMap<Decimal, number>();

function precisionOf(d: Decimal): number {
  return Math.max(D.precision, d.sd(), raisedDigits.get(d) ?? 0);
}

export function exactParts(re: Decimal.Value, im: Decimal.Value = 0): Z {
  return { re: new D(re), im: new D(im) };
}

export function exactClose(got: Z, re: Decimal.Value, im: Decimal.Value = 0, digits = 12): boolean {
  const wantRe = new D(re);
  const wantIm = new D(im);
  const tol = new D(10).pow(-digits);
  const closePart = (a: Decimal, b: Decimal) => {
    if (a.isNaN() || b.isNaN()) return a.isNaN() && b.isNaN();
    if (!a.isFinite() || !b.isFinite()) return a.eq(b);
    const scale = D.max(a.abs(), b.abs(), 1);
    return a.sub(b).abs().lte(scale.mul(tol));
  };
  return closePart(got.re, wantRe) && closePart(got.im, wantIm);
}

function formatDec(d: Decimal): string {
  if (d.isNaN()) return "undefined";
  if (!d.isFinite()) return d.isNeg() ? "−∞" : "∞";
  if (d.isZero()) return d.isNeg() ? "−0" : "0";
  const sign = d.isNeg() ? "−" : "";
  const abs = d.abs();
  if (abs.lt("1e16") && exactInteger(abs)) return sign + abs.toFixed(0);
  // Fixed notation has twelve places, so below 10^(−6) it shows six digits or fewer
  // (0.000000271828, where float shows 2.718282×10^−7). Scientific keeps twelve.
  if (abs.lt("1e16") && abs.gte("1e-6")) {
    const shown = new D(abs.toFixed(12));
    const gap = abs.sub(shown).abs();
    const intGap = abs.sub(abs.round()).abs();
    const dust = new D(10).pow(-(D.precision - 24));
    // Twelve digits hide 0.5 − 10^(−72) and 1 − 10^(−72). Print the first digits of that tail.
    // Only when the 12 places look rounder than the value (trailing zeros dropped): when
    // places 13–14 merely happen to be 0, as in 0.019930868458|0096, twelve places are the
    // usual display, not a hidden tail. A twelfth place of 0 is common (one value in ten),
    // and 0.73105857863|000488 is sigma(1), so a value with only that one trailing zero is
    // a hidden tail only when the rest is below 10^(−17), as in cosh(0.00005i) =
    // 0.99999999875|00000000026. Three or more trailing zeros (0.5 − 10^(−16)) are rare
    // enough for a tail under 10^(−14).
    const trimmed = abs.toFixed(12).replace(/(\.\d*?)0+$/, "$1").replace(/\.$/, "");
    const places = (trimmed.split(".")[1] ?? "").length;
    const hiddenTail = gap.gt(dust) && ((gap.e < -14 && places <= 9) || (gap.e < -17 && places <= 11));
    const hiddenInt = intGap.gt(dust) && intGap.e < -9;
    if (hiddenTail || hiddenInt) {
      const reveal = hiddenTail && (!hiddenInt || gap.e <= intGap.e) ? gap : intGap;
      const revealPlaces = Math.min(D.precision - 8, Math.max(12, -reveal.e + 2));
      return sign + abs.toFixed(revealPlaces).replace(/(\.\d*?)0+$/, "$1").replace(/\.$/, "");
    }
    const text = abs.toFixed(12).replace(/(\.\d*?)0+$/, "$1").replace(/\.$/, "");
    return sign + text;
  }
  const exp = abs.toExponential(12).replace(/\.?0+e/, "e").replace("e+", "×10^").replace("e-", "×10^−");
  return sign + exp;
}

function formatDecImag(d: Decimal): string {
  if (d.isNaN()) return "undefined";
  if (!d.isFinite()) return d.isNeg() ? "−∞i" : "∞i";
  const sign = d.isNeg() ? "−" : "";
  // The coefficient is printed as the real part would be: (1 + 10^(−12))i and
  // (1 − 10^(−72))i keep their digits. A 10^(−12) neighbourhood of 1 printed both as i.
  const text = formatDec(d.abs());
  return text === "1" ? `${sign}i` : `${sign}${text}i`;
}

function formatFullInteger(d: Decimal): string {
  const sign = d.isNeg() ? "−" : "";
  const saved = D.precision;
  const need = Math.max(saved, d.abs().e + 2);
  if (need > saved) D.set({ precision: need });
  try {
    return sign + d.abs().toFixed(0);
  } finally {
    if (need > saved) D.set({ precision: saved });
  }
}

/**
 * Print as an integer only when the decimal is exactly that integer.
 * A relative neighbourhood of 10^(−30) turned 1 − 10^(−72) into 1.
 * 10^400/7 equals its own round() at low precision and must not: its
 * exponent is past the working precision, so it stays in scientific form.
 */
function exactInteger(d: Decimal): boolean {
  if (!d.isFinite() || d.isZero() || d.abs().lt(0.5)) return false;
  // A marked integer can be wider than the working precision and still hold its units digit.
  if (d.abs().e >= D.precision) return d.sd() > d.abs().e && d.isInt();
  const gap = d.sub(d.round()).abs();
  if (gap.eq(0)) return true;
  // The last 24 digits of the pass that produced this value are construction dust.
  // A raised pass records its length (see roundRaised): the 1/6 in
  // 10^300*(exp(10^(−100))−1−10^(−100)) is real, and the 120-digit band
  // (about 10^3 on a 10^99 value) was printing the integer.
  // 1 − 10^(−72) and 1 − 10^(−80) sit well above either band and stay visible.
  const kept = precisionOf(d);
  const scale = D.max(d.abs(), 1);
  return gap.lte(scale.mul(new D(10).pow(-(kept - 24))));
}

/**
 * A pure real the 120-digit band would call an integer, whose fraction a longer
 * pass resolved. Twelve fraction digits: 5×10^99 + 1/6 prints …000.166666666667.
 * A complex component stays in scientific form. (10^108−i)·sin(atanh(−i)) is
 * already 8.68670961486×10^107 i.
 */
function formatResolvedFraction(d: Decimal): string | null {
  if (!d.isFinite() || d.isZero() || d.abs().lt("1e16")) return null;
  const abs = d.abs();
  const gap = abs.sub(abs.round()).abs();
  const scale = D.max(abs, 1);
  const kept = Math.max(precisionOf(d), precisionOf(abs));
  const workingDust = scale.mul(new D(10).pow(-(D.precision - 24)));
  const passDust = scale.mul(new D(10).pow(-(kept - 24)));
  if (!gap.gt(passDust) || !gap.lte(workingDust)) return null;
  const places = 12;
  const saved = D.precision;
  const need = Math.max(saved, abs.e + places + 2);
  if (need > saved) D.set({ precision: need });
  try {
    const text = abs.toFixed(places).replace(/(\.\d*?)0+$/, "$1").replace(/\.$/, "");
    return (d.isNeg() ? "−" : "") + text;
  } finally {
    if (need > saved) D.set({ precision: saved });
  }
}

/** Display an exact value. Each component is printed on its own; float tidy is not applied. */
export function formatExact(v: Z): string {
  if (v.re.isZero() && v.im.isZero()) return v.re.isNeg() || v.im.isNeg() ? "−0" : "0";
  if (v.im.isZero() && exactInteger(v.re)) return formatFullInteger(v.re.round());
  if (v.im.isZero()) {
    const fraction = formatResolvedFraction(v.re);
    if (fraction !== null) return fraction;
  }
  if (v.re.isNaN() || v.im.isNaN()) return "undefined";
  if (v.im.isZero()) return formatDec(v.re);
  if (v.re.isZero()) return formatDecImag(v.im);
  const joiner = v.im.isNeg() ? " − " : " + ";
  return `${formatDec(v.re)}${joiner}${formatDecImag(v.im.abs())}`;
}
