/**
 * Labels for exact-integer input leaves (lowering.ts). The label is also the leaf's
 * interning key, so it must name the integer exactly: two integers with one label would
 * share a leaf, and the second would overwrite the first one's exact value.
 *
 * Up to DECIMAL_LABEL_BITS the label is the decimal. Past it the label is the exact hex:
 * V8 builds a BigInt's decimal in superlinear time (about 50 ms at 300,000 digits), and a
 * chain of sums of a huge input built one per step, so x−1−x−2−… with x = 1e300300 took
 * 13–16 s to compile (nightly parse fuzz, seed 173). Hex is linear. A hash would be
 * cheaper still, but a collision would merge two integers.
 */

/** About 2,000 decimal digits. */
const DECIMAL_LABEL_BITS = 6_644;

const HEX_LABEL = /^int:(-?)0x([0-9a-f]+)$/;

export function intLabel(value: bigint): string {
  const negative = value < BigInt(0);
  const hex = (negative ? -value : value).toString(16);
  if (hex.length * 4 <= DECIMAL_LABEL_BITS) return `int:${value.toString()}`;
  return `int:${negative ? "-" : ""}0x${hex}`;
}

/**
 * The integer an `int:` label names, for reading: the decimal as is, a hex label as
 * ≈d.ddd×10^N (the leaf still carries the exact integer; this is only its caption).
 */
export function showIntLabel(label: string): string {
  const m = HEX_LABEL.exec(label);
  if (!m) return label.replace(/^int:/, "");
  const [, sign, hex] = m as unknown as [string, string, string];
  const head = hex.slice(0, 13);
  const log10 = Math.log10(parseInt(head, 16)) + (hex.length - head.length) * Math.log10(16);
  let exponent = Math.floor(log10);
  let mantissa = Math.round(10 ** (log10 - exponent) * 1000) / 1000;
  if (mantissa >= 10) {
    mantissa /= 10;
    exponent += 1;
  }
  return `≈${sign ? "−" : ""}${mantissa.toFixed(3)}×10^${exponent}`;
}
