/**
 * The ball engine's per-part decision (docs/design/ball-engine.md §4, F3), as the
 * report, the worker message and the screen all carry it. No decimal.js here, so
 * the screen can read it without loading the exact engine.
 *
 * Each of re and im is decided on its own:
 *   - "digits": the part's interval excludes 0 and both ends print `text`.
 *   - "exact":  a closed rule returned this point (`text` is "0", "2", "−∞", …).
 *   - "bound":  the interval contains 0 and is not an exact point. The only claim is
 *               |part| < 10^(−n), shown as "0 to n digits". It is never an exact 0:
 *               it never prints as a bare 0, and nothing downstream reads it as one.
 */
export type ExactPart = { kind: "digits"; text: string } | { kind: "exact"; text: string } | { kind: "bound"; n: number };

export type ExactParts = { re: ExactPart; im: ExactPart };

/** The label of a bound part. */
export function boundLabel(n: number): string {
  return `0 to ${n} digits`;
}

function isZeroText(p: ExactPart): boolean {
  return p.kind !== "bound" && (p.text === "0" || p.text === "−0");
}

/**
 * The display of a decided value. A bound beside an exact 0 or another bound is the
 * whole value "0 to N digits" (the smaller N, which both parts meet). A bound beside
 * digits keeps its place in the sum, so the screen never reads as a real or an
 * imaginary number with the other part dropped: "1.732050807569 + (0 to 232 digits)i".
 */
export function partsText({ re, im }: ExactParts): string {
  if ((re.kind === "bound" && (im.kind === "bound" || isZeroText(im))) || (im.kind === "bound" && isZeroText(re))) {
    const n = Math.min(re.kind === "bound" ? re.n : Infinity, im.kind === "bound" ? im.n : Infinity);
    return boundLabel(n);
  }
  const imag = (p: ExactPart): { neg: boolean; body: string } => {
    if (p.kind === "bound") return { neg: false, body: `(${boundLabel(p.n)})i` };
    const neg = p.text.startsWith("−");
    const body = neg ? p.text.slice(1) : p.text;
    return { neg, body: body === "1" ? "i" : body === "∞" ? "∞i" : `${body}i` };
  };
  const real = re.kind === "bound" ? `(${boundLabel(re.n)})` : re.text;
  if (im.kind !== "bound" && isZeroText(im)) {
    if (re.kind === "bound") return real;
    // Imaginary −0 beside a real +0 is +0 − 0i. A bare −0 would claim the real part
    // is negative (acos(1) and 1/(i·∞) are both real +0). ±∞ − 0i keeps the zero visible.
    if (im.text === "−0" && re.text === "0") return "0 − 0i";
    if (im.text === "−0" && re.text === "−0") return "−0";
    if (im.text === "−0" && (re.text === "∞" || re.text === "−∞")) return `${re.text} − 0i`;
    return re.text === "−0" && im.text === "0" ? "−0" : re.text;
  }
  const ii = imag(im);
  if (re.kind !== "bound" && isZeroText(re)) return `${ii.neg ? "−" : ""}${ii.body}`;
  return `${real}${ii.neg ? " − " : " + "}${ii.body}`;
}

/** The bound parts, as the older `zeroBound` field holds them. */
export function zeroBoundOf(parts: ExactParts): { re?: number; im?: number } | undefined {
  const out: { re?: number; im?: number } = {};
  if (parts.re.kind === "bound") out.re = parts.re.n;
  if (parts.im.kind === "bound") out.im = parts.im.n;
  return out.re !== undefined || out.im !== undefined ? out : undefined;
}

/**
 * The note under the screen for each bound part, in the calculator's note style: what
 * "0 to N digits" proves, and that it is not an exact 0.
 */
export function boundNote(parts: ExactParts | undefined): string | null {
  if (!parts) return null;
  const bits: string[] = [];
  for (const [name, part] of [["Re", parts.re], ["Im", parts.im]] as const) {
    if (part.kind === "bound") bits.push(`|${name}| < 10^−${part.n}, not proved 0`);
  }
  return bits.length ? bits.join(" · ") : null;
}

/** One part as the inspector lists it: "1.732050807569", "exact 0", "0 to 232 digits (|Im| < 10^−232)". */
export function partLine(name: "Re" | "Im", part: ExactPart): string {
  if (part.kind === "bound") return `${boundLabel(part.n)} (|${name}| < 10^−${part.n})`;
  if (part.kind === "exact") return `exact ${part.text}`;
  return part.text;
}

/**
 * The worker's per-part message, checked on arrival: a part that does not have this
 * shape is dropped, and the row is refused rather than shown from a guess.
 */
export function readParts(value: unknown): ExactParts | null {
  if (!value || typeof value !== "object") return null;
  const v = value as { re?: unknown; im?: unknown };
  const part = (p: unknown): ExactPart | null => {
    if (!p || typeof p !== "object") return null;
    const q = p as { kind?: unknown; text?: unknown; n?: unknown };
    if (q.kind === "bound") return typeof q.n === "number" && Number.isInteger(q.n) && q.n >= 1 ? { kind: "bound", n: q.n } : null;
    if ((q.kind === "digits" || q.kind === "exact") && typeof q.text === "string" && q.text.length > 0) return { kind: q.kind, text: q.text };
    return null;
  };
  const re = part(v.re);
  const im = part(v.im);
  return re && im ? { re, im } : null;
}
