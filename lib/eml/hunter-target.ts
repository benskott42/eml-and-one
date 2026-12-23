/**
 * Target expression parser for the In-Browser Live EML Record Hunter.
 *
 * Accepts real/complex numbers (`42`, `137`, `3.14159`, `1+2i`, `-0.5-1.5i`),
 * fractions (`22/7`, `355/113`), named constants (`pi`, `e`, `phi`, `tau`, `gamma`, `i`),
 * unicode notation (`π`, `φ`, `√7`, `−`), and general symbolic expressions (`e^pi`,
 * `sqrt(7)`, `pi/3`, `cos(1)`, `ln(10)`) via `referenceExpression`.
 */
import { referenceExpression } from "./parse";

export type ParsedHunterTarget = {
  re: number;
  im: number;
  normalized: string;
};

function normalizeHunterInput(raw: string): string {
  return raw
    .trim()
    .replace(/−/g, "-")
    .replace(/[·×]/g, "*")
    .replace(/π/g, "pi")
    .replace(/φ/g, "phi")
    .replace(/τ/g, "tau")
    .replace(/γ/g, "gamma")
    .replace(/√\s*\(/g, "sqrt(")
    .replace(/√\s*([0-9]+(?:\.[0-9]+)?|pi|phi|tau|e)/gi, "sqrt($1)")
    .replace(/\bphi\b/gi, "((1+sqrt(5))/2)")
    .replace(/\btau\b/gi, "(2*pi)")
    .replace(/\bgamma\b/gi, "0.5772156649015329");
}

export function parseHunterTarget(raw: string): ParsedHunterTarget | null {
  const normalized = normalizeHunterInput(raw);
  if (!normalized) return null;

  // Fast path for plain real numbers
  if (/^[+-]?(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?$/i.test(normalized)) {
    const re = Number(normalized);
    return Number.isFinite(re) ? { re, im: 0, normalized } : null;
  }

  // Full complex expression evaluation via the calculator's reference parser
  const evaluated = referenceExpression(normalized, {});
  if (!evaluated || !Number.isFinite(evaluated.re) || !Number.isFinite(evaluated.im)) {
    return null;
  }
  const re = Math.abs(evaluated.re) === 0 ? 0 : evaluated.re;
  const im = Math.abs(evaluated.im) === 0 ? 0 : evaluated.im;
  return { re, im, normalized };
}
