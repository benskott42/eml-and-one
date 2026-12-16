import { ballExactReport } from "../ball-report";
import { reportText } from "../report";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { reportUnpacked } from "../packed-eval";
import type { CheckModule } from "./_types";

/**
 * ln of an exp/cosh/1−exp(−x) lost square must show at least 12 significant
 * digits, in process and on the wire. A 264-digit dust snap used to certify
 * the short rounding (−599 for ln(cosh(10^(−130))−1), truth −599.365…).
 * Texts are the formatter's 12 decimal places. Oracle (2,500-digit mpmath)
 * checks the digits; these strings are that rounding.
 */
const ROWS: Array<[string, string]> = [
  ["ln(exp(10^(-200))-1-10^(-200))", "−921.727184378178"],
  ["ln(exp(10^(-202))-1-10^(-202))", "−930.937524750154"],
  ["ln(cosh(10^(-130))-1)", "−599.365271359012"],
  ["ln(cosh(10^(-200))-1)", "−921.727184378178"],
  ["ln(cosh(10^(-202))-1)", "−930.937524750154"],
  ["ln(1-exp(-10^(-200))-10^(-200))", "−921.727184378178 + 3.14159265359i"],
  ["ln(-(exp(10^(-200))-1-10^(-200)))", "−921.727184378178 + 3.14159265359i"],
  ["ln(-(cosh(10^(-130))-1))", "−599.365271359012 + 3.14159265359i"],
  ["ln(-(cosh(10^(-200))-1))", "−921.727184378178 + 3.14159265359i"],
  ["ln(10^(-300)*(cosh(10^(-130))-1))", "−1290.140799257226"],
  ["ln(10^(-300)*(cosh(10^(-200))-1))", "−1612.502712276392"],
  ["ln(10^(-300)*(exp(10^(-200))-1-10^(-200)))", "−1612.502712276392"],
];

function partDigits(part: string): number {
  const body = part.replace(/−/g, "").replace(/[^0-9]/g, "").replace(/^0+/, "");
  return body.length;
}

/**
 * Significant digits of each component, and the shorter of the two. Counting
 * the whole string let `−599 + 3.14159265359i` pass: the real part is 3 digits
 * and the imaginary part supplies the rest.
 */
function sigDigits(text: string): number {
  const body = text.endsWith("i") ? text.slice(0, -1) : text;
  const parts = body.split(/ (?=[+−])/);
  return Math.min(...parts.map(partDigits));
}

function shown(source: string, wire: boolean): string | null {
  const node = compileExpression(source, {});
  const packed = wire ? packCircuit(node) : null;
  const report = packed
    ? reportUnpacked(packed.tokens, packed.root, 80_000).report
    : ballExactReport(node, {}, { maxNodes: 80_000 });
  if (report.unverified) return null;
  return reportText(report).replace(/\u200b/g, "");
}

const checkModule: CheckModule = {
  id: 190,
  weight: 40000,
  run(ctx) {
    const short = "−599 + 3.14159265359i";
    if (sigDigits(short) >= 12) ctx.fail(`FAIL lost-square log: ${short} counted as at least 12 digits`);
    for (const [source, want] of ROWS) {
      for (const wire of [false, true]) {
        const got = shown(source, wire);
        const where = wire ? "wire" : "app";
        if (got === null) {
          ctx.fail(`FAIL lost-square log ${where} ${source}: refused, want ${want}`);
          continue;
        }
        if (sigDigits(got) < 12) ctx.fail(`FAIL lost-square log ${where} ${source}: ${got} has fewer than 12 significant digits`);
        if (got !== want) ctx.fail(`FAIL lost-square log ${where} ${source}: got ${got} want ${want}`);
      }
    }
  },
};

export default checkModule;
