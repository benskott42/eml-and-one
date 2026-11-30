import { exactReport, formatExact } from "../exact";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { reportUnpacked } from "../packed-eval";
import type { CheckModule } from "./_types";

/**
 * Trailing digits revealed past 12 significant digits (hidden decimal tails,
 * wide full integers, and resolved fractions) must be confirmed by a ball
 * enclosure before certifying. Otherwise round to the proven 12-digit value
 * (or exact integer when r < 0.5), or refuse.
 */
const ROWS: Array<[string, string]> = [
  ["10^400*(cosh(10^(-200))-1)", "0.5"],
  ["10^400*(1-exp(-10^(-200))-10^(-200))", "−0.5"],
  [
    "10^400*(1-exp(-10^(-160))-10^(-160))",
    "−50000000000000000000000000000000000000000000000000000000000000000000000000000000",
  ],
  ["(cosh(10^(-200))-1)/10^(-400)", "0.5"],
  [
    "10^300*(exp(1e-100)-1-1e-100)",
    "5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000.166666666667",
  ],
];

function shown(source: string, wire: boolean): string | null {
  const node = compileExpression(source, {});
  const packed = wire ? packCircuit(node) : null;
  const report = packed
    ? reportUnpacked(packed.tokens, packed.root, 80_000, undefined, undefined, "point").report
    : exactReport(node, {}, { maxNodes: 80_000 });
  if (report.unverified) return null;
  return formatExact(report.value).replace(/\u200b/g, "");
}

const checkModule: CheckModule = {
  id: 196,
  weight: 30000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      for (const wire of [false, true]) {
        const got = shown(source, wire);
        const where = wire ? "wire" : "app";
        if (got !== want) {
          ctx.fail(`FAIL trailing-digit ${where} ${source}: got ${got ?? "refused"} want ${want}`);
        }
      }
    }
  },
};

export default checkModule;
