import { exactReport, formatExact } from "../exact";
import { compileExpression } from "../parse";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * 10^m*(exp(10^(−k))−1−10^(−k)) for a deep cancellation. The lost square is
 * x²/2, and a later factor of 10^m brings it back. Checked against mpmath at
 * 2,500 digits: the k=100 row is 5×10^99 + 1/6, and twelve fraction digits
 * round to …000.166666666667. The five smaller rows are 5×10^(m−2k−1); the next
 * term sits hundreds of digits below the one shown digit.
 */
const ROWS: Array<[string, string]> = [
  [
    "10^300*(exp(10^(-100))-1-10^(-100))",
    "5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000.166666666667",
  ],
  ["10^200*(exp(10^(-180))-1-10^(-180))", "5×10^−161"],
  ["10^250*(exp(10^(-180))-1-10^(-180))", "5×10^−111"],
  ["10^300*(exp(10^(-180))-1-10^(-180))", "5×10^−61"],
  ["10^200*(exp(10^(-181))-1-10^(-181))", "5×10^−163"],
  ["10^200*(exp(10^(-185))-1-10^(-185))", "5×10^−171"],
];

function shown(source: string, wire: boolean): string | null {
  const node = compileExpression(source, {});
  const packed = wire ? packCircuit(node) : null;
  const target = packed ? unpackCircuit(packed.tokens, packed.root) : node;
  const report = exactReport(target, {}, { maxNodes: 400_000 });
  if (report.unverified) return null;
  return formatExact(report.value).replace(/\u200b/g, "");
}

const checkModule: CheckModule = {
  id: 186,
  weight: 20000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      for (const wire of [false, true]) {
        const got = shown(source, wire);
        if (got !== want) ctx.fail(`FAIL lifted-exp ${wire ? "wire" : "app"} ${source}: got ${got ?? "refused"} want ${want}`);
      }
    }
  },
};

export default checkModule;
