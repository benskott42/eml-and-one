import { ballExactReport } from "../ball-report";
import { reportText } from "../report";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { reportUnpacked } from "../packed-eval";
import type { CheckModule } from "./_types";

/**
 * asin(cosh((10^(-k)+10^(-k)*i))) near the 480-digit cap must not drop its
 * imaginary part and certify real π/2. When 1 − cosh(z)^2 collapses to 0 inside
 * sqrt because z^2/2 was absorbed into 1, the exposed second-order term raises
 * precision or refuses past the cap.
 */
const ROWS: Array<[string, string | null]> = [
  ["asin(cosh((10^(-100)+10^(-100)*i)))", "1.570796326795 + 1×10^−100i"],
  ["asin(cosh((10^(-200)+10^(-200)*i)))", "1.570796326795 + 1×10^−200i"],
  ["asin(cosh((10^(-236)+10^(-236)*i)))", "1.570796326795 + 1×10^−236i"],
  ["asin(cosh(10^(-236)))", "1.570796326795 + 1×10^−236i"],
  ["10^20 + asin(cosh((10^(-236)+10^(-236)*i)))", "1×10^20 + (0 to 218 digits)i"],
  ["cos(10^(-300))", "1"],
  ["tan(acos(10^(-120)))", "1×10^120"],
];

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
  id: 195,
  weight: 30000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      for (const wire of [false, true]) {
        const got = shown(source, wire);
        const where = wire ? "wire" : "app";
        if (got !== want) {
          ctx.fail(`FAIL asin-cosh-imag ${where} ${source}: got ${got ?? "refused"} want ${want ?? "refused"}`);
        }
      }
    }
  },
};

export default checkModule;
