import { exactReport, formatExact } from "../exact";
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
  ["asin(cosh((10^(-236)+10^(-236)*i)))", null],
  ["asin(cosh(10^(-236)))", null],
  ["10^20 + asin(cosh((10^(-236)+10^(-236)*i)))", null],
  ["cos(10^(-300))", "1"],
  ["tan(acos(10^(-120)))", "1×10^120"],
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
