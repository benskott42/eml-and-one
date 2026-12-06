import { ballExactReport } from "../ball-report";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * Regression check for:
 * 1. Exact real-infinity subtraction (`naiveSub` is not a rotation, so `put()`
 *    must not reject it as `nonfinite`, and `buildSub` lowers `x - (+∞)` to
 *    `naiveSub` alongside `x - (-∞)`):
 *    - ((inf)-(ln(0))) -> ∞
 *    - (((i)+(pi/2))/((inf)-(ln(0)))) -> 0
 *    - ((ln(0))-(inf)) -> −∞
 *    - ((-inf)-(inf)) -> −∞
 *    Same-sign infinities and indeterminate sums must stay refused/unverified:
 *    - ((inf)-(inf)), ((ln(0))-(ln(0))), ((inf)+(ln(0))), ((inf)+(-inf))
 * 2. Real `acos(x)` / `asin(x)` on the cut in `ball-inv.ts` `cutValue`.
 *    Annex G: a real is Im +0. Both cuts then have positive imag for asin
 *    and negative imag for acos. `x < -1` was already that bank.
 */

const CERTIFIED_ROWS: ReadonlyArray<readonly [string, string]> = [
  ["((inf)-(ln(0)))", "∞"],
  ["(((i)+(pi/2))/((inf)-(ln(0))))", "0"],
  ["((ln(0))-(inf))", "−∞"],
  ["((-inf)-(inf))", "−∞"],
  ["acos(-2)", "3.14159265359 − 1.316957896925i"],
  ["acos((sqrt((1e-320))+((exp(-300))-(10^300))))", "3.14159265359 − 691.468675078774i"],
  ["acos(2)", "−1.316957896925i"],
  ["asin(-2)", "−1.570796326795 + 1.316957896925i"],
  ["asin(2)", "1.570796326795 + 1.316957896925i"],
];

const REFUSED_ROWS: readonly string[] = [
  "((inf)-(inf))",
  "((ln(0))-(ln(0)))",
  "((inf)+(ln(0)))",
  "((inf)+(-inf))",
];

const checkModule: CheckModule = {
  id: 200,
  weight: 1000,
  run(ctx) {
    for (const [source, want] of CERTIFIED_ROWS) {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      const app = ballExactReport(node, {}, { maxNodes: 80_000 });
      const wire = reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report;

      if (app.unverified || shown(app) !== want) {
        ctx.fail("FAIL check 200 app-ball", source, "got", shown(app), "want", want);
      }
      if (wire.unverified || shown(wire) !== want) {
        ctx.fail("FAIL check 200 wire-ball", source, "got", shown(wire), "want", want);
      }
    }

    for (const source of REFUSED_ROWS) {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      const app = ballExactReport(node, {}, { maxNodes: 80_000 });
      const wire = reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report;

      if (app.unverified !== true) {
        ctx.fail("FAIL check 200 app-ball refusal", source, "got", shown(app));
      }
      if (wire.unverified !== true) {
        ctx.fail("FAIL check 200 wire-ball refusal", source, "got", shown(wire));
      }
    }
  },
};

export default checkModule;
