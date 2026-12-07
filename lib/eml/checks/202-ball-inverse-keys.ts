import { ballExactReport } from "../ball-report";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * The ball engine's key for an inverse-trig value names the function, not only the
 * argument (ball-engine.ts invOf). With the argument alone, acos(z) and acosh(z) shared
 * a key, so their difference cancelled to an exact 0 and one stood in for the other:
 * acos(−i) − acosh(−i) was certified 0, and nearly every difference of two different
 * inverse functions of one argument was wrong. Nightly fuzz seed 47 found it.
 * The same function of the same argument still cancels exactly.
 */
const ROWS: ReadonlyArray<readonly [string, string]> = [
  ["acos(-i)-acosh(-i)", "0.689422739775 + 2.452169913814i"],
  ["(((acosh((-i)))^(0))-acos((-i)))", "−0.570796326795 − 0.88137358702i"],
  // acosh(−2) is Im −0. Certifying either bank is the other sign, so it is refused.
  ["acos(-2)-acosh(-2)", "unverified"],
  ["acosh(-2)-asin(-2)", "unverified"],
  ["asin(0.5)-atan(0.5)", "0.059951166597"],
  ["atanh(3i)-asinh(3i)", "−1.762747174039 − 0.321750554397i"],
  ["acos(1+i)-asin(1+i)", "0.23831746181 − 2.12255012381i"],
  ["acos(-i)-acos(-i)", "0"],
  ["acosh(2)-acosh(2)", "0"],
];

const checkModule: CheckModule = {
  id: 202,
  weight: 1000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      const app = shown(ballExactReport(node, {}, { maxNodes: 80_000 }));
      const wire = shown(reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report);
      if (app !== want) ctx.fail("FAIL check 202 app-ball", source, "got", app, "want", want);
      if (wire !== want) ctx.fail("FAIL check 202 wire-ball", source, "got", wire, "want", want);
    }
  },
};

export default checkModule;
