import { ballExactReport } from "../ball-report";
import { exactReport } from "../exact";
import { EmlLimitError, evaluateReport } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import type { ExactReport } from "../report";
import { packCircuit } from "../wire";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * Regression check for:
 * 1. The two 15 s corpus timeout rows (and their direct sub-cases):
 *    - acos(atan((exp(800)))) -> 1.023227478548i
 *    - acos((((2)*(exp(-300)))/(((1e-320))^(1)))) -> 438.213524119215i
 *    Both must certify the exact 2,500-digit mpmath value well under 2 s
 *    on both app and wire, in both the default point engine and the ball engine.
 * 2. The five #139 signed-zero rows involving cos(2) < 0 and i:
 *    Under IEEE 754 / C99 complex arithmetic, multiplying or dividing −0 by i
 *    (or multiplying a negative real by i·0) produces complex signed-zero
 *    components whose signs depend on grouping and algorithm (e.g.
 *    (cos(2)*i)*0 = +0 − 0i vs cos(2)*(i*0) = −0 + 0i, and (−0)/i = +0 + 0i
 *    vs (−0)*(−i) = −0 + 0i). The typed Annex G reading is unambiguous, since a real
 *    times an imaginary is imaginary: the ball engine answers 0 − 0i for an imaginary −0
 *    and 0 for +0i, on app and wire (check 265), while the float and point readings stay refused.
 */

const DEADLINE_MS = 2_000;

/** Source, the point engine's value, and the ball's screen text where it differs. */
const TIMEOUT_ROWS: ReadonlyArray<readonly [string, string, string?]> = [
  ["acos(atan((exp(800))))", "−1.023227478548i"],
  ["acos((((2)*(exp(-300)))/(((1e-320))^(1))))", "−438.213524119215i"],
  ["atan((exp(800)))", "1.570796326795"],
  ["acos(1e190)", "−438.184314849429i"],
  ["acos(exp(500))", "−500.69314718056i"],
];

const SIGNED_ZERO_REFUSALS: ReadonlyArray<readonly [string, string]> = [
  ["cos(2)*((i*0)/1)", "0 − 0i"],
  ["(0*cos(2))/i", "0"],
  ["cos(2)*(i*0)", "0 − 0i"],
  ["(0*cos(2))*i", "0 − 0i"],
  ["i*(0*cos(2))", "0 − 0i"],
];

const checkModule: CheckModule = {
  id: 199,
  weight: 2000,
  run(ctx) {
    for (const [source, pointWant, ballWant = pointWant] of TIMEOUT_ROWS) {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);

      const checks: ReadonlyArray<readonly [string, () => ExactReport]> = [
        ["app-point", () => exactReport(node, {}, { maxNodes: 80_000, deadline: performance.now() + DEADLINE_MS })],
        ["wire-point", () => reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "point").report],
        ["app-ball", () => ballExactReport(node, {}, { maxNodes: 80_000, deadline: performance.now() + DEADLINE_MS })],
        ["wire-ball", () => reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report],
      ];

      for (const [label, evalFn] of checks) {
        const t0 = performance.now();
        let report: ExactReport;
        try {
          report = evalFn();
        } catch (err) {
          if (err instanceof EmlLimitError) {
            ctx.fail("FAIL timeout-row deadline", label, source, `${(performance.now() - t0).toFixed(0)}ms`);
          } else {
            throw err;
          }
          continue;
        }
        const dt = performance.now() - t0;
        const got = shown(report);
        const want = label.endsWith("-ball") ? ballWant : pointWant;
        if (got !== want) {
          ctx.fail("FAIL timeout-row value", label, source, got, "want", want);
        }
        if (dt > DEADLINE_MS) {
          ctx.fail("FAIL timeout-row slow", label, source, `${dt.toFixed(0)}ms > ${DEADLINE_MS}ms`);
        }
      }
    }

    for (const [source, ballWant] of SIGNED_ZERO_REFUSALS) {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      const appFloat = evaluateReport(node);
      const appPoint = exactReport(node, {}, { maxNodes: 80_000 });
      const appBall = ballExactReport(node, {}, { maxNodes: 80_000 });
      const wirePoint = reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "point");
      const wireFloat = evaluateReport(wirePoint.node);
      const wireBall = reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report;

      if (
        appFloat.unverified !== true ||
        wireFloat.unverified !== true ||
        appPoint.unverified !== true ||
        wirePoint.report.unverified !== true ||
        shown(appBall) !== ballWant ||
        shown(wireBall) !== ballWant
      ) {
        ctx.fail(
          "FAIL signed-zero row",
          source,
          {
            appFloat: appFloat.unverified,
            wireFloat: wireFloat.unverified,
            appPoint: shown(appPoint),
            wirePoint: shown(wirePoint.report),
            appBall: shown(appBall),
            wireBall: shown(wireBall),
          },
        );
      }
    }
  },
};

export default checkModule;
