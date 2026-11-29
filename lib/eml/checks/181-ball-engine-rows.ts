import { OP_WORDS } from "../ball-engine";
import { ballExactReport } from "../ball-report";
import { APP_SUB_WORD, APP_WORDS } from "../export";
import { exactReport, reportText } from "../exact";
import { compileExpression } from "../parse";
import { engineReport } from "../packed-eval";
import type { CheckModule } from "./_types";

/**
 * Rows docs/design/ball-engine.md §6 names, under the ball engine. Each certified
 * text here was checked against 2,500-digit mpmath (tools/ball-measure/scoreboard.py).
 * null means the ball must refuse: the circuit is not the expression (a series
 * shortcut), or the value is indeterminate.
 */
const ROWS: Array<[string, string | null]> = [
  ["1+1", "2"],
  ["1-1", "0"],
  ["-1", "−1"],
  ["i", "i"],
  ["pi", "3.14159265359"],
  ["ln(-1)", "3.14159265359i"],
  ["ln(0)", "−∞"],
  ["1/0", "∞"],
  ["inf*i", "∞i"],
  // R2: an exact real partner, never −∞i (the as-is ball printed −∞i).
  ["ln(0)-1", "−∞"],
  ["1e-500", "1×10^−500"],
  ["exp(-1200)", "7.024601888177×10^−522"],
  ["sin(pi/6)", "0.5"],
  ["2*3", "6"],
  ["acos(2)", "1.316957896925i"],
  // Recognized operation words (OP_WORDS) keep these off the gates' ln 0 / exp(±∞) routing.
  ["acosh(-i)", "0.88137358702 − 1.570796326795i"],
  ["atanh(tanh(-i))", "−i"],
  ["sqrt(-2)", "1.414213562373i"],
  ["(1+i)*(2-i)", "3 + i"],
  ["1/(1+i)", "0.5 − 0.5i"],
  ["pi/6", "0.523598775598"],
  // The real part 10^(−130) is kept, not dropped as today's v1.1 did.
  ["((1+10^(-130))-1)+i/2", "1×10^−130 + 0.5i"],
  // Today printed 1×10^−120 (noise) here.
  ["10^200*(exp(1e-200)-1-1e-200)", "5×10^−201"],
  // Two branches ±10^(−100)i: a bound, and a true one (|Im| ≈ 1.0…05×10^(−100), so N = 99).
  ["asinh(atan((10^(-100)*i)))", "0 to 99 digits"],
  // Builder facts are not exact points: the as-is ball printed exact 0 here.
  ["1+((0.5*10^300)+3*10^400)", null],
  // Series shortcuts are refused until they carry a remainder ball.
  ["sinh(1e-7)-1e-7", null],
  ["ln(sinh(1e-100)-1e-100)", null],
  ["inf-inf", null],
];

const checkModule: CheckModule = {
  id: 181,
  weight: 60000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      const rep = ballExactReport(compileExpression(source, {}), {}, { maxNodes: 80_000, deadline: performance.now() + 60_000 });
      const got = rep.unverified ? null : reportText(rep);
      if (got !== want) ctx.fail(`FAIL ball-row ${source}: got ${got ?? "refused"} want ${want ?? "refused"}`);
      if (rep.engine !== "ball") ctx.fail(`FAIL ball-row ${source}: report not marked as the ball engine`);
    }
    // The recognized words are the compiler's, token for token (the Lean bridge pins those).
    for (const [op, word] of Object.entries(OP_WORDS)) {
      const want = op === "sub" ? APP_SUB_WORD : APP_WORDS[op]?.word;
      if (word !== want) ctx.fail(`FAIL ball-words ${op}: OP_WORDS differs from lib/eml/export.ts`);
    }
    // The flag: the engine argument picks the engine; today's stays the default without EML_ENGINE.
    const node = compileExpression("sqrt(2)", {});
    if (engineReport(node, {}, {}, "ball").engine !== "ball") ctx.fail("FAIL ball-flag: engine 'ball' did not run the ball engine");
    if (engineReport(node, {}, {}, "point").engine !== undefined) ctx.fail("FAIL ball-flag: engine 'point' ran the ball engine");
    if (process.env.EML_ENGINE !== "ball" && engineReport(node).engine !== undefined) ctx.fail("FAIL ball-flag: the default is not today's engine");
    if (reportText(exactReport(node)) !== reportText(engineReport(node, {}, {}, "ball"))) ctx.fail("FAIL ball-flag: sqrt(2) differs between engines");
  },
};

export default checkModule;
