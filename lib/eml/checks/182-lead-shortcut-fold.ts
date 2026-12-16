import { ballExactReport } from "../ball-report";
import { reportText } from "../report";
import { compileExpression } from "../parse";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * An odd function of |x| ≤ 10^(−241) is built as x itself (library.ts tinyRealArgument).
 * (sin(10^−300)+1) − (10^−300+1) then subtracts one hash-consed node from itself, and the
 * builder folds it to a literal 0 with no mark left: exact mode printed an exact 0 for
 * −1.67×10^−901. The shortcut now records its dropped tail (|x|³ < 10^(3d+3)) as a
 * series error, which the fold carries, so the 0 is refused. App and wire paths.
 */
const ROWS = [
  "(sin(1e-300)+1)-(1e-300+1)",
  "(tan(1e-300)+1)-(1e-300+1)",
  "(atan(1e-250)+1)-(1e-250+1)",
  "(sinh(1e-300)+1)-(1e-300+1)",
  "sinh(1e-300)*2-1e-300*2",
];

const checkModule: CheckModule = {
  id: 182,
  weight: 4000,
  run(ctx) {
    for (const source of ROWS) {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      for (const [where, report] of [
        ["app", ballExactReport(node)],
        ["wire", ballExactReport(unpackCircuit(packed.tokens, packed.root))],
      ] as const) {
        if (report.unverified || report.zeroBound) continue;
        const v = report.value;
        if (v.re.isZero() && v.im.isZero()) ctx.fail(`FAIL lead-fold ${where} ${source}: certified ${reportText(report)}, the true value is nonzero`);
      }
    }
    // The shortcut itself still prints its leading term.
    const lead = ballExactReport(compileExpression("sin(1e-300)", {}));
    if (lead.unverified || reportText(lead) !== "1×10^−300") ctx.fail(`FAIL lead-fold sin(1e-300): got ${lead.unverified ? "refused" : reportText(lead)}`);
  },
};

export default checkModule;
