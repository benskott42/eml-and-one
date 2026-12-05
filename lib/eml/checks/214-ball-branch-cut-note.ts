import { noteFor } from "../../../components/calculator/entry";
import { ballExactReport } from "../ball-report";
import { reportUnpacked, WORKER_NODE_BUDGET } from "../packed-eval";
import { compileExpression } from "../parse";
import { nodeFromCompact } from "../programs";
import { exactPayload, exactToFloat, reportText } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * The branch-cut note on the shipped ball engine (check 108 B tests the point engine).
 * ballExactReport never set nearCut, so exact mode lost "on or very near the branch cut".
 * The rows of check 108 are read in process and through the worker's packed path.
 */
const checkModule: CheckModule = {
  id: 214,
  weight: 500,
  run(ctx) {
    const rows: [string, boolean][] = [
      ["111111E1EEEE11E1E1EEE", true],
      ["ln(-1)", true],
      ["ln(-2)", true],
      // An inverse template decides the value without its gates; the note still follows.
      ["acosh(-2)", true],
      ["ln(-2 - 10^(-20)*i)", false],
      ["exp(ln(-1))", false],
      ["i", false],
      ["pi", false],
    ];
    for (const [source, want] of rows) {
      const node = /^[1E]+$/.test(source) ? nodeFromCompact(source) : compileExpression(source, {});
      const app = ballExactReport(node, {}, { maxNodes: 80_000 });
      const packed = packCircuit(node);
      const wire = reportUnpacked(packed.tokens, packed.root, WORKER_NODE_BUDGET).report;
      for (const [path, report] of [
        ["app", app],
        ["wire", wire],
      ] as const) {
        const payload = exactPayload(report);
        const note =
          noteFor({
            node,
            caption: source,
            mode: "exact",
            value: exactToFloat(report.value),
            text: reportText(report),
            singular: report.singular,
            touchedLn0: report.touchedLn0,
            nearCut: payload.nearCut,
          }) ?? "";
        const ok = !report.unverified && payload.nearCut === want && note.includes("on or very near the branch cut") === want;
        if (!ok) ctx.fail(`FAIL ${source} (${path}) want nearCut=${want}, got ${reportText(report)} nearCut=${payload.nearCut} unverified=${report.unverified === true} note="${note}"`);
      }
    }
  },
};

export default checkModule;
