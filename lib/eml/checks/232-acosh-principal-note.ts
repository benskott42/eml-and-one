import { noteFor } from "../../../components/calculator/entry";
import { ballExactReport } from "../ball-report";
import { reportUnpacked, WORKER_NODE_BUDGET } from "../packed-eval";
import { compileExpression, referenceExpression } from "../parse";
import { exactPayload, exactToFloat, reportText } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * acosh of a real on (−∞, 1] prints mpmath's principal value (Im ≥ 0).
 * The usual-value note used to say the other bank: unary minus leaves Im −0,
 * and the reference read that as below the cut. acosh(−2) is the filed case
 * (x < −1, imag +π). acosh(−0.5) is the same hole on (−1, 1), unfiled.
 * A point below the cut stays on the lower bank.
 */
const upper: [string, string][] = [
  ["acosh(-2)", "1.316957896925 + 3.14159265359i"],
  ["acosh(-0.5)", "2.094395102393i"],
];

const checkModule: CheckModule = {
  id: 232,
  weight: 400,
  run(ctx) {
    for (const [source, want] of upper) {
      const node = compileExpression(source, {});
      const app = ballExactReport(node, {}, { maxNodes: 80_000 });
      const packed = packCircuit(node);
      const wire = reportUnpacked(packed.tokens, packed.root, WORKER_NODE_BUDGET).report;
      for (const [path, report] of [
        ["app", app],
        ["wire", wire],
      ] as const) {
        const text = reportText(report).replace(/\u200b/g, "");
        const payload = exactPayload(report);
        const note =
          noteFor({
            node,
            caption: source,
            mode: "exact",
            value: exactToFloat(report.value),
            text,
            singular: report.singular,
            touchedLn0: report.touchedLn0,
            nearCut: payload.nearCut,
            unverified: report.unverified,
          }) ?? "";
        if (report.unverified || text !== want) ctx.fail(`FAIL ${source} (${path}) text`, text);
        if (!note.includes("matches the usual value") || note.includes("usual value ")) {
          ctx.fail(`FAIL ${source} (${path}) note`, note);
        }
      }
      const ref = referenceExpression(source, {});
      if (!ref || !(ref.im > 0)) ctx.fail(`FAIL ${source} reference imag`, ref);
    }
    const below = "acosh(-2-1e-12*i)";
    const node = compileExpression(below, {});
    const report = ballExactReport(node, {}, { maxNodes: 80_000 });
    const text = reportText(report).replace(/\u200b/g, "");
    const payload = exactPayload(report);
    const note =
      noteFor({
        node,
        caption: below,
        mode: "exact",
        value: exactToFloat(report.value),
        text,
        singular: report.singular,
        touchedLn0: report.touchedLn0,
        nearCut: payload.nearCut,
        unverified: report.unverified,
      }) ?? "";
    const ref = referenceExpression(below, {});
    if (report.unverified || !text.includes(" − ") || !(ref && ref.im < 0) || !note.includes("matches the usual value")) {
      ctx.fail(`FAIL ${below} left the lower bank`, text, ref, note);
    }
  },
};

export default checkModule;
