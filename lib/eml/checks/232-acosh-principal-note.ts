import { noteFor } from "../../../components/calculator/entry";
import { ballExactReport } from "../ball-report";
import { reportUnpacked, WORKER_NODE_BUDGET } from "../packed-eval";
import { compileExpression, referenceExpression } from "../parse";
import { exactPayload, exactToFloat, reportText } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Annex G acosh on (−∞, −1) follows the imaginary zero.
 * acosh(−2) is unary minus, so Im is −0 and the value is arcosh(2) − iπ.
 * The argument ball is Im +0, the same point as a constructed +0, so exact
 * mode refuses instead of certifying +iπ. acosh(−0.5) is the same hole on
 * (−1, 1). acosh(2−4) is Im +0 and stays on the upper bank. A point just
 * below the cut stays on the lower bank.
 */
const checkModule: CheckModule = {
  id: 232,
  weight: 400,
  run(ctx) {
    const lower = referenceExpression("acosh(-2)", {});
    const upper = referenceExpression("acosh(2-4)", {});
    if (!lower || !(lower.im < 0) || !upper || !(upper.im > 0)) {
      ctx.fail("FAIL acosh reference signs", lower, upper);
    }
    for (const refused of ["acosh(-2)", "acosh(-0.5)"]) {
      const refusedNode = compileExpression(refused, {});
      const refusedPacked = packCircuit(refusedNode);
      const refusedRows = [
        ["app", ballExactReport(refusedNode, {}, { maxNodes: 80_000 })],
        ["wire", reportUnpacked(refusedPacked.tokens, refusedPacked.root, WORKER_NODE_BUDGET).report],
      ] as const;
      for (const [path, report] of refusedRows) {
        const text = reportText(report).replace(/\u200b/g, "");
        const note =
          noteFor({
            node: refusedNode,
            caption: refused,
            mode: "exact",
            value: exactToFloat(report.value),
            text,
            singular: report.singular,
            touchedLn0: report.touchedLn0,
            nearCut: exactPayload(report).nearCut,
            unverified: report.unverified,
          }) ?? "";
        if (!report.unverified || note.includes("usual value ") || !note.includes("couldn't verify")) {
          ctx.fail(`FAIL ${refused} (${path}) certified a bank`, text, note);
        }
      }
    }
    const kept = "acosh(2-4)";
    const keptNode = compileExpression(kept, {});
    const keptPacked = packCircuit(keptNode);
    const want = "1.316957896925 + 3.14159265359i";
    for (const [path, report] of [
      ["app", ballExactReport(keptNode, {}, { maxNodes: 80_000 })],
      ["wire", reportUnpacked(keptPacked.tokens, keptPacked.root, WORKER_NODE_BUDGET).report],
    ] as const) {
      const text = reportText(report).replace(/\u200b/g, "");
      const note =
        noteFor({
          node: keptNode,
          caption: kept,
          mode: "exact",
          value: exactToFloat(report.value),
          text,
          singular: report.singular,
          touchedLn0: report.touchedLn0,
          nearCut: exactPayload(report).nearCut,
          unverified: report.unverified,
        }) ?? "";
      if (report.unverified || text !== want || !note.includes("matches the usual value") || note.includes("usual value ")) {
        ctx.fail(`FAIL ${kept} (${path}) left the upper bank`, text, note);
      }
    }
    const below = "acosh(-2-1e-12*i)";
    const belowNode = compileExpression(below, {});
    const belowReport = ballExactReport(belowNode, {}, { maxNodes: 80_000 });
    const belowText = reportText(belowReport).replace(/\u200b/g, "");
    const belowNote =
      noteFor({
        node: belowNode,
        caption: below,
        mode: "exact",
        value: exactToFloat(belowReport.value),
        text: belowText,
        singular: belowReport.singular,
        touchedLn0: belowReport.touchedLn0,
        nearCut: exactPayload(belowReport).nearCut,
        unverified: belowReport.unverified,
      }) ?? "";
    const belowRef = referenceExpression(below, {});
    if (
      belowReport.unverified ||
      !belowText.includes(" − ") ||
      !(belowRef && belowRef.im < 0) ||
      !belowNote.includes("matches the usual value")
    ) {
      ctx.fail(`FAIL ${below} left the lower bank`, belowText, belowRef, belowNote);
    }
  },
};

export default checkModule;
