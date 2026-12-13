import { entry, type Entry } from "../../../components/calculator/entry";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { V, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A loaded odd power of ln(0) is exp(n · ln(−∞)). ln(−∞) is +∞ + iπ, and the
 * mul word's ln of +∞ drops that angle, so the power printed +∞. Dividing the
 * same infinity by 2 (the inlined square root) dropped it too, and the
 * rotation for +1 then printed a real +∞ for ∞i. Check 245 pins the loaded
 * route. (ln x)^7 is the neighbor odd power, not one of the sweep rows.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}
function shown(node: Node): string {
  const packed = packCircuit(node);
  return cert(reportUnpacked(packed.tokens, packed.root, 80_000).report);
}
function wordOf(source: string): string {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
}
function loaded(source: string, x: string): Node {
  const word = wordOf(source);
  const item: Entry = entry(nodeFromRpn(word.split("")), word, "exact", {}, { x: readScalar(x, "x") });
  return item.target ?? item.node;
}

const checkModule: CheckModule = {
  id: 245,
  weight: 800,
  run(ctx) {
    const rows = [
      ["ln(x)^3", "−∞"],
      ["(ln(x))^3", "−∞"],
      ["exp((ln(x))^3)", "0"],
      ["(ln(x))^5", "−∞"],
      ["(ln(x))^3+1", "−∞"],
      ["(sqrt(ln(x)))^3", "−∞i"],
      ["(ln(x))^2", "∞"],
      ["(ln(x))^7", "−∞"],
    ] as const;
    for (const [source, want] of rows) {
      const typedNode = compileSubmission(source, "0", "2").node;
      const loadedNode = loaded(source, "0");
      const typed = cert(ballExactReport(typedNode, {}, { maxNodes: 80_000 }));
      const word = cert(ballExactReport(loadedNode, {}, { maxNodes: 80_000 }));
      const wired = shown(loadedNode);
      if (typed !== want && !(typed === "refused" && source === "(sqrt(ln(x)))^3")) ctx.fail("FAIL check 245 typed", source, "got", typed, "want", want);
      for (const [route, got] of [["loaded", word], ["loaded-wire", wired]] as const) {
        // A cube plus a finite real passes an (∞, 3π) angle ball that the mixed-infinity rule refuses: safe.
        if (got === "refused" && (source === "(ln(x))^3+1" || source === "(sqrt(ln(x)))^3")) continue;
        if (got !== want) ctx.fail("FAIL check 245", route, source, "got", got, "want", want);
      }
    }
    // Typed sqrt(ln(0))+1 stays unverified. The loaded rotation must keep ∞i.
    const sqrtPlus = "(sqrt(ln(x)))+1";
    const loadedPlus = loaded(sqrtPlus, "0");
    for (const [route, got] of [
      ["loaded", cert(ballExactReport(loadedPlus, {}, { maxNodes: 80_000 }))],
      ["loaded-wire", shown(loadedPlus)],
    ] as const) {
      // The value is 1 + ∞i: a refusal is right, and so is a reading that keeps the 1. "∞i" alone drops it.
      if (got !== "refused" && got !== "1 + ∞i") ctx.fail("FAIL check 245", route, sqrtPlus, "got", got, "want", "refused or 1 + ∞i");
    }
  },
};

export default checkModule;
