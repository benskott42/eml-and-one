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
 * A loaded word rebuilds a zero without the sign the typed builders keep.
 * 1/(x*(−1)) at 0, exp of that, and 1/(x*y) at (0, −1) certified the opposite
 * infinity. sqrt(x*y) at (0, −1) certified +0 where typing certifies −0.
 * The loaded route refuses, or it prints the typed text. It does not print the other sign.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}
function shown(node: Node): string {
  const packed = packCircuit(node);
  return cert(reportUnpacked(packed.tokens, packed.root, 80_000).report);
}
function wordOf(source: string): string {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node, y: V("y") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
}
function loaded(source: string, x: string, y: string): Node {
  const word = wordOf(source);
  const fields: Record<string, Node> = {};
  if (word.includes("x")) fields.x = readScalar(x, "x");
  if (word.includes("y")) fields.y = readScalar(y, "y");
  const item: Entry = entry(nodeFromRpn(word.split("")), word, "exact", {}, fields);
  return item.target ?? item.node;
}

const checkModule: CheckModule = {
  id: 229,
  weight: 800,
  run(ctx) {
    const rows = [
      ["1/(x*(-1))", "0", "2", "−∞", "∞"],
      ["exp(1/(x*(-1)))", "0", "2", "0", "∞"],
      ["1/(x*y)", "0", "-1", "−∞", "∞"],
      ["sqrt(x*y)", "0", "-1", "−0", "0"],
    ] as const;
    for (const [source, x, y, typedWant, opposite] of rows) {
      const typedNode = compileSubmission(source, x, y).node;
      const loadedNode = loaded(source, x, y);
      const typed = cert(ballExactReport(typedNode, {}, { maxNodes: 80_000 }));
      const word = cert(ballExactReport(loadedNode, {}, { maxNodes: 80_000 }));
      const wired = shown(loadedNode);
      if (typed !== typedWant) ctx.fail("FAIL check 229 typed", source, "got", typed, "want", typedWant);
      for (const [route, got] of [["loaded", word], ["loaded-wire", wired]] as const) {
        if (got !== "refused" && got !== typedWant) ctx.fail("FAIL check 229", route, source, "got", got, "want refused or", typedWant);
        if (got === opposite) ctx.fail("FAIL check 229 opposite sign", route, source, got);
      }
    }
  },
};

export default checkModule;
