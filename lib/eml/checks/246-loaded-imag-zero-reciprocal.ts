import { entry, type Entry } from "../../../components/calculator/entry";
import { shareTarget } from "../../../components/calculator/shareUrl";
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
 * A loaded word's product of a pure imaginary and a real +0 is an imaginary zero.
 * The div and power gates read that zero as real +0, so 1/(x*y) at (2i, 0)
 * certified ∞. Annex G keeps the product imaginary: the reciprocal is −∞i,
 * and +∞i when the imaginary factor is negative.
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
  id: 246,
  weight: 800,
  run(ctx) {
    const rows = [
      ["1/(x*y)", "2i", "0", "−∞i"],
      ["1/(y*x)", "2i", "0", "−∞i"],
      ["(x*y)^(-1)", "i", "0", "−∞i"],
      ["(x*y)^(-1)", "-i", "0", "∞i"],
      ["(y/x)^(-1)", "i", "0", "∞i"],
      ["(y/x)^(-1)", "-i", "0", "−∞i"],
      ["(x*i)^(-1)", "0", "2", "−∞i"],
      // Neighbor: a real numerator other than 1, same imaginary zero.
      ["2/(x*y)", "2i", "0", "−∞i"],
    ] as const;
    for (const [source, x, y, want] of rows) {
      const typed = cert(ballExactReport(compileSubmission(source, x, y).node, {}, { maxNodes: 80_000 }));
      const node = loaded(source, x, y);
      const word = cert(ballExactReport(node, {}, { maxNodes: 80_000 }));
      const wired = shown(node);
      if (typed !== "refused" && typed !== want) ctx.fail("FAIL check 246 typed", source, x, y, "got", typed, "want", want);
      if (word !== want) ctx.fail("FAIL check 246 loaded", source, x, y, "got", word, "want", want);
      if (wired !== want) ctx.fail("FAIL check 246 loaded-wire", source, x, y, "got", wired, "want", want);
    }
    // 1/(x*y) at y = −0 stays refused. The product's zero sign is not proved.
    const neg = loaded("1/(x*y)", "2i", "-0");
    const negText = cert(ballExactReport(neg, {}, { maxNodes: 80_000 }));
    if (negText !== "refused") ctx.fail("FAIL check 246 neg zero field", negText);
    // i·(+0): the ball product is four signed zeros. Annex G (G.5.1) keeps it the
    // imaginary +0, so the div is −∞i, as at (2i, 0) above. #216 stores that zero as
    // one +0+0i marked imaginary, and the reciprocal reads the factor signs. The div
    // may certify −∞i or refuse; a real ∞ is wrong.
    const four = loaded("1/(x*y)", "i", "0");
    const fourText = cert(ballExactReport(four, {}, { maxNodes: 80_000 }));
    if (fourText !== "refused" && fourText !== "−∞i") ctx.fail("FAIL check 246 four-sign div", fourText);
    // The share link reloads the same word. The headline must survive that route.
    const word = wordOf("1/(x*y)");
    const shared = entry(nodeFromRpn(word.split("")), word, "exact", {}, { x: readScalar("2i", "x"), y: readScalar("0", "y") });
    shared.source = { prog: word };
    shared.fieldTexts = { x: "2i", y: "0" };
    const target = shareTarget(shared, { x: "2i", y: "0", z: "" }, (node) => cert(ballExactReport(node, {}, { maxNodes: 80_000 })));
    if (!target?.prog) ctx.fail("FAIL check 246 share-loaded no link");
    else {
      const opened = entry(nodeFromRpn(target.prog.split("")), target.prog, "exact", {}, {
        x: readScalar(target.xText, "x"),
        y: readScalar(target.yText, "y"),
      });
      const shareText = cert(ballExactReport(opened.target ?? opened.node, {}, { maxNodes: 80_000 }));
      if (shareText !== "−∞i") ctx.fail("FAIL check 246 share-loaded", shareText);
    }
  },
};

export default checkModule;
