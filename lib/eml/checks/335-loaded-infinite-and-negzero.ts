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
 * Loaded words at an infinite field or a −0 field print a value only when the
 * sum, product, or pole is proved. arctan(−i) is −∞i. The lower bank of
 * arctan(−2i), and ln or sqrt of −∞ − 0i, stay refused: the gates would print
 * the other bank. A −0 the word made itself stays refused.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}
function wordOf(source: string): string {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node, y: V("y") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
}
function loaded(source: string, x: string, y = "2"): Node {
  const word = wordOf(source);
  const fields: Record<string, Node> = {};
  if (word.includes("x")) fields.x = readScalar(x, "x");
  if (word.includes("y")) fields.y = readScalar(y, "y");
  const item: Entry = entry(nodeFromRpn(word.split("")), word, "exact", {}, fields);
  return item.target ?? item.node;
}
function both(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

const proved: ReadonlyArray<readonly [string, string, string, string]> = [
  ["arctan(x)", "-i", "2", "−∞i"],
  ["arctan(x)", "i", "2", "∞i"],
  ["arctan(x)", "2i", "2", "1.570796326795 + 0.549306144334i"],
  ["x+1", "i*inf", "2", "1 + ∞i"],
  ["i+x", "1/0", "2", "∞ + i"],
  ["1/x", "-0", "2", "−∞"],
  ["ln(x)", "-0", "2", "−∞ + 3.14159265359i"],
  ["sqrt(x)", "-0", "2", "−0"],
  ["ln(x)", "-inf", "2", "∞ + 3.14159265359i"],
  ["sqrt(x)", "-inf", "2", "∞i"],
  ["x*2", "i*inf", "2", "∞i"],
  ["x*i", "i*inf", "2", "−∞"],
];

const refused: ReadonlyArray<readonly [string, string, string]> = [
  ["arctan(x)", "-2i", "2"],
  ["ln(x)", "-inf-0*i", "2"],
  ["sqrt(x)", "-inf-0*i", "2"],
  ["x-x", "inf", "2"],
  ["x-x", "1/0", "2"],
  ["1/(x*(-1))", "0", "2"],
  ["sin(x)", "-0", "2"],
  ["arctan(x)", "-0", "2"],
];

const checkModule: CheckModule = {
  id: 335,
  weight: 800,
  run(ctx) {
    for (const [source, x, y, want] of proved) {
      const typed = cert(ballExactReport(compileSubmission(source, x, y).node, {}, { maxNodes: 80_000 }));
      const got = both(loaded(source, x, y));
      if (typed !== "refused" && typed !== want) ctx.fail("FAIL check 335 typed", source, x, "got", typed, "want", want);
      if (got.app !== want) ctx.fail("FAIL check 335 loaded", source, x, "got", got.app, "want", want);
      if (got.wire !== want) ctx.fail("FAIL check 335 loaded-wire", source, x, "got", got.wire, "want", want);
    }
    for (const [source, x, y] of refused) {
      const got = both(loaded(source, x, y));
      if (got.app !== "refused") ctx.fail("FAIL check 335 loaded must refuse", source, x, "got", got.app);
      if (got.wire !== "refused") ctx.fail("FAIL check 335 loaded-wire must refuse", source, x, "got", got.wire);
    }
    // The wrong bank is never a certificate.
    const lower = both(loaded("ln(x)", "-inf-0*i"));
    if (lower.app === "∞ + 3.14159265359i" || lower.wire === "∞ + 3.14159265359i") {
      ctx.fail("FAIL check 335 upper bank of ln(-inf-0i)", lower);
    }
    const cut = both(loaded("arctan(x)", "-2i"));
    if (cut.app.includes("−") && cut.app !== "refused") ctx.fail("FAIL check 335 lower atan bank", cut.app);
  },
};

export default checkModule;
