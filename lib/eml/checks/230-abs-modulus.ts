import { entry, type Entry } from "../../../components/calculator/entry";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { variableRpnFromNode } from "../export";
import { EmlError, V, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * abs lowered to √(z·z), and that principal square root is ±z. A complex value
 * the range does not prove was certified as that complex number: abs(1/(−i))
 * read i, abs(x) at 3+4i read 3+4i, abs((−i)^0.5) read 0.707−0.707i. Each row
 * is the real modulus, or the refusal a proved imaginary part already gave.
 * sqrt(x·x) is a different shape and stays the principal square root.
 * A composition keeps the modulus when the word reads it, and refuses when the
 * only other reading is ±z. These rows were wrong certificates.
 */
function shown(item: Pick<Entry, "node" | "target" | "boundNodes">): string {
  const packed = packCircuit(item.target ?? item.node);
  const bound = item.target ? undefined : item.boundNodes;
  const envNodes = bound ? Object.fromEntries(Object.entries(bound).map(([name, node]) => [name, packCircuit(node)])) : undefined;
  const report = reportUnpacked(packed.tokens, packed.root, 80_000, {}, envNodes).report;
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

const typed = (source: string, x: string, y: string): string => {
  try {
    return shown({ node: compileSubmission(source, x, y).node });
  } catch (err) {
    if (err instanceof EmlError) return "refused";
    throw err;
  }
};

const wordOf = (source: string): string | null => {
  try {
    return variableRpnFromNode(compileExpression(source, { x: V("x") as Node, y: V("y") as Node }), 100_000);
  } catch (err) {
    if (err instanceof EmlError) return null;
    throw err;
  }
};

const word = (source: string, x: string, y: string): string => {
  const text = wordOf(source);
  if (!text) return "refused";
  const fields: Record<string, Node> = {};
  if (text.includes("x")) fields.x = readScalar(x, "x");
  if (text.includes("y")) fields.y = readScalar(y, "y");
  return shown(entry(nodeFromRpn(text.split("")), text, "exact", {}, fields));
};

const checkModule: CheckModule = {
  id: 230,
  weight: 2000,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 230", label, "got", got, "want", want);
    };
    const rows: [string, string, string, string, string][] = [
      ["abs(1/(-i))", "1", "2", "1", "1"],
      ["abs((-i)^0.5)", "1", "2", "1", "1"],
      ["abs(1/x)", "i", "2", "refused", "1"],
      ["abs(1/x)", "-i", "2", "1", "1"],
      ["abs(x)", "3+4*i", "2", "refused", "5"],
      ["abs(x)", "i", "2", "refused", "1"],
      ["abs(x)", "-i", "2", "refused", "1"],
      ["abs(x^y)", "-10^(-300)", "0.5", "1×10^−150", "1×10^−150"],
      ["abs(x^y)", "-10^(-300)", "-0.5", "1×10^150", "1×10^150"],
      ["abs(x^y)", "-i", "-1", "refused", "1"],
      ["abs(x^y)", "-i", "3", "refused", "1"],
      ["abs(x^y)", "-i", "0.5", "1", "1"],
      ["abs(x^y)", "-i", "-0.5", "1", "1"],
      ["abs(-3)", "1", "2", "3", "3"],
      ["abs(x)", "-3", "2", "3", "3"],
      ["abs(i)", "1", "2", "refused", "refused"],
      ["abs(3+4*i)", "1", "2", "refused", "refused"],
      ["sqrt(x*x)", "i", "2", "i", "i"],
      ["sqrt(i*i)", "1", "2", "i", "i"],
      ["abs(abs((-8)^(1/3))-1)", "1", "2", "1", "1"],
      ["abs(abs((1+i)^2/2)-1)", "1", "2", "refused", "refused"],
      ["abs(abs((1+i)^2/2))", "1", "2", "1", "1"],
      ["abs(abs((-8)^(1/3))+i)", "1", "2", "2.2360679775", "2.2360679775"],
      ["abs(abs(x)-1)", "1+i", "2", "refused", "0.414213562373"],
      ["abs(abs(x)-1)", "-1+i", "2", "refused", "0.414213562373"],
      ["abs(abs(x)-1)", "1-i", "2", "refused", "0.414213562373"],
      ["abs(abs(x)-1)", "3+4*i", "2", "refused", "4"],
      ["abs(x)+i", "3+4*i", "2", "refused", "refused"],
      ["abs(x)-1", "3+4*i", "2", "refused", "refused"],
      ["abs(x)+1", "3+4*i", "2", "refused", "refused"],
      ["abs(x)*i", "3+4*i", "2", "refused", "refused"],
      ["atan(abs(x))", "3+4*i", "2", "refused", "refused"],
      ["sin(abs(x))", "3+4*i", "2", "refused", "refused"],
      ["asin(1/abs(x))", "3+4*i", "2", "refused", "refused"],
      ["ln(abs(x)-5)", "3+4*i", "2", "refused", "refused"],
      ["ln(abs(x)-5)", "1+i", "2", "refused", "refused"],
      ["sqrt(abs(x)-5)", "3+4*i", "2", "refused", "refused"],
      ["abs(1/(-i))+1", "1", "2", "refused", "refused"],
      ["abs(abs(1/(-i))-1)", "1", "2", "0", "0"],
      ["abs(abs(1/(-i))+i)", "1", "2", "1.414213562373", "1.414213562373"],
      ["abs(abs(x)-abs(y))", "10^400", "10^400*i", "refused", "refused"],
      ["abs(-0)", "1", "2", "0", "0"],
      ["abs((-0))", "1", "2", "0", "0"],
    ];
    for (const [source, x, y, wantTyped, wantWord] of rows) {
      expect(`typed ${source} x=${x} y=${y}`, typed(source, x, y), wantTyped);
      expect(`word ${source} x=${x} y=${y}`, word(source, x, y), wantWord);
    }
  },
};

export default checkModule;
