import { entry, type Entry } from "../../../components/calculator/entry";
import { pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { variableRpnFromNode } from "../export";
import { V, evaluateReport, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A loaded program word is raw gates, and the gates do not carry the sign of a zero the
 * way the builders do. At x = −0 the word for 1/x read ∞ where typing reads −∞, exp(1/x)
 * read ∞ for 0, and x/y at y = −0 had the other sign. Exact mode refuses a word that
 * reads a −0 field.
 */
function shown(item: Pick<Entry, "node" | "target" | "boundNodes">): string {
  const packed = packCircuit(item.target ?? item.node);
  const bound = item.target ? undefined : item.boundNodes;
  const envNodes = bound ? Object.fromEntries(Object.entries(bound).map(([name, node]) => [name, packCircuit(node)])) : undefined;
  const report = reportUnpacked(packed.tokens, packed.root, 80_000, {}, envNodes).report;
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

const typed = (source: string, x: string, y: string) => shown({ node: compileSubmission(source, x, y).node });
const wordOf = (source: string): string => {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node, y: V("y") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
};
const load = (source: string, x: string, y = "2"): Entry => {
  const word = wordOf(source);
  const fields: Record<string, Node> = {};
  if (word.includes("x")) fields.x = readScalar(x, "x");
  if (word.includes("y")) fields.y = readScalar(y, "y");
  return entry(nodeFromRpn(word.split("")), word, "exact", {}, fields);
};

const checkModule: CheckModule = {
  id: 223,
  weight: 2000,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 223", label, "got", got, "want", want);
    };

    // [source, x, y, typed answer]. The word's own reading differed from it.
    const rows = [
      ["1/x", "-0", "2", "−∞"],
      ["1/x", "-0.0", "2", "−∞"],
      ["1/x", "-sin(0)", "2", "−∞"],
      ["y/x", "-0", "3", "−∞"],
      ["exp(1/x)", "-0", "2", "0"],
      ["x^y", "-0", "-1", "−∞"],
      ["x/y", "-i", "-0", "∞i"],
      ["x*2", "-0", "2", "−0"],
    ] as const;
    for (const [source, x, y, want] of rows) {
      expect(`typed ${source} x=${x} y=${y}`, typed(source, x, y), want);
      expect(`word ${source} x=${x} y=${y}`, shown(load(source, x, y)), "refused");
    }
    // A later key on the row stays refused.
    const row = load("1/x", "-0");
    const log = pressUnary("exp", row);
    expect("key exp after", shown(entry(log.node, "exp", "exact", row.bound, row.boundNodes, row.skipAgreement, log.target)), "refused");

    // The bare variable is the field itself, and a key on it is the typed key.
    const bare = load("x", "-0");
    expect("word x x=-0", shown(bare), "−0");
    const inv = pressUnary("inv", bare);
    expect("key 1/x on the loaded x", shown(entry(inv.node, "inv", "exact", bare.bound, bare.boundNodes, bare.skipAgreement, inv.target)), "−∞");
    // +0 still reads, and so does a nonzero field float64 shows as −0.
    expect("word 1/x x=0", shown(load("1/x", "0")), "∞");
    expect("word 1/x x=-10^(-400)", shown(load("1/x", "-10^(-400)")), "−1×10^400");
    // Float mode keeps its own value.
    const float = evaluateReport(row.target ?? row.node, row.bound ?? {}).value;
    if (float.re !== Infinity) ctx.fail("FAIL check 223 float value", float.re, float.im);
  },
};

export default checkModule;
