import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { variableRpnFromNode } from "../export";
import { V, evaluateReport, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A loaded program word used to be raw gates, without the notes a typed sum or
 * product gets. At x = 1/0 the words for x + π and x + 1 read −∞i, and at x = i·∞
 * the word for 2x read ∞ where typing reads ∞i. The substituted word now carries
 * those notes where the gates are exactly a known program, so a proved infinite
 * value prints. An indeterminate field (∞ − ∞) stays refused.
 */
function shown(item: Pick<Entry, "node" | "target" | "boundNodes">): string {
  const packed = packCircuit(item.target ?? item.node);
  const bound = item.target ? undefined : item.boundNodes;
  const envNodes = bound ? Object.fromEntries(Object.entries(bound).map(([name, node]) => [name, packCircuit(node)])) : undefined;
  const report = reportUnpacked(packed.tokens, packed.root, 80_000, {}, envNodes).report;
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}

const wordOf = (source: string): string => {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node, y: V("y") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
};
const load = (word: string, fields: Record<string, string>): Entry =>
  entry(
    nodeFromRpn(word.split("")),
    word,
    "exact",
    {},
    Object.fromEntries(Object.entries(fields).map(([name, text]) => [name, readScalar(text, name as "x" | "y")])),
  );

const checkModule: CheckModule = {
  id: 220,
  weight: 2000,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 220", label, "got", got, "want", want);
    };

    const words = ["x+pi", "x-pi", "x+1", "x+i", "x*2", "x*i"].map((source) => [source, wordOf(source)] as const);
    const proved: Record<string, Record<string, string>> = {
      "1/0": { "x+pi": "∞", "x-pi": "∞", "x+1": "∞", "x+i": "∞ + i", "x*2": "∞", "x*i": "∞i" },
      inf: { "x+pi": "∞", "x-pi": "∞", "x+1": "∞", "x+i": "∞ + i", "x*2": "∞", "x*i": "∞i" },
      "-inf": { "x+pi": "−∞", "x-pi": "−∞", "x+1": "−∞", "x+i": "−∞ + i", "x*2": "−∞", "x*i": "−∞i" },
      "ln(0)": { "x+pi": "−∞", "x-pi": "−∞", "x+1": "−∞", "x+i": "−∞ + i", "x*2": "−∞", "x*i": "−∞i" },
      "i*inf": { "x+pi": "3.14159265359 + ∞i", "x-pi": "−3.14159265359 + ∞i", "x+1": "1 + ∞i", "x+i": "∞i", "x*2": "∞i", "x*i": "−∞" },
      "inf+1": { "x+pi": "∞", "x-pi": "∞", "x+1": "∞", "x+i": "∞ + i", "x*2": "∞", "x*i": "∞i" },
      "sqrt(-inf)": { "x+pi": "3.14159265359 + ∞i", "x-pi": "−3.14159265359 + ∞i", "x+1": "1 + ∞i", "x+i": "∞i", "x*2": "∞i", "x*i": "−∞" },
    };
    for (const [x, wants] of Object.entries(proved)) {
      for (const [source, word] of words) expect(`word ${source} x=${x}`, shown(load(word, { x })), wants[source] as string);
    }
    // ∞ − ∞ is indeterminate. The word stays refused.
    for (const [source, word] of words) expect(`word ${source} x=inf-inf`, shown(load(word, { x: "inf-inf" })), "refused");
    // A y field counts too. A later add keeps the infinite sum. ln of that sum is
    // not decided by the word's gates, so it stays refused.
    expect("word x+y y=1/0", shown(load(wordOf("x+y"), { x: "1", y: "1/0" })), "∞");
    const row = load(wordOf("x+1"), { x: "1/0" });
    const one = entry(readScalar("1", "x"), "1", "exact");
    const sum = pressBinary("add", row, one);
    expect("key add after", shown(entry(sum.node, "add", "exact", sum.bound, sum.boundNodes, sum.skipAgreement, sum.target)), "∞");
    const log = pressUnary("ln", row);
    expect("key ln after", shown(entry(log.node, "ln", "exact", row.bound, row.boundNodes, row.skipAgreement, log.target)), "refused");

    // The bare variable is the field itself.
    expect("word x x=1/0", shown(load("x", { x: "1/0" })), "∞");
    // Finite fields still read, including ones float64 cannot hold.
    expect("word x+1 x=2", shown(load(wordOf("x+1"), { x: "2" })), "3");
    for (const x of ["exp(1000)", "10^400", "exp(-inf)", "1/inf"]) {
      if (shown(load(wordOf("x+1"), { x })) === "refused") ctx.fail("FAIL check 220 refused a finite field", x);
    }
    // Float mode keeps its own value.
    const float = evaluateReport(row.target ?? row.node, row.bound ?? {}).value;
    if (float.im !== -Infinity) ctx.fail("FAIL check 220 float value", float.re, float.im);
  },
};

export default checkModule;
