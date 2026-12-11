import { entry, type Entry } from "../../../components/calculator/entry";
import { pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { EmlError, V, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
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
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

function app(item: Pick<Entry, "node" | "target">): string {
  return cert(ballExactReport(item.target ?? item.node, {}, { maxNodes: 80_000 }));
}

function shown(item: Pick<Entry, "node" | "target" | "boundNodes">): string {
  const packed = packCircuit(item.target ?? item.node);
  const bound = item.target ? undefined : item.boundNodes;
  const envNodes = bound ? Object.fromEntries(Object.entries(bound).map(([name, node]) => [name, packCircuit(node)])) : undefined;
  return cert(reportUnpacked(packed.tokens, packed.root, 80_000, {}, envNodes).report);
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

const loadedEntry = (source: string, x: string, y: string): Entry | null => {
  const text = wordOf(source);
  if (!text) return null;
  const fields: Record<string, Node> = {};
  if (text.includes("x")) fields.x = readScalar(x, "x");
  if (text.includes("y")) fields.y = readScalar(y, "y");
  return entry(nodeFromRpn(text.split("")), text, "exact", {}, fields);
};

const keyUnary = (op: string, argBuilder: () => Entry): { keys: string; keysWire: string } => {
  try {
    const arg = argBuilder();
    const pressed = pressUnary(op, arg);
    const item = entry(pressed.node, op, "exact", arg.bound, arg.boundNodes, arg.skipAgreement, pressed.target);
    return { keys: app(item), keysWire: shown(item) };
  } catch (err) {
    if (err instanceof EmlError) return { keys: "refused", keysWire: "refused" };
    throw err;
  }
};

const pushScalar = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const loadVar = (text: string): Entry => entry(nodeFromRpn(["x"]), "x", "exact", {}, { x: readScalar(text, "x") });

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
      // The loaded word reads sqrt's cut at x·x = −1, built from a field on the
      // imaginary axis: its gates do not show that zero's sign (check 251), so it refuses.
      ["sqrt(x*x)", "i", "2", "i", "refused"],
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
      // An infinite non-real operand: the gates are ±z (abs(∞i) printed ∞i, and
      // ln of it ∞ + iπ/2), so it refuses. A real ±∞ is still ∞.
      ["abs(inf*i)", "1", "2", "refused", "refused"],
      ["ln(abs((-inf)*i))", "1", "2", "refused", "refused"],
      ["ln(abs(x/y))", "-inf", "i", "refused", "refused"],
      ["abs(-inf)", "1", "2", "∞", "refused"],
      // Signed-zero regressions on abs(min/max) and 0 ± x / 0 − x loaded into x.
      ["-(x)", "abs(min(2,-0))", "2", "−0", "−0"],
      ["0-(x)", "abs(min(-0,-0))", "2", "0", "0"],
      ["0-(x)", "-0", "2", "0", "refused"],
      ["0+(x)", "-0", "2", "0", "refused"],
      ["(x)+0", "-0", "2", "0", "refused"],
    ];
    for (const [source, x, y, wantTyped, wantWord] of rows) {
      expect(`typed ${source} x=${x} y=${y}`, typed(source, x, y), wantTyped);
      const loaded = loadedEntry(source, x, y);
      expect(`loaded ${source} x=${x} y=${y}`, loaded ? app(loaded) : "refused", wantWord);
      expect(`loaded-wire ${source} x=${x} y=${y}`, loaded ? shown(loaded) : "refused", wantWord);
    }

    // Keys route: pressing stack keys on abs(-0) / abs(0*(-1)) / complex abs.
    const keyRows: Array<[string, string, () => Entry, string]> = [
      ["inv", "push abs(-0)", () => pushScalar("abs(-0)"), "∞"],
      ["ln", "push abs(-0)", () => pushScalar("abs(-0)"), "−∞"],
      ["sqrt", "push abs(-0)", () => pushScalar("abs(-0)"), "0"],
      ["minus", "push abs(-0)", () => pushScalar("abs(-0)"), "−0"],
      ["inv", "push abs(0*(-1))", () => pushScalar("abs(0*(-1))"), "∞"],
      ["inv", "load abs(-0)", () => loadVar("abs(-0)"), "∞"],
      ["ln", "load abs(-0)", () => loadVar("abs(-0)"), "−∞"],
      ["inv", "load abs(0*(-1))", () => loadVar("abs(0*(-1))"), "∞"],
      ["inv", "push abs(3+4*i)", () => pushScalar("abs(3+4*i)"), "refused"],
      ["inv", "load abs(3+4*i)", () => loadVar("abs(3+4*i)"), "refused"],
    ];
    for (const [op, label, argBuilder, want] of keyRows) {
      const got = keyUnary(op, argBuilder);
      expect(`keys ${op}(${label})`, got.keys, want);
      expect(`keys-wire ${op}(${label})`, got.keysWire, want);
    }
  },
};

export default checkModule;
