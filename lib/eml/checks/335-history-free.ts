import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { isolateCircuit, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportText } from "../report";
import type { CheckModule } from "./_types";

/**
 * An answer does not depend on what was computed before it: the typed −0 leaf used to outlive its
 * expression and carry that expression's marks. And the wrong key values that a fresh page printed
 * once the history was gone are refused.
 */
const R = "refused";

const cert = (node: Node): string => {
  const report = ballExactReport(node, {}, { maxNodes: 100_000 });
  return report.unverified ? R : reportText(report).replace(/\u200b/g, "");
};

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const U = (name: string, arg: Entry): Entry => entry(pressUnary(name, arg).node, name, "exact");
const B = (name: string, a: Entry, b: Entry): Entry => entry(pressBinary(name, a, b).node, name, "exact");
const neg = (text: string): Entry => U("minus", push(text));

/** exp(−i·π)·(z): a zero, or −1 when z is null, whose imaginary sign the gates do not hold. */
const unit = (): Entry => U("exp", B("mul", neg("i"), push("π")));
const zero = (): Entry => B("add", B("mul", unit(), push("0")), push("0"));
const lnDiff = (): Entry => B("sub", U("ln", neg("1")), U("ln", neg("1")));

const KEYS: [string, () => Entry][] = [
  ["sqrt((exp(-i*pi)*0+0)-4)", () => U("sqrt", B("sub", zero(), push("4")))],
  ["((exp(-i*pi)*0+0)-1)^0.5", () => B("pow", B("sub", zero(), push("1")), push("0.5"))],
  ["atanh((exp(-i*pi)*0+0)+2)", () => U("artanh", B("add", zero(), push("2")))],
  ["(exp(-i*pi)*(-0))*i", () => B("mul", B("mul", unit(), neg("0")), push("i"))],
  ["ln((0/sqrt(-1))+(-0))", () => U("ln", B("add", B("div", push("0"), U("sqrt", neg("1"))), neg("0")))],
  ["ln((ln(-1)-ln(-1))*(-0))", () => U("ln", B("mul", lnDiff(), neg("0")))],
  ["ln((exp(-i*pi)*(-0))*(-1))", () => U("ln", B("mul", B("mul", unit(), neg("0")), neg("1")))],
  ["(ln(0*i)/(-0))*(-1)", () => B("mul", B("div", U("ln", B("mul", push("0"), push("i"))), neg("0")), neg("1"))],
];

/** Typed rows that must read the same whatever came before. */
const PLAIN: [string, string][] = [
  ["ln((exp(-i*pi)*0-0)^2)", "−∞"],
  ["ln(0)", "−∞"],
  ["sqrt(-4)", "2i"],
];

const module_: CheckModule = {
  id: 335,
  weight: 3000,
  run({ fail }) {
    const typed = (source: string): string => isolateCircuit(() => cert(compileExpression(source, {})));
    const [first, expected] = PLAIN[0]!;
    // The keys i, arcsin, ∞, ÷, 2, ×, then the typed row, in one process.
    cert(B("mul", B("div", U("arcsin", push("i")), push("inf")), push("2")).node);
    const after = typed(first);
    if (after !== expected) fail("335: history changed a reading", { first, after, expected });
    for (const [label, build] of KEYS) {
      const got = cert(build().node);
      if (got !== R) fail("335: key row certified a wrong value", { label, got });
    }
    for (const [source, want] of PLAIN) {
      const got = typed(source);
      if (got !== want) fail("335: plain row changed", { source, got, want });
    }
  },
};

export default module_;
