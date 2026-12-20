import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { isolateCircuit, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import type { CheckModule } from "./_types";

/**
 * Zero signs that printed wrong are now refused: asin(i) and its like over an infinity (−0 for 0);
 * ln of a zero with a followed −0i and an unfollowed real sign (no −0i, or +πi for −πi); and on
 * the keys a −0 sum of a complex zero, and a zero certified from a row whose twin lost its type.
 */
const R = "refused";

const cert = (report: ExactReport): string => (report.unverified ? R : reportText(report).replace(/\u200b/g, ""));

const TYPED: [string, string][] = [
  ["asin(i)/inf", R],
  ["asin(2*i)/inf", R],
  ["asin(i)/(-inf)", R],
  ["asinh(i/2)/inf", R],
  ["atan(i/2)/inf", R],
  ["tan(i)/inf", R],
  ["ln((-ln(-1))*0)", R],
  ["ln(exp(-sqrt(-1)*pi/2)*0)", R],
  ["ln((ln(-1)-ln(-1))*(-0))", R],
  // Plain inputs beside them read as before.
  ["i*inf", "∞i"],
  ["inf*i", "∞i"],
  ["ln(0*i)", "−∞"],
  ["ln(i*0)", "−∞"],
  ["ln(0)", "−∞"],
  ["sqrt(-4)", "2i"],
  ["1/0", "∞"],
  ["i*i", "−1"],
];

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const U = (name: string, arg: Entry): Entry => entry(pressUnary(name, arg).node, name, "exact");
const B = (name: string, a: Entry, b: Entry): Entry => entry(pressBinary(name, a, b).node, name, "exact");

/** exp(−i·π), and it times 0. */
const unit = (): Entry => U("exp", B("mul", U("minus", push("i")), push("π")));
const zero = (): Entry => B("mul", unit(), push("0"));
const odd = (): Entry => B("div", U("arcsin", push("i")), push("inf"));

const KEYS: [string, () => Entry][] = [
  ["(-0)+(0/sqrt(-1))", () => B("add", push("-0"), B("div", push("0"), U("sqrt", push("-1"))))],
  ["(exp(-i*pi)*0)-(asin(i)/inf)", () => B("sub", zero(), odd())],
  ["((asin(i)/inf)+(exp(-i*pi)*0))*i", () => B("mul", B("add", odd(), zero()), push("i"))],
  ["((exp(-i*pi)-exp(-i*pi))*(exp(-i*pi)*0))*i", () => B("mul", B("mul", B("sub", unit(), unit()), zero()), push("i"))],
];

const checkModule: CheckModule = {
  id: 336,
  weight: 3000,
  run(ctx) {
    for (const [source, want] of TYPED) {
      const got = isolateCircuit(() => cert(ballExactReport(compileExpression(source, {}), {}, { maxNodes: 100_000 })));
      if (got !== want) ctx.fail("FAIL check 336", source, got, "want", want);
    }
    for (const [label, build] of KEYS) {
      const node: Node = isolateCircuit(() => build().node);
      const got = cert(ballExactReport(node, {}, { maxNodes: 100_000 }));
      if (got !== R) ctx.fail("FAIL check 336 keys", label, got);
    }
  },
};

export default checkModule;
