import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import type { Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { reportText } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Integer powers of a real pole and of a directed infinity dropped the sign.
 * (−1/0)^3 printed +∞, exp of that printed ∞, and (−∞)^(−1) printed +0.
 * (∞i)^(−2) is the same negative-power rule on another quarter: 1/(−∞) = −0.
 */
function shown(node: Node): string {
  const packed = packCircuit(node);
  const report = reportUnpacked(packed.tokens, packed.root, 80_000, {}).report;
  return (report.unverified ? "refused" : reportText(report)).replace(/\u200b/g, "");
}

const typed = (source: string, x = "2", y = "2") => shown(compileSubmission(source, x, y).node);
const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const pow = (a: string, b: string) => {
  const pressed = pressBinary("pow", push(a), push(b));
  return shown(pressed.target ?? pressed.node);
};

const checkModule: CheckModule = {
  id: 242,
  weight: 1500,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 242", label, "got", got, "want", want);
    };

    expect("(-1/0)^3", typed("(-1/0)^3"), "−∞");
    expect("exp((-1/0)^3)", typed("exp((-1/0)^3)"), "0");
    expect("x^y x=-inf y=-1", typed("x^y", "-inf", "-1"), "−0");
    expect("1/(x^y)", typed("1/(x^y)", "-inf", "-1"), "−∞");
    expect("ln(x^y)", typed("ln(x^y)", "-inf", "-1"), "−∞ + 3.14159265359i");
    expect("(1/(pi-pi)*(-1))^3", typed("(1/(pi-pi)*(-1))^3"), "−∞");
    // Unfiled neighbor: another quarter, same negative integer power.
    expect("(inf*i)^-2", typed("(inf*i)^-2"), "−0");

    expect("(-1/0)^2", typed("(-1/0)^2"), "∞");
    expect("(inf*i)^-1", typed("(inf*i)^-1"), "0");
    expect("(-inf)^(-2)", typed("(-inf)^(-2)"), "0");
    expect("(-inf)^3", typed("(-inf)^3"), "−∞");

    expect("keys (-1/0)^3", pow("-1/0", "3"), "−∞");
    expect("keys (-inf)^(-1)", pow("-inf", "-1"), "−0");
  },
};

export default checkModule;
