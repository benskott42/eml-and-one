import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { reportText, type ExactReport } from "../report";
import type { CheckModule } from "./_types";

/**
 * sqrt of a directed real −∞ (−inf, −(1/0), inf·(−1)) is +∞i.
 * The square-root word had no quarter, so a later product certified a real ∞,
 * a square certified ∞, and exp of the negation certified 0 where there is no limit.
 * Check 241. One neighbor, 2*sqrt(−inf), is the same product with the finite factor on the left.
 */
function textOf(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}

function typed(source: string, x = "0", y = "0"): string {
  return textOf(ballExactReport(compileSubmission(source, x, y).node, {}, { maxNodes: 80_000 }));
}

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
function unary(name: string, arg: Entry): Entry {
  const pressed = pressUnary(name, arg);
  return entry(pressed.node, name, "exact", arg.bound, arg.boundNodes, arg.skipAgreement, pressed.target);
}
function binary(name: string, left: Entry, right: Entry): Entry {
  const pressed = pressBinary(name, left, right);
  return entry(pressed.node, name, "exact", pressed.bound, pressed.boundNodes, pressed.skipAgreement, pressed.target);
}
function keys(item: Entry): string {
  return textOf(ballExactReport(item.target ?? item.node, {}, { maxNodes: 80_000 }));
}

const checkModule: CheckModule = {
  id: 241,
  weight: 2500,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 241", label, "got", got, "want", want);
    };

    const rows = [
      ["sqrt(-inf)*2", "∞i"],
      ["sqrt(-inf)*1", "∞i"],
      ["sqrt(-inf)*pi", "∞i"],
      ["sqrt(-inf)*0.5", "∞i"],
      ["sqrt(-1/0)*2", "∞i"],
      ["sqrt(-(1/0))*2", "∞i"],
      ["sqrt(-inf)*i", "−∞"],
      ["sqrt(-inf)^2", "refused"],
      ["sqrt(-inf)*sqrt(-inf)", "refused"],
      ["sqrt(sqrt(-inf))", "refused"],
      ["exp(-(sqrt(-inf)*2))", "refused"],
      ["1/(1+exp(-(sqrt(-inf)*2)))", "refused"],
      ["exp(-(sqrt(-inf)+0))", "refused"],
      ["exp(i*(sqrt(-inf)*2))", "0"],
      ["exp((sqrt(-inf)*2)^2)", "refused"],
      // Neighbor: the finite factor is on the left. tMul reads the two sides apart.
      ["2*sqrt(-inf)", "∞i"],
    ] as const;
    for (const [source, want] of rows) expect(source, typed(source), want);

    const fields = [
      ["sqrt(-x)*2", "inf", "0", "∞i"],
      ["sqrt(x*(-1))*2", "inf", "0", "∞i"],
      ["sqrt(-1/x)*2", "0", "0", "∞i"],
      ["sqrt(1/x)*2", "-0", "0", "∞i"],
      ["(sqrt(x*y))*(-1)", "1", "-inf", "−∞i"],
      ["sqrt(sqrt(x*y))", "1", "-inf", "refused"],
      ["exp(((sqrt(-x))*2)^2)", "inf", "0", "refused"],
      ["exp(-(sqrt(-x)))", "inf", "0", "refused"],
      ["1/(1+exp(-(sqrt(-x))))", "inf", "0", "refused"],
      ["exp(sqrt(x*y))", "1", "-inf", "refused"],
    ] as const;
    for (const [source, x, y, want] of fields) expect(`${source} x=${x} y=${y}`, typed(source, x, y), want);

    const negativeInfinity = push("-inf");
    const root = unary("sqrt", negativeInfinity);
    const two = push("2");
    const product = binary("mul", root, two);
    expect("keys sqrt(-inf)*2", keys(product), "∞i");
    expect("keys sqrt(-inf)*sqrt(-inf)", keys(binary("mul", root, root)), "refused");
    expect("keys exp(-(sqrt(-inf)*2))", keys(unary("exp", unary("minus", product))), "refused");
    expect("keys exp(i*(sqrt(-inf)*2))", keys(unary("exp", binary("mul", push("i"), product))), "0");
  },
};

export default checkModule;
