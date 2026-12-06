import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { nodeFromRpn } from "../node";
import { reportUnpacked } from "../packed-eval";
import { reportText } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Two key-only wrong signs.
 *
 * The inv key built the raw quotient. That word prints an unsigned 0 over a
 * real infinity, so 1/(−∞) certified +0 while typing 1/x certified −0, and the
 * next reciprocal flipped. 1/ln(0) is the same reciprocal and was not a
 * separate sweep row.
 *
 * Each key press also rebuilds π. π − π is then two circuits. Once an earlier
 * row has raised the working precision, the ball only bounds that difference,
 * and (1/(π−π)·(−1))·2 certifies +∞. The rows above run first so this case
 * sees that precision. A fresh process still cancelled the two circuits.
 */
function shown(item: Pick<Entry, "node" | "target">): string {
  const node = item.target ?? item.node;
  const packed = packCircuit(node);
  const report = reportUnpacked(packed.tokens, packed.root, 80_000).report;
  const wire = report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
  const ball = ballExactReport(node, {}, { maxNodes: 80_000 });
  const screen = ball.unverified ? "refused" : reportText(ball).replace(/\u200b/g, "");
  if (wire !== screen) return `split wire=${wire} screen=${screen}`;
  return screen;
}

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const load = (name: "x" | "y", text: string): Entry =>
  entry(nodeFromRpn([name]), name, "exact", {}, { [name]: readScalar(text, name) });
const unary = (name: string, arg: Entry): Entry => {
  const pressed = pressUnary(name, arg);
  return entry(pressed.node, name, "exact", arg.bound, arg.boundNodes, arg.skipAgreement, pressed.target);
};
const binary = (name: string, x: Entry, y: Entry): Entry => {
  const pressed = pressBinary(name, x, y);
  return entry(pressed.node, name, "exact", pressed.bound, pressed.boundNodes, pressed.skipAgreement, pressed.target);
};

const checkModule: CheckModule = {
  id: 243,
  weight: 400,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 243", label, "got", got, "want", want);
    };

    const negInf = load("x", "-inf");
    const inv = unary("inv", negInf);
    expect("keys 1/x x=-inf", shown(inv), "−0");
    expect("keys push -inf inv", shown(unary("inv", push("-inf"))), "−0");
    expect("typed 1/x x=-inf", shown({ node: compileSubmission("1/x", "-inf", "2").node }), "−0");
    expect("keys 1/(1/x) x=-inf", shown(unary("inv", inv)), "−∞");
    expect("keys (1/x)^(-1) x=-inf", shown(binary("pow", inv, push("-1"))), "−∞");
    expect("keys y/(1/x) x=-inf y=2", shown(binary("div", load("y", "2"), inv)), "−∞");

    for (const [x, y] of [
      ["1e-300", "-inf"],
      ["inf", "-1"],
    ] as const) {
      const reciprocal = unary("inv", binary("mul", load("x", x), load("y", y)));
      expect(`keys (1/(x*y))^(-1) x=${x} y=${y}`, shown(binary("pow", reciprocal, push("-1"))), "−∞");
    }

    // Same directed −∞ as −inf, not filed on its own. 1/+∞ stays +0.
    expect("keys 1/ln(0)", shown(unary("inv", push("ln(0)"))), "−0");
    expect("keys 1/inf", shown(unary("inv", push("inf"))), "0");

    const diff = binary("sub", push("pi"), push("pi"));
    const pole = binary("mul", unary("inv", diff), push("-1"));
    expect("keys pi-pi", shown(diff), "0");
    expect("keys (1/(pi-pi)*(-1))*2", shown(binary("mul", pole, push("2"))), "−∞");
    expect("keys (1/(pi-pi)*(-1))*(-1)", shown(binary("mul", pole, push("-1"))), "∞");
    expect(
      "typed (1/(pi-pi)*(-1))*2",
      shown({ node: compileSubmission("(1/(pi-pi)*(-1))*2", "2", "2").node }),
      "−∞",
    );

    // πi − πi is +0i, and 1/(+0i) is −∞i. Folding it to a real +0 certified +∞.
    const imagDiff = binary("sub", binary("mul", push("pi"), push("i")), binary("mul", push("pi"), push("i")));
    expect("keys 1/(pi*i-pi*i)", shown(unary("inv", imagDiff)), "refused");
  },
};

export default checkModule;
