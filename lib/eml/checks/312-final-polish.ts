import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { isolateCircuit, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Final polish recoveries (check 312):
 * - Quotients by finite real atan(±inf) / atan(±10^400) = ±π/2 where the numerator has both parts
 *   proved nonzero ((1+i)/atan(inf), (1+i)/atan(-inf), (1+i)/atan(10^400), (1+i)/atan(-10^400)) or
 *   where the denominator is positive +π/2 and the numerator is C(pos, +0) ((1+0*i)/atan(10^400),
 *   (1+0*i)/atan(inf)) certify on typed, wire, keys, and keys-wire.
 * - Negative-denominator signed-zero cases ((2+0*i)/atan(-exp(800)), ln((2+0*i)/atan(-10^400)),
 *   sqrt((exp(800)+0*i)/atan(-exp(800)))) and off-axis infinity quotients ((ln(ln(0)))/(3-2*i))
 *   stay safely refused.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}

function routes(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

const literal = (source: string): { app: string; wire: string } => routes(compileExpression(source, {}));

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const p1 = (name: string, a: Entry): Entry => {
  const r = pressUnary(name, a);
  return entry(r.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, r.target);
};
const p2 = (name: string, a: Entry, b: Entry): Entry => {
  const r = pressBinary(name, a, b);
  return entry(r.node, name, "exact", r.bound, r.boundNodes, r.skipAgreement, r.target);
};
const keyed = (build: () => Entry): { app: string; wire: string } => {
  const item = isolateCircuit(build);
  return routes(item.target ?? item.node);
};

const checkModule: CheckModule = {
  id: 312,
  weight: 200,
  run(ctx) {
    const rows: Array<[string, { app: string; wire: string }, string]> = [
      ["literal (1+0*i)/atan(10^400)", literal("(1+0*i)/atan(10^400)"), "0.636619772368"],
      ["literal (1+0*i)/atan(inf)", literal("(1+0*i)/atan(inf)"), "0.636619772368"],
      ["literal (1+i)/atan(inf)", literal("(1+i)/atan(inf)"), "0.636619772368 + 0.636619772368i"],
      ["literal (1+i)/atan(-inf)", literal("(1+i)/atan(-inf)"), "−0.636619772368 − 0.636619772368i"],
      ["literal (1+i)/atan(10^400)", literal("(1+i)/atan(10^400)"), "0.636619772368 + 0.636619772368i"],
      ["literal (1+i)/atan(-10^400)", literal("(1+i)/atan(-10^400)"), "−0.636619772368 − 0.636619772368i"],
      // Guards that must stay refused
      ["literal (2+0*i)/atan(-exp(800))", literal("(2+0*i)/atan(-exp(800))"), "refused"],
      ["literal ln((2+0*i)/atan(-10^400))", literal("ln((2+0*i)/atan(-10^400))"), "refused"],
      ["literal (ln(ln(0)))/(3-2*i)", literal("(ln(ln(0)))/(3-2*i)"), "refused"],
      // Keys parity
      [
        "keys (1+0*i)/atan(10^400)",
        keyed(() => p2("div", p2("add", push("1"), p2("mul", push("0"), push("i"))), p1("arctan", p2("pow", push("10"), push("400"))))),
        "0.636619772368",
      ],
      [
        "keys (1+i)/atan(inf)",
        keyed(() => p2("div", p2("add", push("1"), push("i")), p1("arctan", push("inf")))),
        "0.636619772368 + 0.636619772368i",
      ],
      [
        "keys (1+i)/atan(-inf)",
        keyed(() => p2("div", p2("add", push("1"), push("i")), p1("arctan", p1("minus", push("inf"))))),
        "−0.636619772368 − 0.636619772368i",
      ],
      [
        "keys (2+0*i)/atan(-exp(800))",
        keyed(() => p2("div", p2("add", push("2"), p2("mul", push("0"), push("i"))), p1("arctan", p1("minus", p1("exp", push("800")))))),
        "refused",
      ],
    ];
    for (const [label, got, want] of rows) {
      if (got.app !== want) ctx.fail("FAIL check 312", label, "app", got.app, "want", want);
      if (got.wire !== want) ctx.fail("FAIL check 312", label, "wire", got.wire, "want", want);
    }
  },
};

export default checkModule;
