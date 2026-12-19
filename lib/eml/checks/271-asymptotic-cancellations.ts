import { entry } from "../../../components/calculator/entry";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { nodeFromRpn, V, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Out 5, three families the 960-digit walk refused (check 271).
 *
 * (1+u)^v with |u| tiny and |v| huge is exp of a Taylor ball for v·ln(1+u).
 * 1 − tanh(x) for a proved real x in (100, 1.036×10^16) is 2e^(−2x)/(1+e^(−2x)).
 * Past that limit check 335 prints the scientific tail; a zero would be wrong.
 * (A+b) − A, when both copies of a finite A are the same node, is b.
 *
 * 1 − tanh(1000) is 2·exp(−2000) = 5.153071745922×10^−869.
 */

function shown(report: ExactReport): string {
  return report.unverified ? `REFUSED:${report.ballReason ?? "?"}` : reportText(report).replace(/​/g, "");
}

function both(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: shown(ballExactReport(node, {}, { maxNodes: 200_000 })),
    wire: shown(ballExactReport(unpackCircuit(packed.tokens, packed.root), {}, { maxNodes: 200_000 })),
  };
}

function loaded(source: string, x: string): { app: string; wire: string } {
  const rpn = variableRpnFromNode(compileExpression(source, { x: V("x") }), 100_000);
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  const item = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, { x: readScalar(x, "x") });
  return both(item.target ?? item.node);
}

const checkModule: CheckModule = {
  id: 271,
  weight: 12000,
  run(ctx) {
    const eq = (source: string, want: string) => {
      const got = both(compileExpression(source, {}));
      if (got.app !== want) ctx.fail(`FAIL 271 app ${source} got="${got.app}" want="${want}"`);
      if (got.wire !== want) ctx.fail(`FAIL 271 wire ${source} got="${got.wire}" want="${want}"`);
    };

    const e = "2.718281828459";
    const invE = "0.367879441171";
    for (const k of [100, 300, 1000, 2000]) eq(`(1+10^(-${k}))^(10^${k})`, e);
    eq("(1-10^(-1000))^(10^1000)", invE);
    eq("(1+10^(-1000))^(-(10^1000))", invE);
    eq("(1+10^(-1000)*i)^(10^1000)", "0.540302305868 + 0.841470984808i");
    // Visible at this precision, so the series stays off and the old digits remain.
    eq("(1+10^(-10))^(10^10)", "2.718281828323");
    eq("(1+10^(-3))^(10^3)", "2.716923932236");
    eq("(1+10^(-400))^(10^400)", e);
    eq("(1+0)^(10^1000)", "1");

    eq("1-tanh(20)", "8.496708510583×10^−18");
    eq("1-tanh(400)", "7.335749168355×10^−348");
    eq("1-tanh(1000)", "5.153071745922×10^−869");
    eq("1+tanh(-1000)", "5.153071745922×10^−869");
    eq("1-tanh(10^6)", "2.173819558983×10^−868589");
    eq("1-tanh(10^100)", "8.450995311577×10^−8685889638065036553022578378332101645887940116073331322289075663317292984177415494584498986768634967");
    eq("1-tanh(1000+10^(-300)*i)", "REFUSED:structural:exact-unsure");
    eq("1+tanh(1000)", "REFUSED:structural:exact-unsure");
    eq("tanh(400)", "REFUSED:structural:exact-unsure");
    eq("tanh(10^6)", "REFUSED:structural:exact-unsure");

    eq("(exp(5000)+1)-exp(5000)", "1");
    eq("(exp(5000)+10^(-300))-exp(5000)", "1×10^−300");
    eq("(exp(5000)+(-0))-exp(5000)", "0");
    eq("(exp(5000)+i)-exp(5000)", "i");
    eq("(exp(5000)+pi)-exp(5000)", "3.14159265359");
    eq("(exp(exp(800))+1)-exp(exp(800))", "REFUSED:overflow");
    eq("(exp(5000)+1)-exp(5001)", "−5.099221925887×10^2171");
    eq("(exp(5000)+1)-exp(5000.0000000001)", "−2.967628384172×10^2161");
    // The 960-digit series certifies this tail (check 266). It is no longer the exact-unsure refusal.
    eq("tan(10^(-300))-10^(-300)", "3.333333333333×10^−901");

    const inf = loaded("(x+1)-x", "inf");
    if (inf.app !== "REFUSED:structural:exact-unsure" || inf.wire !== "REFUSED:structural:exact-unsure") {
      ctx.fail(`FAIL 271 loaded (x+1)-x at infinity app="${inf.app}" wire="${inf.wire}"`);
    }
  },
};

export default checkModule;
