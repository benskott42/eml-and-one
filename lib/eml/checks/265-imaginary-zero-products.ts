import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { isolateCircuit, nodeFromRpn, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A real times an imaginary zero, and ln of a real zero (the #139 rows).
 *
 * By Annex G a real times an imaginary is imaginary and nothing is promoted, so
 * cos(2)·(i·0) is the imaginary −0i and (0·cos(2))/i is +0i. Each is a zero whatever
 * the grouping or the complex algorithm, and the Typed lattice follows it: the five rows
 * that were refused read 0. The imaginary sign is followed through later arithmetic
 * (check 277): (i·0)² is −0 and 1/(i·0) points along the imaginary axis.
 *
 * ln(−0) is −∞ + πi (clog(−0 + 0i)) and ln(0·(−1)) the same, on every route.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

function routes(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

const typed = (source: string) => routes(compileSubmission(source, "2", "3", "4").node);

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};
/** Rows pushed and pressed inside one circuit, as the route sweep does. */
function keyed(build: () => Entry): { app: string; wire: string } {
  const item = isolateCircuit(build);
  return routes(item.target ?? item.node);
}

/** The word alone, with none of the builders' notes: what a link or a pasted word opens. */
function fresh(source: string): { app: string; wire: string } {
  const word = variableRpnFromNode(compileExpression(source, {}), 100_000);
  return word === null ? { app: "no-word", wire: "no-word" } : routes(nodeFromRpn(word.split("")));
}

const checkModule: CheckModule = {
  id: 265,
  weight: 6000,
  run(ctx) {
    const rows: Array<[string, { app: string; wire: string }, string]> = [];
    const zero = ["cos(2)*((i*0)/1)", "(0*cos(2))/i", "cos(2)*(i*0)", "(0*cos(2))*i", "i*(0*cos(2))", "(-1)*(i*0)", "(-0)*i", "i*(-0)", "(0*(-1))/i", "(i*0)/(-1)", "(-2)*(i*0)*3", "-0.5*(i*0)"];
    for (const source of zero) rows.push([source, typed(source), "0"]);
    // Built on such a zero, Annex G keeps the imaginary sign (check 277).
    const built: Array<[string, string]> = [
      ["cos(2)*(i*0)+1", "1"],
      ["ln(cos(2)*(i*0))", "−∞"],
      ["(cos(2)*(i*0))^2", "−0"],
      ["1/(cos(2)*(i*0))", "∞i"],
      ["sqrt(cos(2)*(i*0)-4)", "−2i"],
      ["asin(cos(2)*(i*0)-2)", "−1.570796326795 − 1.316957896925i"],
      ["cos(2)*(i*0)*i", "0"],
      ["((0*cos(2))/i)^2", "−0"],
    ];
    for (const [source, want] of built) rows.push([source, typed(source), want]);
    // A real zero, positive or negative, is a real: ln of it is on the cut with Im +π, and the rest are unchanged.
    for (const source of ["ln(-0)", "ln((-0))", "ln(0*(-1))"]) rows.push([source, typed(source), "−∞ + 3.14159265359i"]);
    for (const source of ["(ln(0)*i)^3", "((i*(-inf)))^3"]) rows.push([source, typed(source), "∞i"]);
    rows.push(["fresh (ln(0)*i)^3", fresh("(ln(0)*i)^3"), "∞i"]);
    rows.push(["keys cos(2)*(i*0)", keyed(() => binary("mul", unary("cos", push("2")), binary("mul", push("i"), push("0")))), "0"]);
    rows.push(["keys (0*cos(2))/i", keyed(() => binary("div", binary("mul", push("0"), unary("cos", push("2"))), push("i"))), "0"]);
    rows.push(["keys i*(0*cos(2))", keyed(() => binary("mul", push("i"), binary("mul", push("0"), unary("cos", push("2"))))), "0"]);
    rows.push(["keys ln(-0)", keyed(() => unary("ln", push("-0"))), "−∞ + 3.14159265359i"]);
    rows.push(["keys 1/(cos(2)*(i*0))", keyed(() => binary("div", push("1"), binary("mul", unary("cos", push("2")), binary("mul", push("i"), push("0"))))), "∞i"]);
    for (const [name, got, want] of rows) {
      if (got.app !== want || got.wire !== want) ctx.fail("FAIL check 265", name, "got", got.app, got.wire, "want", want);
    }
  },
};

export default checkModule;
