import { entry, type Entry } from "../../../components/calculator/entry";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { V, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Annex G sections 7 and 8, and the i·0 word that used to refuse every result.
 *
 * A loaded word refuses only where the result reads the sign of a +0 complex
 * zero (i·0 and the same shapes). 2^(i·0) is 1 and (i·0)·1 is 0. A real +0
 * times or divided by a negative, or negated, is −0; the gates print +0, so
 * that word refuses instead of certifying the wrong sign.
 *
 * (0+0i)·i is −0+(+0)i. The typed product used to certify the promoted +0.
 * It refuses. Certifying that +0 is a wrong answer. i·(+0) stays 0.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}
function ball(node: Node): string {
  return cert(ballExactReport(node, {}, { maxNodes: 80_000 }));
}
function wire(node: Node): string {
  const packed = packCircuit(node);
  return cert(reportUnpacked(packed.tokens, packed.root, 80_000).report);
}
function wordOf(source: string): string {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node, y: V("y") as Node }), 100_000);
  if (!word) throw new Error(`no word for ${source}`);
  return Array.isArray(word) ? word.join("") : word;
}
function loaded(source: string, x: string, y = "2"): Node {
  const word = wordOf(source);
  const fields: Record<string, Node> = {};
  if (word.includes("x")) fields.x = readScalar(x, "x");
  if (word.includes("y")) fields.y = readScalar(y, "y");
  const item: Entry = entry(nodeFromRpn(word.split("")), word, "exact", {}, fields);
  return item.target ?? item.node;
}

const checkModule: CheckModule = {
  id: 233,
  weight: 1500,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 233", label, "got", got, "want", want);
    };
    const both = (label: string, node: Node, want: string) => {
      expect(`${label} ball`, ball(node), want);
      expect(`${label} wire`, wire(node), want);
    };

    // Section 7. i·(+0) is +0. A complex zero times i is not that product.
    const typed = (source: string, want: string) => both(`typed ${source}`, compileExpression(source, {}), want);
    typed("i*0", "0");
    typed("0*i", "0");
    typed("i*(-0)", "refused");
    typed("(-0)*i", "refused");
    typed("(0+0*i)*i", "refused");
    typed("i*(0+0*i)", "refused");
    typed("(i*0)*i", "refused");
    typed("(i*0)*1", "0");
    typed("0*(2*i)", "0");

    // The word at a +0 complex zero. Each of these was refused whole.
    const fields = ["i*0", "0*i", "(i*0)^1", "(i*0)/1", "0/i"] as const;
    const certify = ["2^x", "e^x", "exp(x)", "1^x", "10^x", "x*1", "1*x", "x*x", "x*2", "2*x", "x*e", "x/1", "x/2", "exp(x*x)"] as const;
    const wants: Record<(typeof certify)[number], string> = {
      "2^x": "1",
      "e^x": "1",
      "exp(x)": "1",
      "1^x": "1",
      "10^x": "1",
      "x*1": "0",
      "1*x": "0",
      "x*x": "0",
      "x*2": "0",
      "2*x": "0",
      "x*e": "0",
      "x/1": "0",
      "x/2": "0",
      "exp(x*x)": "1",
    };
    for (const field of fields) {
      for (const source of certify) both(`word ${source} x=${field}`, loaded(source, field), wants[source]);
      // Sign readers stay refused. ln(−0) is not −∞.
      for (const source of ["ln(x)", "1/x", "sqrt(x)", "x^2", "x+1", "-x", "x*i", "x*(-1)"] as const) {
        both(`word ${source} x=${field}`, loaded(source, field), "refused");
      }
    }
    // Compositions and a positive sibling that is not a literal 1 or 2.
    both("word y^x x=i*0 y=2", loaded("y^x", "i*0", "2"), "1");
    both("word x*y x=i*0 y=2", loaded("x*y", "i*0", "2"), "0");
    both("word x/y x=i*0 y=4", loaded("x/y", "i*0", "4"), "0");
    both("word pi^x x=i*0", loaded("pi^x", "i*0"), "1");
    both("word x*pi x=i*0", loaded("x*pi", "i*0"), "0");
    both("word (2^x)*3 x=i*0", loaded("(2^x)*3", "i*0"), "3");
    both("word 2^(x*x) x=i*0", loaded("2^(x*x)", "i*0"), "1");
    both("word cosh(x) x=i*0", loaded("cosh(x)", "i*0"), "1");
    both("word sigma(x) x=i*0", loaded("sigma(x)", "i*0"), "0.5");
    // cos is even. The typed route still refuses; the word's 1 does not read the sign.
    both("word cos(x) x=i*0", loaded("cos(x)", "i*0"), "1");
    expect("typed cos(x) x=i*0", ball(compileSubmission("cos(x)", "i*0", "2").node), "refused");
    // −(i·0) is not the +0 family. Products of it disagree by order, so the word stays refused.
    both("word 2^x x=-(i*0)", loaded("2^x", "-(i*0)"), "refused");
    // Unfiled neighbor of 2^x: the same zero exponent on another positive base.
    both("word 3^x x=i*0", loaded("3^x", "i*0"), "1");

    // Section 8. Real +0. Typed is IEEE. The word refuses where the gates would say +0 for −0.
    const real = (source: string, x: string, y: string, typedWant: string, wordWant: string) => {
      both(`typed ${source} x=${x} y=${y}`, compileSubmission(source, x, y).node, typedWant);
      both(`word ${source} x=${x} y=${y}`, loaded(source, x, y), wordWant);
    };
    real("x*(-1)", "0", "2", "−0", "refused");
    real("-x", "0", "2", "−0", "refused");
    real("x*y", "0", "-1", "−0", "refused");
    real("x*y", "0", "1", "0", "0");
    real("x/y", "0", "-1", "−0", "refused");
    real("x/y", "0", "1", "0", "0");
    real("y/x", "0", "-1", "−∞", "−∞");
    real("y/x", "0", "1", "∞", "∞");
    real("x/(-1)", "0", "2", "−0", "refused");
    real("x/(+1)", "0", "2", "0", "0");
    real("1/x", "0", "2", "∞", "∞");
    real("(-1)/x", "0", "2", "−∞", "−∞");
    real("x*2", "0", "2", "0", "0");
    // A −0 field is still refused, including a positive scale.
    real("x*2", "-0", "2", "−0", "refused");
    real("1/x", "-0", "2", "−∞", "refused");
    // The reciprocal of the dropped sign stays refused, and exp of it is 1.
    real("1/(x*(-1))", "0", "2", "−∞", "refused");
    real("exp(x*(-1))", "0", "2", "1", "1");
    // Unfiled neighbor of x*(−1): another negative integer factor.
    real("x*(-2)", "0", "2", "−0", "refused");
  },
};

export default checkModule;
