import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { nodeFromRpn, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Typed cos(x) at x = 0 refused. The field's integer 0 is the zero program
 * from its own circuit, so it was not the literal zero and i·x was refused.
 * cos of a field's real zero is now cos(0) = 1, before that product is built.
 *
 * A field zero is no literal +0 anywhere else. ln(−4 + x·(−i)) at x = 0 is
 * ln 4 − πi, and treating the field's 0 as the integer 0 certified ln 4 + πi.
 * A typed i·0, 0·i or 0/i builds that same program with no record of which
 * zero it is (0 − 0·i too, and cos(0 − 0i) is 1 + 0i), so cos of one refuses.
 * 0·(−i) is −0i, not the real +0 leaf: ln(−4 + 0·(−i)) read ln 4 + πi.
 * Each row wants the Annex G value or a refusal.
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

function typed(source: string, x: string): { app: string; wire: string } {
  return routes(compileSubmission(source, x, "2", "3").node);
}

function literal(source: string): { app: string; wire: string } {
  return routes(compileExpression(source, {}));
}

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const load = (x: string): Entry => entry(nodeFromRpn(["x"]), "x", "exact", {}, { x: readScalar(x, "x") });
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};

/** Keys sqrt(−4 + i·(x·i)): i·(x·i) at x = 0 is −0, so the value is −2i. */
function keysSqrt(x: string): { app: string; wire: string } {
  const item = unary("sqrt", binary("add", push("-4"), binary("mul", push("i"), binary("mul", load(x), push("i")))));
  return routes(item.target ?? item.node);
}

const checkModule: CheckModule = {
  id: 249,
  weight: 400,
  run(ctx) {
    const rows: Array<[string, { app: string; wire: string }, string | readonly string[]]> = [
      ["typed cos(x) at x=0", typed("cos(x)", "0"), "1"],
      ["typed cos(x) at x=0.0", typed("cos(x)", "0.0"), "1"],
      ["typed cos(x) at x=1-1", typed("cos(x)", "1-1"), "1"],
      ["literal cos(0)", literal("cos(0)"), "1"],
      ["typed cos(x) at x=-0", typed("cos(x)", "-0"), "1"],
      ["typed cos(x) at x=1", typed("cos(x)", "1"), "0.540302305868"],
      ["typed cosh(x) at x=0", typed("cosh(x)", "0"), "1"],
      // cos(i·0) is 1, but the field cannot tell i·0 from 0 − 0·i.
      ["typed cos(x) at x=i*0", typed("cos(x)", "i*0"), ["1", "refused"]],
      ["typed ln(-cos(x)) at x=0-0*i", typed("ln(-cos(x))", "0-0*i"), "refused"],
      ["typed sqrt(-cos(x)) at x=0-0*i", typed("sqrt(-cos(x))", "0-0*i"), ["-i", "refused"]],
      ["typed cos(x) at x=0*(1+i)", typed("cos(x)", "0*(1+i)"), "refused"],
      ["literal cos(0.1+0.2-0.3)", literal("cos(0.1+0.2-0.3)"), "refused"],
      ["literal 0*(1-cos(0))", literal("0*(1-cos(0))"), "refused"],
      // ln(−4 − 0i) = ln 4 − πi.
      ["typed ln(-4+x*(-i)) at x=0", typed("ln(-4+x*(-i))", "0"), "refused"],
      ["typed ln(-4+x*(-i)) at x=0.0", typed("ln(-4+x*(-i))", "0.0"), "refused"],
      ["typed ln(-4+x*(-i)) at x=1-1", typed("ln(-4+x*(-i))", "1-1"), "refused"],
      ["typed ln(-4+x*(-i)) at x=pi-pi", typed("ln(-4+x*(-i))", "pi-pi"), "refused"],
      ["literal ln(-4+0*(-i))", literal("ln(-4+0*(-i))"), "refused"],
      ["literal ln(-4+(-i)*0)", literal("ln(-4+(-i)*0)"), "refused"],
      // An imaginary zero times i is a real zero: ln of it is −∞ + πi or refused.
      ["typed ln(x*i) at x=i*0", typed("ln(x*i)", "i*0"), "refused"],
      ["typed ln(i*x) at x=i*0", typed("ln(i*x)", "i*0"), "refused"],
      ["typed ln(x*i) at x=0*i", typed("ln(x*i)", "0*i"), "refused"],
      ["typed ln(i*x) at x=0*i", typed("ln(i*x)", "0*i"), "refused"],
      ["typed ln(sin(x*i)) at x=i*0", typed("ln(sin(x*i))", "i*0"), "refused"],
      ["typed ln(sin(x*i)) at x=0*i", typed("ln(sin(x*i))", "0*i"), "refused"],
      // sqrt(−4 − 0i) = −2i.
      ["typed sqrt(-4+i*(x+i*x)) at x=i*0", typed("sqrt(-4+i*(x+i*x))", "i*0"), "refused"],
      ["typed sqrt(-4+i*(x*i)) at x=0", typed("sqrt(-4+i*(x*i))", "0"), ["-2i", "refused"]],
      ["keys sqrt(-4+i*(x*i)) at x=0", keysSqrt("0"), ["-2i", "refused"]],
    ];
    for (const [label, got, want] of rows) {
      const ok = (value: string) => (typeof want === "string" ? value === want : want.includes(value));
      if (!ok(got.app)) ctx.fail("FAIL check 249", label, "app", got.app, "want", String(want));
      if (!ok(got.wire)) ctx.fail("FAIL check 249", label, "wire", got.wire, "want", String(want));
    }
  },
};

export default checkModule;
