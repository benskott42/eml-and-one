import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { isolateCircuit, nodeFromRpn, type Node, V } from "../node";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Words and keys that read a cut (v1.3.1 limitations, the word group).
 *
 * An odd power of a −0i value is −0i too: (−e^(−50) − 0i)^3 is −e^(−150) − 0i, so its
 * ln is on the lower bank. The cube's type was dropped, and ln read the upper bank.
 *
 * A loaded word whose constant is the field's own node, such as the 2 in asin(x·1) at
 * x = 2, was read once with that node taken as the field, and the cut it reads (casin
 * of 2 + 0i is 1.5708 + 1.3170i, the gates gave −1.3170i) was not seen. A field the
 * walk cannot tell from a constant is now read again with a private leaf.
 *
 * A pasted word is its gates, and a bank-built word carries its bank in them: a fresh
 * paste of the word of sqrt(−4 − 0i) reads −2i.
 *
 * The keys: 1/ln(i·0) pushes the shared −0 leaf, and its press type (an unknown complex
 * zero) was read by a later −0 key, so ln((−0 + 2i)²) read the upper bank after that
 * press and was refused in a fresh session. The answer is the same in both now.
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

const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};

/** Rows pushed and pressed inside one circuit, as the route sweep does. */
const keyed = (build: () => Entry): { app: string; wire: string } => {
  const item = isolateCircuit(build);
  return routes(item.target ?? item.node);
};
const imagZeroKey = (): Entry => binary("mul", push("i"), push("0"));
const overLn = (num: string, arg: () => Entry): { app: string; wire: string } => keyed(() => binary("div", push(num), unary("ln", arg())));

function loaded(source: string, x: string): { app: string; wire: string } {
  const rpn = variableRpnFromNode(compileExpression(source, { x: V("x") }), 100_000);
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  const item = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, { x: readScalar(x, "x") });
  return routes(item.target ?? item.node);
}


const checkModule: CheckModule = {
  id: 262,
  weight: 300,
  run(ctx) {
    const R = "refused";
    const pasted = (source: string): { app: string; wire: string } => {
      const rpn = variableRpnFromNode(compileExpression(source, {}), 100_000);
      if (rpn === null) return { app: "no-word", wire: "no-word" };
      return routes(nodeFromRpn(Array.isArray(rpn) ? rpn : rpn.split("")));
    };
    const squareKey = (): Entry => unary("ln", unary("sqr", binary("add", push("-0"), binary("mul", push("2"), push("i")))));
    const fresh = keyed(squareKey);
    // The presses that left a shared leaf typed before.
    overLn("1", imagZeroKey);
    overLn("-1", imagZeroKey);
    keyed(() => binary("div", push("1"), binary("mul", push("2"), unary("ln", imagZeroKey()))));
    const afterHistory = keyed(squareKey);
    if (fresh.app !== afterHistory.app || fresh.wire !== afterHistory.wire) ctx.fail("FAIL check 262 keys history", fresh, afterHistory);
    const lowerCube = ["−149 − 3.14159265359i", R];
    const rows: Array<[string, { app: string; wire: string }, string | readonly string[]]> = [
      ["keys ln((-0+2*i)^2) fresh", fresh, ["1.38629436112 − 3.14159265359i", R]],
      ["keys ln((-0+2*i)^2) after i*0", afterHistory, ["1.38629436112 − 3.14159265359i", R]],
      ["literal ln((-exp(-50)-0*i)^3)+1", literal("ln((-exp(-50)-0*i)^3)+1"), lowerCube],
      ["typed ln(x^3)+1 at -exp(-50)-0*i", typed("ln(x^3)+1", "-exp(-50)-0*i"), lowerCube],
      ["literal ln((-exp(-50)-0*i)^5)+1", literal("ln((-exp(-50)-0*i)^5)+1"), ["−249 − 3.14159265359i", R]],
      ["literal ln((-exp(-50)-0*i)^4)+1", literal("ln((-exp(-50)-0*i)^4)+1"), ["−199", R]],
      ["literal ln((-exp(-50)+0*i)^3)+1", literal("ln((-exp(-50)+0*i)^3)+1"), ["−149 + 3.14159265359i", R]],
      ["literal ln((-4-0*i)^3)", literal("ln((-4-0*i)^3)"), ["4.15888308336 − 3.14159265359i", R]],
      ["keys ln((-e^-50-0*i)^3)+1", keyed(() => binary("add", unary("ln", binary("pow", binary("sub", unary("minus", unary("exp", push("-50"))), binary("mul", push("0"), push("i"))), push("3"))), push("1"))), lowerCube],
      ["loaded asin(x*1) at 2", loaded("asin(x*1)", "2"), ["1.570796326795 + 1.316957896925i", R]],
      ["loaded asin(1*x) at 2", loaded("asin(1*x)", "2"), ["1.570796326795 + 1.316957896925i", R]],
      ["loaded asin(x*2) at 2", loaded("asin(x*2)", "2"), ["1.570796326795 + 2.063437068896i", R]],
      ["loaded asin(x) at 2", loaded("asin(x)", "2"), ["1.570796326795 + 1.316957896925i", R]],
      ["loaded sqrt(-x-1) at 3+0*i", loaded("sqrt(-x-1)", "3+0*i"), ["−2i", R]],
      ["loaded sqrt(-x-1) at 3-0*i", loaded("sqrt(-x-1)", "3-0*i"), ["2i", R]],
      ["loaded sqrt(-x-2) at 5+0*i", loaded("sqrt(-x-2)", "5+0*i"), ["−2.645751311065i", R]],
      ["loaded sqrt(-x-0*i) at 2", loaded("sqrt(-x-0*i)", "2"), ["−1.414213562373i", R, "no-word"]],
      ["loaded sqrt(-x+0*i) at 2", loaded("sqrt(-x+0*i)", "2"), ["1.414213562373i", R, "no-word"]],
      ["loaded asin(x*1) at 0.5", loaded("asin(x*1)", "0.5"), ["0.523598775598", R]],
      ["loaded x*2 at 2", loaded("x*2", "2"), "4"],
      ["loaded exp(x) at 2", loaded("exp(x)", "2"), "7.389056098931"],
      ["loaded 1/x at 2", loaded("1/x", "2"), "0.5"],
      ["pasted sqrt(-4-0*i)", pasted("sqrt(-4-0*i)"), ["−2i", R]],
      ["pasted ln(-4-0*i)", pasted("ln(-4-0*i)"), ["1.38629436112 − 3.14159265359i", R]],
      ["pasted asin(2-0*i)", pasted("asin(2-0*i)"), ["1.570796326795 − 1.316957896925i", R]],
      ["pasted asin(2)", pasted("asin(2)"), ["1.570796326795 + 1.316957896925i", R]],
      ["pasted sqrt(-4)", pasted("sqrt(-4)"), ["2i", R]],
    ];
    for (const [label, got, want] of rows) {
      const ok = (value: string) => (typeof want === "string" ? value === want : want.includes(value));
      if (!ok(got.app)) ctx.fail("FAIL check 262", label, "app", got.app, "want", String(want));
      if (!ok(got.wire)) ctx.fail("FAIL check 262", label, "wire", got.wire, "want", String(want));
    }
  },
};

export default checkModule;
