import { entry, type Entry } from "../../../components/calculator/entry";
import { screenReading, type ExactEngine } from "../../../components/calculator/exactEngine";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { isolateCircuit, nodeFromRpn, type Node, V } from "../node";
import { compileExpression } from "../parse";
import { exactPayload, reportText, type ExactReport } from "../report";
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
 * Products of a literal 0 keep main's folding: 0·(1/i) still prints 0, and
 * the word exported for ln(0·(−i)) is the folded one, which reads −∞. The raw
 * product word read −∞ − iπ/2 there (truth −∞ − 0i).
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

function keysUnary(op: string, x: string): { app: string; wire: string } {
  const item = unary(op, load(x));
  return routes(item.target ?? item.node);
}

function loaded(source: string, x: string): { app: string; wire: string } {
  const rpn = variableRpnFromNode(compileExpression(source, { x: V("x") }), 100_000);
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  const item = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, { x: readScalar(x, "x") });
  return routes(item.target ?? item.node);
}

const engine: ExactEngine = { ballExactReport, exactPayload };
const screen = (node: Node) => {
  const text = screenReading(engine, node, "exact").replace(/​/g, "");
  return text === "unverified" ? "refused" : text;
};

/** The word a loaded or shared entry exports, read in a fresh circuit (app) and as a loaded entry (wire column). */
function word(source: string): { app: string; wire: string } {
  const rpn = variableRpnFromNode(compileExpression(source, { x: V("x"), y: V("y"), z: V("z") }), 100_000);
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  const loaded = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, {});
  return { app: screen(isolateCircuit(() => nodeFromRpn(tokens))), wire: screen(loaded.target ?? loaded.node) };
}

const checkModule: CheckModule = {
  id: 249,
  weight: 400,
  run(ctx) {
    const rows: Array<[string, { app: string; wire: string }, string | readonly string[]]> = [
      ["typed cos(x) at x=0", typed("cos(x)", "0"), "1"],
      ["typed cos(x) at x=0.0", typed("cos(x)", "0.0"), "1"],
      ["typed cos(x) at x=1-1", typed("cos(x)", "1-1"), "1"],
      ["keys cos(x) at x=0", keysUnary("cos", "0"), "1"],
      ["keys cos(x) at x=0.0", keysUnary("cos", "0.0"), "1"],
      ["keys cos(x) at x=1-1", keysUnary("cos", "1-1"), "1"],
      ["keys cos(x) at x=-0", keysUnary("cos", "-0"), "1"],
      ["loaded cos(x) at x=0", loaded("cos(x)", "0"), "1"],
      ["loaded cos(x) at x=0.0", loaded("cos(x)", "0.0"), "1"],
      ["loaded cos(x) at x=1-1", loaded("cos(x)", "1-1"), "1"],
      ["loaded cos(x) at x=-0", loaded("cos(x)", "-0"), ["1", "refused"]],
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
      ["typed ln(-4+x*(-i)) at x=0", typed("ln(-4+x*(-i))", "0"), "1.38629436112 − 3.14159265359i"],
      ["typed ln(-4+x*(-i)) at x=0.0", typed("ln(-4+x*(-i))", "0.0"), "1.38629436112 − 3.14159265359i"],
      ["typed ln(-4+x*(-i)) at x=1-1", typed("ln(-4+x*(-i))", "1-1"), "1.38629436112 − 3.14159265359i"],
      ["typed ln(-4+x*(-i)) at x=pi-pi", typed("ln(-4+x*(-i))", "pi-pi"), "refused"],
      // Main's folding of a literal 0 times a lower imaginary factor stays.
      ["literal 0*(1/i)", literal("0*(1/i)"), "0"],
      ["literal ((cos(2)*i)+0)*0", literal("((cos(2)*i)+0)*0"), ["0", "refused"]],
      // ln(0 − 0i) = −∞ − 0i, read back from the exported word.
      ...["0*(-i)", "(-i)*0", "(1/i)*0", "0*(i^3)", "0*exp(-i*pi/2)", "0.0*(-i)", "(-i)*0.0", "exp(-i*pi/2)*0"].map(
        (inner): [string, { app: string; wire: string }, readonly string[]] => [`word ln(${inner})`, word(`ln(${inner})`), ["−∞", "refused"]],
      ),
      // An imaginary zero times i is a real zero: ln of it is −∞ + πi or refused.
      ["typed ln(x*i) at x=i*0", typed("ln(x*i)", "i*0"), ["−∞ + 3.14159265359i", "refused"]],
      ["typed ln(i*x) at x=i*0", typed("ln(i*x)", "i*0"), ["−∞ + 3.14159265359i", "refused"]],
      ["typed ln(x*i) at x=0*i", typed("ln(x*i)", "0*i"), ["−∞ + 3.14159265359i", "refused"]],
      ["typed ln(i*x) at x=0*i", typed("ln(i*x)", "0*i"), ["−∞ + 3.14159265359i", "refused"]],
      ["typed ln(sin(x*i)) at x=i*0", typed("ln(sin(x*i))", "i*0"), ["−∞ + 3.14159265359i", "refused"]],
      ["typed ln(sin(x*i)) at x=0*i", typed("ln(sin(x*i))", "0*i"), ["−∞ + 3.14159265359i", "refused"]],
      // sqrt(−4 − 0i) = −2i. A real −4 (0·i, imag +0) stays on the upper bank.
      ["typed sqrt(-4+i*(x+i*x)) at x=i*0", typed("sqrt(-4+i*(x+i*x))", "i*0"), ["−2i", "refused"]],
      ["typed sqrt(-4+i*(x*i)) at x=0", typed("sqrt(-4+i*(x*i))", "0"), ["2i", "-2i", "refused"]],
      ["keys sqrt(-4+i*(x*i)) at x=0", keysSqrt("0"), ["2i", "-2i", "refused"]],
    ];
    for (const [label, got, want] of rows) {
      const ok = (value: string) => (typeof want === "string" ? value === want : want.includes(value));
      if (!ok(got.app)) ctx.fail("FAIL check 249", label, "app", got.app, "want", String(want));
      if (!ok(got.wire)) ctx.fail("FAIL check 249", label, "wire", got.wire, "want", String(want));
    }
  },
};

export default checkModule;
