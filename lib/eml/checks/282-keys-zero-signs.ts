import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { seriesShortcutHeld as seriesHeld, signStamped } from "../library";
import { isolateCircuit, nodeFromRpn, type Node, V } from "../node";
import { compileExpression } from "../parse";
import { pressPreviewForNode } from "../presses";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * The stack keys and the typed expression read an imaginary zero's sign the same way, and a root
 * that is such a zero prints the real part Annex G gives it.
 *
 * ln(ln(0) − 0·i) and sqrt(ln(0) − 0·i) read the upper bank on the keys: the ln(0) row had no
 * type, so the −0 imaginary part of the difference was lost (ln(−∞ − 0i) is ∞ − iπ). A finite
 * number over ln of an imaginary zero ((−1)/ln(−i·0) = +0 − 0i) is a zero whose imaginary sign
 * the row did not carry, so sqrt(−1/ln(−i·0) − 4) read 2i for −2i; the row now refuses, as typed.
 * (±0i)² is the real −0 (an imaginary times an imaginary is real), where the shared 0 leaf
 * printed 0. −(i·0) is −0i, whose real part is +0: it printed −0.
 *
 * Each row is read on the typed expression (app and wire), the copied word when one is offered
 * (loaded and a fresh session) and the keys (app and wire), and wants the Annex G value or a refusal.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}

function read(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};

type Build = () => Entry;
const P = (text: string): Build => () => push(text);
const U = (name: string, a: Build): Build => () => unary(name, a());
const B = (name: string, a: Build, b: Build): Build => () => binary(name, a(), b());

const iZero: Build = B("mul", P("i"), P("0"));
const negIZero: Build = B("mul", U("minus", P("i")), P("0"));
const overI: Build = B("div", P("0"), P("i"));
const lnZero: Build = U("ln", P("0"));

/** Every route a source reaches, as the sweep reads them. */
function routesOf(source: string, keys: Build): Record<string, string> {
  const out: Record<string, string> = {};
  const typed = isolateCircuit(() => compileSubmission(source, "0", "0", "0").node);
  const t = read(typed);
  out.typed = t.app;
  out.wire = t.wire;
  const word = isolateCircuit(() => {
    const n = compileExpression(source, { x: V("x"), y: V("y"), z: V("z") });
    return signStamped(n) || seriesHeld(n) ? null : variableRpnFromNode(n, 100_000);
  });
  if (word) {
    const tokens = Array.isArray(word) ? word : word.split("");
    const loaded = isolateCircuit(() => entry(nodeFromRpn(tokens), tokens.join(""), "exact"));
    const l = read(loaded.target ?? loaded.node);
    out.loaded = l.app;
    out["loaded-wire"] = l.wire;
  }
  const item = isolateCircuit(keys);
  const k = read(item.target ?? item.node);
  out.keys = k.app;
  out["keys-wire"] = k.wire;
  // A copied word of the pressed row, loaded in a fresh session.
  const preview = pressPreviewForNode(item.node);
  if (preview?.copyable) {
    const fresh = isolateCircuit(() => entry(nodeFromRpn(preview.full.replace(/0/g, "E").split("")), "word", "exact"));
    out["fresh-session"] = read(fresh.target ?? fresh.node).app;
  }
  return out;
}

const checkModule: CheckModule = {
  id: 282,
  weight: 400,
  run(ctx) {
    const R = "refused";
    const rows: Array<[string, Build, readonly string[]]> = [
      // The ln(0) row is typed: ln(0) − 0·i is −∞ − 0i, on ln's lower bank.
      ["ln(ln(0)-0*i)", B("sub", lnZero, iZero), [R, "∞ − 3.14159265359i"]],
      ["sqrt(ln(0)-0*i)", B("sub", lnZero, iZero), [R, "−∞i"]],
      ["ln(ln(0)+0*i)", B("add", lnZero, iZero), [R, "∞ + 3.14159265359i"]],
      ["sqrt(ln(0)+0*i)", B("add", lnZero, iZero), [R, "∞i"]],
      ["ln(0)-0*i", B("sub", lnZero, iZero), [R, "−∞"]],
      // A finite number over ln of an imaginary zero: the zero's imaginary sign is not carried.
      ["sqrt(-1/ln(-i*0)-4)", B("sub", B("div", P("-1"), U("ln", negIZero)), P("4")), [R, "−2i"]],
      ["sqrt(1/ln(i*0)-4)", B("sub", B("div", P("1"), U("ln", iZero)), P("4")), [R, "−2i"]],
      ["sqrt(-1/ln(i*0)-4)", B("sub", B("div", P("-1"), U("ln", iZero)), P("4")), [R, "2i"]],
      ["sqrt(1/ln(-i*0)-4)", B("sub", B("div", P("1"), U("ln", negIZero)), P("4")), [R, "2i"]],
      ["sqrt(-1/ln(0)-4)", B("sub", B("div", P("-1"), lnZero), P("4")), ["2i"]],
      ["1/ln(i*0)", B("div", P("1"), U("ln", iZero)), ["−0", R]],
      ["-1/ln(i*0)", B("div", P("-1"), U("ln", iZero)), ["0", R]],
      // (±0i)² is the real −0; the cube is the imaginary zero (real part +0), the fourth power +0.
      ["(0*i)^2", U("sqr", iZero), ["−0", R]],
      ["(i*0)^2 by pow", B("pow", iZero, P("2")), ["−0", R]],
      ["(2*(i*0))^2", U("sqr", B("mul", P("2"), iZero)), ["−0", R]],
      ["(0/i)^2", U("sqr", overI), ["−0", R]],
      ["((-i)*0)^2", U("sqr", negIZero), ["−0", R]],
      ["(0*i)^3", B("pow", iZero, P("3")), ["0", R]],
      ["(0*i)^4", B("pow", iZero, P("4")), ["0", R]],
      ["(0*i)^2*5", B("mul", U("sqr", iZero), P("5")), ["−0", R]],
      ["(0*i)^2*(-1)", B("mul", U("sqr", iZero), P("-1")), ["0", R]],
      ["(0*i)^2-0", B("sub", U("sqr", iZero), P("0")), ["−0", R]],
      ["(0*i)^2+0", B("add", U("sqr", iZero), P("0")), ["0", R]],
      ["(0*i)^2+1", B("add", U("sqr", iZero), P("1")), ["1", R]],
      ["1/(0*i)^2", U("inv", U("sqr", iZero)), ["−∞", R]],
      ["(0*i)^2.0", B("pow", iZero, P("2.0")), [R]],
      ["(0*i)^(4/2)", B("pow", iZero, B("div", P("4"), P("2"))), [R]],
      // −(i·0) is −0i: its real part is +0.
      ["-(i*0)", U("minus", iZero), ["0", R]],
      ["-(0*i)", U("minus", B("mul", P("0"), P("i"))), ["0", R]],
      ["-(2*(i*0))", U("minus", B("mul", P("2"), iZero)), ["0", R]],
      ["-(-(i*0))", U("minus", U("minus", iZero)), ["0", R]],
      // An imaginary zero over a complex row is a complex zero: the keys keep the −0 leaf's sign, never stamp +0.
      ["(i-i)/(-1-0*i)", B("div", B("sub", P("i"), P("i")), B("sub", P("-1"), B("mul", P("0"), P("i")))), ["−0", R]],
      ["(i-i)/(-2-0*i)", B("div", B("sub", P("i"), P("i")), B("sub", P("-2"), B("mul", P("0"), P("i")))), ["−0", R]],
      ["-((i-i)/(1-0*i))", U("minus", B("div", B("sub", P("i"), P("i")), B("sub", P("1"), B("mul", P("0"), P("i"))))), ["−0", R]],
      // A real −0 minus a complex zero with real part −0 is +0 (−0 − (−0) = +0), not the −0 leaf's sign.
      ["((0*i)^2)-((-0)+0*i)", B("sub", U("sqr", iZero), B("add", P("-0"), B("mul", P("0"), P("i")))), ["0", R]],
      ["((0*i)^2)-(-0+0*i)", B("sub", U("sqr", iZero), B("add", P("-0"), B("mul", P("0"), P("i")))), ["0", R]],
      ["(-0)-((-0)+0*i)", B("sub", P("-0"), B("add", P("-0"), B("mul", P("0"), P("i")))), ["0", R]],
      ["((0*i)^2)-((-i)*0-0)", B("sub", U("sqr", iZero), B("sub", negIZero, P("0"))), ["0", R]],
      ["((0*i)^2)-((i*0)-0)", B("sub", U("sqr", iZero), B("sub", iZero, P("0"))), ["0", R]],
      ["-(i-i)", U("minus", B("sub", P("i"), P("i"))), ["0", R]],
      ["-(i*0)-0", B("sub", U("minus", iZero), P("0")), ["−0", R]],
      ["-(i*0)+0", B("add", U("minus", iZero), P("0")), ["0", R]],
      ["sqrt(-4-i*0)", B("sub", P("-4"), iZero), ["−2i", R]],
      ["sqrt(-4+i*0)", B("add", P("-4"), iZero), ["2i", R]],
    ];
    const sources: Record<string, string> = {
      "sqrt(ln(0)-0*i)": "sqrt(ln(0)-0*i)",
      "sqrt(ln(0)+0*i)": "sqrt(ln(0)+0*i)",
      "ln(ln(0)-0*i)": "ln(ln(0)-0*i)",
      "ln(ln(0)+0*i)": "ln(ln(0)+0*i)",
      "(i*0)^2 by pow": "(i*0)^2",
      "sqrt(-4-i*0)": "sqrt(-4-i*0)",
      "sqrt(-4+i*0)": "sqrt(-4+i*0)",
    };
    // Rows whose keys wrap the pressed row in a root the label names.
    const wrapped: Record<string, (b: Build) => Build> = {
      "ln(ln(0)-0*i)": (b) => U("ln", b),
      "sqrt(ln(0)-0*i)": (b) => U("sqrt", b),
      "ln(ln(0)+0*i)": (b) => U("ln", b),
      "sqrt(ln(0)+0*i)": (b) => U("sqrt", b),
      "sqrt(-1/ln(-i*0)-4)": (b) => U("sqrt", b),
      "sqrt(1/ln(i*0)-4)": (b) => U("sqrt", b),
      "sqrt(-1/ln(i*0)-4)": (b) => U("sqrt", b),
      "sqrt(1/ln(-i*0)-4)": (b) => U("sqrt", b),
      "sqrt(-1/ln(0)-4)": (b) => U("sqrt", b),
      "sqrt(-4-i*0)": (b) => U("sqrt", b),
      "sqrt(-4+i*0)": (b) => U("sqrt", b),
    };
    for (const [label, build, want] of rows) {
      const source = sources[label] ?? label;
      const keys = wrapped[label] ? wrapped[label](build) : build;
      let got: Record<string, string>;
      try {
        got = routesOf(source, keys);
      } catch (err) {
        ctx.fail("FAIL check 282 threw", label, String(err));
        continue;
      }
      for (const [route, value] of Object.entries(got)) {
        if (!want.includes(value)) ctx.fail("FAIL check 282", label, route, value, "want", want.join(" | "));
      }
      if (got.keys === undefined) ctx.fail("FAIL check 282 no keys reading", label);
    }
  },
};

export default checkModule;
