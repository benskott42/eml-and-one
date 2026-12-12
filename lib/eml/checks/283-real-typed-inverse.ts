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
 * A real function of a real operand stays real (C99 G.7, C9.3), and promotes with +0i only where a
 * later operation leaves the reals. asin, acos, atan, asinh, acosh and atanh on their real domain
 * return a real, so acos(acos(0)) is cacos(π/2 + 0i) = −i·acosh(π/2) = −1.023227478548i, and so are
 * acos(acos(10^−240)) and acos(acos(1/∞)). Only an explicitly complex operand has acos(0 + 0i) =
 * π/2 − 0i, whose acos is +1.023227478548i. 1.3.0 and before typed acos of a real as π/2 − 0i,
 * and printed +1.0232i for acos(acos(0)) and for acos(acos(10^−240)). Each row wants the Annex G
 * value, or a refusal where a route cannot follow the sign.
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

function keysUnary(ops: readonly string[], x: string): { app: string; wire: string } {
  let item = entry(nodeFromRpn(["x"]), "x", "exact", {}, { x: readScalar(x, "x") });
  for (const op of ops) item = unary(op, item);
  return routes(item.target ?? item.node);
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

function loaded(source: string, x: string): { app: string; wire: string } {
  const rpn = variableRpnFromNode(compileExpression(source, { x: V("x") }), 100_000);
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  const item = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, { x: readScalar(x, "x") });
  return routes(item.target ?? item.node);
}



const R = "refused";
type Row = [string, { app: string; wire: string }, string | readonly string[]];
const ACOS_ACOS = "−1.023227478548i";
const UP = "1.023227478548i";

const checkModule: CheckModule = {
  id: 283,
  weight: 200,
  run(ctx) {
    const rows: Row[] = [];
    const want = (label: string, got: { app: string; wire: string }, w: string | readonly string[]) => rows.push([label, got, w]);
    // The real function of a real operand: the outer function reads the +0 bank.
    for (const [src, w] of [
      ["acos(acos(10^-240))", ACOS_ACOS],
      ["acos(acos(0))", ACOS_ACOS],
      ["acos(acos(1/inf))", ACOS_ACOS],
      ["acos(acos(-0))", ACOS_ACOS],
      ["acos(acos(10^-30))", ACOS_ACOS],
      ["acos(acos(1))", "1.570796326795"],
      ["acos(acos(acos(1)))", ACOS_ACOS],
      ["acos(acos(-1))", "−1.811526272461i"],
      ["asin(acos(-1))", "1.570796326795 + 1.811526272461i"],
      ["acosh(acos(-1))", "1.811526272461"],
      ["atanh(acos(-1))", "0.329765314957 + 1.570796326795i"],
      ["acosh(acos(1))", "1.570796326795i"],
      ["acos(asin(0.5))", "1.019726743695"],
      ["asin(acos(0.5))", "1.570796326795 + 0.306042108613i"],
      ["asin(acos(0))", "1.570796326795 + 1.023227478548i"],
      ["asin(acos(-0))", "1.570796326795 + 1.023227478548i"],
      ["acosh(asin(0.5))", "1.019726743695i"],
      ["atanh(acos(0))", "0.752469267142 + 1.570796326795i"],
      ["acos(asinh(2))", "−0.910203733965i"],
      ["acos(atan(2))", "−0.45888583071i"],
      ["acos(acosh(2))", "−0.776530394229i"],
      ["acosh(asinh(2))", "0.910203733965"],
    ] as const) {
      want(`literal ${src}`, literal(src), [w, R]);
    }
    // An explicitly complex operand has acos(0 + 0i) = π/2 − 0i.
    for (const [src, w] of [
      ["acos(acos(10^-240+0*i))", UP],
      ["acos(acos(0+0*i))", UP],
      ["acos(acos(-1+0*i))", "1.811526272461i"],
      ["asin(acos(0.5+0*i))", "1.570796326795 − 0.306042108613i"],
      ["asin(acos(0+0*i))", "1.570796326795 − 1.023227478548i"],
      ["acosh(asin(0.5-0*i))", "−1.019726743695i"],
    ] as const) {
      want(`literal ${src}`, literal(src), [w, R]);
    }
    // A field is a real, so the same on the typed, loaded and keys routes.
    for (const x of ["0", "-0", "1e-240", "1/inf"]) {
      want(`typed acos(acos(x)) at ${x}`, typed("acos(acos(x))", x), [ACOS_ACOS, R]);
      want(`loaded acos(acos(x)) at ${x}`, loaded("acos(acos(x))", x), [ACOS_ACOS, R, "no-word"]);
      want(`keys acos(acos(x)) at ${x}`, keysUnary(["arccos", "arccos"], x), [ACOS_ACOS, R]);
      want(`typed asin(acos(x)) at ${x}`, typed("asin(acos(x))", x), ["1.570796326795 + 1.023227478548i", R]);
    }
    want("typed acos(acos(x)) at 0+0*i", typed("acos(acos(x))", "0+0*i"), [UP, R]);
    want("keys acos(acos(x)) at 0+0*i", keysUnary(["arccos", "arccos"], "0+0*i"), [UP, R]);
    want("keyed acos(acos(10^-240))", keyed(() => unary("arccos", unary("arccos", binary("pow", push("10"), push("-240"))))), [ACOS_ACOS, R]);
    want("keyed acos(acos(0))", keyed(() => unary("arccos", unary("arccos", push("0")))), [ACOS_ACOS, R]);
    want("keyed acos(acos(0+0*i))", keyed(() => unary("arccos", unary("arccos", binary("add", push("0"), binary("mul", push("0"), push("i")))))), [UP, R]);
    want("keyed asin(acos(0))", keyed(() => unary("arcsin", unary("arccos", push("0")))), ["1.570796326795 + 1.023227478548i", R]);
    for (const [label, got, w] of rows) {
      const ok = (value: string) => (typeof w === "string" ? value === w : w.includes(value));
      if (!ok(got.app)) ctx.fail("FAIL check 283", label, "app", got.app, "want", String(w));
      if (!ok(got.wire)) ctx.fail("FAIL check 283", label, "wire", got.wire, "want", String(w));
    }
  },
};

export default checkModule;
