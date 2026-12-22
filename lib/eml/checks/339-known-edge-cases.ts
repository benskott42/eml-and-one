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
 * Known signed-zero and infinity edges:
 * acos of a real 1 is the real +0 (G.7), not 0 − 0i;
 * 1/tan(π) and 1/(exp(iπ)+1) are unsigned infinities and refuse;
 * ln(0/√(−1)+0) agrees on typed and keys; ln(cos(i)·0) refuses on both;
 * √∞ · i · √∞ refuses on both.
 */
const R = "refused";

const cert = (report: ExactReport): string => (report.unverified ? R : reportText(report).replace(/\u200b/g, ""));

function both(node: Node): [string, string] {
  const packed = packCircuit(node);
  return [cert(ballExactReport(node, {}, { maxNodes: 80_000 })), cert(reportUnpacked(packed.tokens, packed.root, 80_000).report)];
}

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
type Build = () => Entry;
const P = (text: string): Build => () => push(text);
const U = (name: string, a: Build): Build => () => {
  const arg = a();
  const p = pressUnary(name, arg);
  return entry(p.node, name, "exact", arg.bound, arg.boundNodes, arg.skipAgreement, p.target);
};
const B = (name: string, a: Build, b: Build): Build => () => {
  const p = pressBinary(name, a(), b());
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};

const TYPED: [string, string][] = [
  ["acos(1)", "0"],
  ["arccos(1)", "0"],
  ["acos(2/2)", "0"],
  ["acos((1))^2", "0"],
  ["acos(1)^2", "0"],
  ["1/tan(pi)", R],
  ["1/tan(pi/1)", R],
  ["(tan(pi))^(-1)", R],
  ["inv(tan(pi))", R],
  ["tan(pi)", "0"],
  ["1/tan(pi/2)", "0"],
  ["1/(exp(i*pi)+1)", R],
  ["exp(i*pi)+1", "0"],
  ["1/(0*i)", "−∞i"],
  ["ln(0/sqrt(-1)+0)", "−∞"],
  ["0/sqrt(-1)+0", "0"],
  ["ln(cos(i)*0)", R],
  ["sqrt(inf)*i*sqrt(inf)", R],
];

const KEYS: [string, Build, string][] = [
  ["acos(1)", U("arccos", P("1")), "0"],
  ["acos(2/2)", U("arccos", B("div", P("2"), P("2"))), "0"],
  ["acos((1))^2", B("pow", U("arccos", P("1")), P("2")), "0"],
  ["1/tan(pi)", B("div", P("1"), U("tan", P("pi"))), R],
  ["1/(exp(i*pi)+1)", B("div", P("1"), B("add", U("exp", B("mul", P("i"), P("pi"))), P("1"))), R],
  ["exp(i*pi)+1", B("add", U("exp", B("mul", P("i"), P("pi"))), P("1")), "0"],
  ["ln(0/sqrt(-1)+0)", U("ln", B("add", B("div", P("0"), U("sqrt", P("-1"))), P("0"))), "−∞"],
  ["0/sqrt(-1)+0", B("add", B("div", P("0"), U("sqrt", P("-1"))), P("0")), "0"],
  ["ln(cos(i)*0)", U("ln", B("mul", U("cos", P("i")), P("0"))), R],
  ["sqrt(inf)*i*sqrt(inf)", B("mul", B("mul", U("sqrt", P("inf")), P("i")), U("sqrt", P("inf"))), R],
  ["ln(0/i)", U("ln", B("div", P("0"), P("i"))), "−∞ − 0i"],
];

/** Compile the typed inner expression, then press the outer key. */
const TYPED_THEN_KEYS: [string, string, (inner: Entry) => Entry, string][] = [
  ["1", "arccos", (inner) => {
    const p = pressUnary("arccos", inner);
    return entry(p.node, "arccos", "exact", inner.bound, inner.boundNodes, inner.skipAgreement, p.target);
  }, "0"],
  ["2/2", "arccos", (inner) => {
    const p = pressUnary("arccos", inner);
    return entry(p.node, "arccos", "exact", inner.bound, inner.boundNodes, inner.skipAgreement, p.target);
  }, "0"],
  ["tan(pi)", "inv", (inner) => {
    const p = pressUnary("inv", inner);
    return entry(p.node, "inv", "exact", inner.bound, inner.boundNodes, inner.skipAgreement, p.target);
  }, R],
  ["exp(i*pi)+1", "inv", (inner) => {
    const p = pressUnary("inv", inner);
    return entry(p.node, "inv", "exact", inner.bound, inner.boundNodes, inner.skipAgreement, p.target);
  }, R],
  ["0/sqrt(-1)+0", "ln", (inner) => {
    const p = pressUnary("ln", inner);
    return entry(p.node, "ln", "exact", inner.bound, inner.boundNodes, inner.skipAgreement, p.target);
  }, "−∞"],
  ["cos(i)*0", "ln", (inner) => {
    const p = pressUnary("ln", inner);
    return entry(p.node, "ln", "exact", inner.bound, inner.boundNodes, inner.skipAgreement, p.target);
  }, R],
];

const checkModule: CheckModule = {
  id: 339,
  weight: 4000,
  run(ctx) {
    for (const [source, want] of TYPED) {
      const [typed, wire] = isolateCircuit(() => both(compileExpression(source, {})));
      if (typed !== want) ctx.fail("FAIL check 339 typed", source, typed, "want", want);
      if (wire !== want && wire !== R) ctx.fail("FAIL check 339 wire", source, wire, "want", want);
    }
    for (const [label, keys, want] of KEYS) {
      const [app, wire] = isolateCircuit(() => {
        const item = keys();
        return both(item.target ?? item.node);
      });
      if (app !== want) ctx.fail("FAIL check 339 keys", label, app, "want", want);
      if (wire !== want && wire !== R) ctx.fail("FAIL check 339 keys-wire", label, wire, "want", want);
    }
    for (const [inner, key, press, want] of TYPED_THEN_KEYS) {
      const [app, wire] = isolateCircuit(() => {
        const typed = compileExpression(inner, {});
        const item = press(entry(typed, inner, "exact"));
        return both(item.target ?? item.node);
      });
      // A refusal is safe; a certified value must be the Annex G reading.
      if (app !== want && !(want !== R && app === R)) ctx.fail("FAIL check 339 typed-then-keys", `${key}(${inner})`, app, "want", want);
      if (wire !== want && wire !== R) ctx.fail("FAIL check 339 typed-then-keys-wire", `${key}(${inner})`, wire, "want", want);
    }
  },
};

export default checkModule;
