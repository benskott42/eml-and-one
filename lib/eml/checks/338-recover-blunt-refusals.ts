import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { compileSubmission } from "../../../components/submitTurn";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { isolateCircuit, type Node } from "../node";
import { compileExpression, compileField } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Recover whole-answer quotients and negative integer powers of a recorded directed
 * infinity that the blunt non-finite divisor rule over-refused (check 338).
 *
 * Annex G: 1/(∞i) is I(+0, −0), (∞i)^(−1) is the unsigned 0, (∞i)^(−2) is −0,
 * 2i/(i/0) is +0, and (1+i)/atan(i) is C(+0, −0). A reader of a recovered zero
 * stays refused. Family 1, Family 3, Families A–E and R1–R3 stay refused or keep
 * the value they already had. log(i·sin π) stays refused: its zero is unproved.
 */
const R = "refused";

function cert(report: ExactReport): string {
  return report.unverified ? R : reportText(report).replace(/\u200b/g, "");
}

function both(node: Node): [string, string] {
  const packed = packCircuit(node);
  return [cert(ballExactReport(node, {}, { maxNodes: 100_000 })), cert(reportUnpacked(packed.tokens, packed.root, 100_000).report)];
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

const infI = B("mul", P("inf"), P("i"));
const iInf = B("mul", P("i"), P("inf"));
const atanI = U("arctan", P("i"));
const iOver0 = B("div", P("i"), P("0"));

/** Recovered whole answers: [source, typed/wire value, keys]. */
const RECOVER: [string, string, Build][] = [
  ["1/(inf*i)", "0 − 0i", U("inv", infI)],
  ["(inf*i)^-1", "0", B("pow", infI, P("-1"))],
  ["(inf*i)^-2", "−0", B("pow", infI, P("-2"))],
  ["2*i/(i/0)", "0", B("div", B("mul", P("2"), P("i")), iOver0)],
  ["(1+i)/atan(i)", "0 − 0i", B("div", B("add", P("1"), P("i")), atanI)],
  ["1/(i*inf)", "0 − 0i", U("inv", iInf)],
  ["2/(i*inf)", "0 − 0i", B("div", P("2"), iInf)],
  ["(1+i)/atan(-i)", "−0", B("div", B("add", P("1"), P("i")), U("arctan", P("-i")))],
  ["(ln(0)*i)^(-1)", "0", B("pow", B("mul", U("ln", P("0")), P("i")), P("-1"))],
  ["(ln(0)*i)^(-2)", "−0", B("pow", B("mul", U("ln", P("0")), P("i")), P("-2"))],
];

/** Family 1, Family 3, Families A–E, R1–R3, and readers of a recovered zero. */
const GUARDS: [string, string][] = [
  ["ln((10^400)/(ln((i-i))))", R],
  ["ln(1/ln(i-i))", R],
  ["ln(2/ln(0*i))", R],
  ["ln(2/ln(i*0))", R],
  ["sqrt(2/ln(i-i))", R],
  ["1/sin(pi)", R],
  ["(sin(pi))^-1", R],
  ["ln(sin(pi))", "−∞"],
  ["sin(pi)", "0"],
  ["ln((-i)/(i*inf))", R],
  ["(-1)/((-i)*exp(inf))", R],
  ["(1/(0*i))^(-2)", R],
  ["(1/((-i)*(-inf)))*1", R],
  ["sqrt(1/(i/0)-4)", R],
  ["sqrt(1/(i*inf)-4)", R],
  ["(-1)/(0-inf*i)", R],
  ["(-3)/(0-inf*i)", R],
  ["(2*i)/(-(-((0-inf*i)*1)))", R],
  ["1/(i/0)", R],
  ["1/atan(i)", R],
  ["1/atan(-i)", R],
  ["asin(-0.0/(-i*inf)+2)", R],
  ["(1/(inf*i))*(-1)", R],
  ["ln(1/(inf*i))", R],
  ["1/(ln(0)*i)", R],
  ["ln((ln(0)*i)^(-1))", R],
  ["((ln(0)*i)^(-1))*(-1)", R],
  ["sqrt(-inf)*sqrt(-inf)", R],
  ["sqrt(-inf)^2", R],
  ["ln(0/i)", R],
  ["(2*i)/((1/0)*i)", R],
  ["log(i*sin(pi))", R],
  ["atan(ln(i*sin(pi)))", R],
  ["((-i)/0)^0.5", R],
  ["(0+inf*i)^2", R],
  ["(inf*i)^3", R],
  ["(inf*i)*(inf*i)", R],
  ["ln(exp(-i*pi/2)*0)", R],
];

const checkModule: CheckModule = {
  id: 338,
  weight: 2500,
  run(ctx) {
    for (const [source, want, keys] of RECOVER) {
      const [typed, wire] = isolateCircuit(() => both(compileExpression(source, {})));
      if (typed !== want) ctx.fail("FAIL check 338 typed", source, typed, "want", want);
      if (wire !== want) ctx.fail("FAIL check 338 wire", source, wire, "want", want);
      const submitted = isolateCircuit(() => both(compileSubmission(source, "0", "0", "0").node));
      if (submitted[0] !== want) ctx.fail("FAIL check 338 typed-submission", source, submitted[0], "want", want);
      if (submitted[1] !== want) ctx.fail("FAIL check 338 typed-submission wire", source, submitted[1], "want", want);
      const [app, keyWire] = isolateCircuit(() => {
        const item = keys();
        return both(item.target ?? item.node);
      });
      if (app !== want) ctx.fail("FAIL check 338 keys", source, app, "want", want);
      if (keyWire !== want) ctx.fail("FAIL check 338 keys-wire", source, keyWire, "want", want);
    }

    for (const [source, want] of GUARDS) {
      const [typed, wire] = isolateCircuit(() => both(compileExpression(source, {})));
      if (typed !== want) ctx.fail("FAIL check 338 guard typed", source, typed, "want", want);
      if (wire !== want && wire !== R) ctx.fail("FAIL check 338 guard wire", source, wire, "want", want);
    }

    // A field is read by what is built on it, so a recovered zero refuses there.
    for (const source of ["sqrt(x-4)", "x+2"]) {
      const [typed, wire] = isolateCircuit(() => both(compileExpression(source, { x: compileField("1/(inf*i)") })));
      if (typed !== R || (wire !== R && wire !== typed)) ctx.fail("FAIL check 338 field", source, typed, wire);
    }

    // Typed, then a key that reads the recovered zero, must refuse.
    const typedThenKeys = isolateCircuit(() => {
      const node = compileExpression("1/(inf*i)", {});
      const item = entry(node, "1/(inf*i)", "exact");
      const pressed = pressUnary("ln", item);
      return both((pressed.target ?? pressed.node) as Node);
    });
    if (typedThenKeys[0] !== R) ctx.fail("FAIL check 338 typed-then-keys", "ln(1/(inf*i))", typedThenKeys[0]);

    const keysConsumer = isolateCircuit(() => {
      const zero = U("inv", infI)();
      const pressed = pressBinary("mul", zero, push("-1"));
      return both(pressed.target ?? pressed.node);
    });
    if (keysConsumer[0] !== R) ctx.fail("FAIL check 338 keys consumer", "(1/(inf*i))*(-1)", keysConsumer[0]);
  },
};

export default checkModule;
