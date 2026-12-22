import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { engineEnclose } from "../ball-engine";
import { ballExactReport } from "../ball-report";
import { signStamped } from "../library";
import { isolateCircuit, type Node } from "../node";
import { compileExpression, compileField } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Rows that printed a wrong value (fuzz seed 3009 and the open-row list), each now refused:
 * the gate walk past a failed word walk took the other side of a cut for π/(−1); 2·asin(x) + 1 of
 * an overflowed real on the keys; −((e^800 + i) − i) on a cut on the keys; zero quotients by an
 * off-axis infinity; ln(−0.0) as an exponent; and copied words that read the upper bank.
 */
const R = "refused";

const cert = (report: ExactReport): string => (report.unverified ? R : reportText(report).replace(/\u200b/g, ""));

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

const p10 = (k: string): Build => B("pow", P("10"), P(k));
const twice = (arg: Build): Build => B("add", B("mul", P("2"), U("arcsin", arg)), P("1"));
const cancelled = U("minus", B("sub", B("add", U("exp", P("800")), P("i")), P("i")));

const rootNegInf = U("sqrt", P("-inf"));
const zeroLessInfI = B("sub", P("0"), B("mul", P("inf"), P("i")));

/** [label, keys, the one value it may read; a refusal is always allowed past a value]. */
const KEYS: [string, Build, string][] = [
  ["2*asin(10^400/3)+1", twice(B("div", p10("400"), P("3"))), R],
  ["2*asin(sqrt(10^800))+1", twice(U("sqrt", p10("800"))), R],
  ["2*asin(sinh(800))+1", twice(U("sinh", P("800"))), R],
  ["asin(10^400/3)+1", B("add", U("arcsin", B("div", p10("400"), P("3"))), P("1")), "2.570796326795 + 920.62857208951i"],
  ["sqrt(-((e^800+i)-i))", U("sqrt", cancelled), R],
  ["ln(-((e^800+i)-i))", U("ln", cancelled), R],
  ["acos(-((e^800+i)-i))", U("arccos", cancelled), R],
  ["(-((e^800+i)-i))^0.5", B("pow", cancelled, P("0.5")), R],
  ["atanh(2+(-i/(1/0+i)))", U("artanh", B("add", P("2"), B("div", U("minus", P("i")), B("add", P("inf"), P("i"))))), R],
  ["asin((i/(-1/0+i))+2)", U("arcsin", B("add", B("div", P("i"), B("add", U("minus", P("inf")), P("i"))), P("2"))), R],
  ["sqrt(-sin(1/(1/0-i))-4)", U("sqrt", B("sub", U("minus", U("sin", B("div", P("1"), B("sub", P("inf"), P("i"))))), P("4"))), R],
  ["atanh(-((1/(1/0-i))+2))", U("artanh", U("minus", B("add", B("div", P("1"), B("sub", P("inf"), P("i"))), P("2")))), R],
  // (0 + ∞i)² is −∞ + NaN·i, not −∞.
  ["sqrt(-inf)*sqrt(-inf)", B("mul", rootNegInf, rootNegInf), R],
  ["sqrt(-inf)*sqrt(-inf)*2", B("mul", B("mul", rootNegInf, rootNegInf), P("2")), R],
  ["-(sqrt(-inf))*sqrt(-inf)", B("mul", U("minus", rootNegInf), rootNegInf), R],
  ["1/((-i)*(-inf))", B("div", P("1"), B("mul", U("minus", P("i")), U("minus", P("inf")))), "0 − 0i"],
  ["(0+inf*i)^2", B("pow", B("add", P("0"), B("mul", P("inf"), P("i"))), P("2")), R],
  ["((-i)/0)^0.5", B("pow", B("div", U("minus", P("i")), P("0")), P("0.5")), R],
  ["sqrt(inf)*sqrt(inf)", B("mul", U("sqrt", P("inf")), U("sqrt", P("inf"))), "∞"],
  // A sum with an imaginary infinity under a negative numerator: 0 − 0i was printed.
  ["(-1)/(0-inf*i)", B("div", P("-1"), zeroLessInfI), R],
  ["(-3)/(0-inf*i)", B("div", P("-3"), zeroLessInfI), R],
  ["(2*i)/(-0-inf*i)", B("div", B("mul", P("2"), P("i")), B("sub", P("-0"), B("mul", P("inf"), P("i")))), R],
  ["(-1)/(0-i*inf)", B("div", P("-1"), B("sub", P("0"), B("mul", P("i"), P("inf")))), R],
  ["ln(0/i)", U("ln", B("div", P("0"), P("i"))), "−∞ − 0i"],
  ["ln((-i)*0)", U("ln", B("mul", U("minus", P("i")), P("0"))), "−∞ − 0i"],
  ["sqrt(-e^800)", U("sqrt", U("minus", U("exp", P("800")))), "5.221469689764×10^173i"],
];

const TYPED: [string, string][] = [
  ["acos(pi/(-1))+cos(i)", R],
  ["asin(pi/(-1))+cos(i)", R],
  ["acosh(pi/(-1))+cos(i)", R],
  ["atanh((pi/2)/(-1))+cos(i)", R],
  ["acos(pi/(-1))*cos(i)", R],
  ["acos(2*pi/(-2))+cos(i)", R],
  ["acos(pi/(0-1))+cos(i)", R],
  ["acos(pi/(-1))", "3.14159265359 − 1.811526272461i"],
  ["acos(-pi)+cos(i)", "4.684673288405 − 1.811526272461i"],
  ["1e5/(-1/0+i)", R],
  ["100/(-1/0+i)", R],
  ["(1/(1/0+i))*i", R],
  // The mirror: real part +0, imaginary part −0, read by a later cut.
  ["sqrt((-1/(-1/0-0.5*i))-4)", R],
  ["sqrt((2*i/(ln(0)+i))-4)", R],
  ["sqrt(-1+(i/(ln(0)+i)))", R],
  ["-i/(1/0+i)", R],
  ["atanh(2+(-i/(1/0+i)))", R],
  ["asin((i/(-1/0+i))+2)", R],
  ["sqrt((-1/(-1/0+i))*(-1)-4)", R],
  ["sqrt(-4-(-1/(-1/0+i)))", R],
  // Anything that reads such a quotient, however far up the expression.
  ["sqrt(-((1/(1/0-i))+2)-2)", R],
  ["sqrt(-4*(1+(i/(1/0+i))))", R],
  ["sqrt(-4-(1+i/(1/0+i)))", R],
  ["ln(-((1/(1/0-i))+2))", R],
  ["sqrt(-avg((1/(1/0-i)),(1/(1/0-i)))-4)", R],
  ["sqrt((1/-(1/0+i))-4)", R],
  ["sqrt((1/((1/0+i)*2))-4)", R],
  ["sqrt(inv(1/0+i)-4)", R],
  ["1/-(1/0+i)", R],
  ["1/(1/0+i)+1", R],
  ["1/(1/0+i)", R],
  ["sqrt(exp(-(1/0+i))-4)", R],
  ["sqrt(-4-e^(ln(0)+i))", R],
  ["sqrt(1/ln(-1/0+i)-4)", R],
  ["sqrt(1/(1/0*i)^0.5-4)", R],
  ["exp(-1/0)", "0"],
  ["1/(1/0)", "0"],
  // Over an imaginary infinity: the gates do not keep the zero's signs for what reads it.
  ["sqrt(1/(i/0)-4)", R],
  ["sqrt(-4-1/(-i/0))", R],
  ["sqrt(-4+1/(0+inf*i))", R],
  ["sqrt(1/(i*exp(inf))-4)", R],
  ["1/(i/0)", R],
  ["2*i/(i/0)", "0"],
  ["sqrt(1/(i*inf)-4)", R],
  ["sqrt(-4+0/((-i)*(-inf)))", R],
  ["asin(-0.0/(-i*inf)+2)", R],
  // Restoring these printed 2 for 1/(2^(-1/0))+2 on loaded words, so they stay refused.
  ["1/(2^(-1/0))", R],
  ["1/(2^(-1/0))+2", R],
  ["1/(1/(2^(-1/0))+2)", R],
  ["atan(1/(2^(-1/0))+2)", R],
  ["0.5^(-ln(-0.0)/1)", R],
  ["0.5^(-ln(-0.0)*1*1)", R],
  ["(-1/(-1/0+i))*i", R],
  ["(pi/(1/0-i))*i", R],
  ["(1/(1/0-0.5*i))*i", R],
  ["1/(-1/0+i)", R],
  ["0.5^ln(-0.0)", R],
  ["2^(-ln(-0.0))", R],
  ["e^ln(-0.0)", R],
  ["0.5^ln(0)", "∞"],
  ["(-((exp(800)+i)-i))^0.5", R],
  // ln of 0 − 0i printed −∞ with no −0i.
  // The same families under +0, *1 and -(-x).
  ["(sqrt(-inf)+0)*(sqrt(-inf)+0)", R],
  ["-(-((sqrt(-inf)+0)*(sqrt(-inf)+0)))*1", R],
  ["sqrt(inf)*sqrt(-inf)+0", R],
  ["sqrt(-inf)*inf", R],
  ["sqrt(inf)*sqrt(inf)", "∞"],
  ["(-1)/((0-inf*i)*1)", R],
  ["(-3)/((0-inf*i)*1)+0", R],
  ["(2*i)/(-(-((0-inf*i)*1)))", R],
  // A division by a non-finite value that is not a plain real infinity.
  ["ln((-i)/(i*inf))", R],
  ["(-1)/((-i)*exp(inf))+0", R],
  ["-(-((1/(0*i))^(-2)))", R],
  ["(1/((-i)*(-inf)))*1", R],
  ["1/(inf-ln(0))", "0"],
  ["1/(-inf)", "−0"],
  ["1/(1/0)", "0"],
  ["i/0", "∞i"],
  // Powers and products of a non-real infinity, and ln of a zero whose signs are not proved.
  ["((-i)/0)^0.5", R],
  ["(i/(-0))^(1/2)*1", R],
  ["(0+inf*i)^2", R],
  ["-(-((0+inf*i)*(0+inf*i)))", R],
  ["ln(exp(-i*pi/2)*0)", R],
  ["log(exp(-i*pi/2)*0)+0", R],
  ["sqrt((-i)/0)", "∞ − ∞i"],
  ["inf*inf", "∞"],
  ["ln(1-1)", "−∞"],
  ["ln(0/i)", R],
  ["ln((1-1)/i)", R],
  ["ln((-i)*0)", R],
  ["log(0/i)", R],
  ["ln(0*(-i))+1", R],
  ["ln(i*(-0))", "−∞ − 0i"],
  ["ln(0*i)", "−∞"],
  ["ln(0)", "−∞"],
  ["((-1/0+i)*1e300)-1", R],
];

/** A field that is such a quotient is read by what is built on it, so it is refused. */
const FIELD = ["sqrt(x-4)", "x+2"];

/** Typed circuits whose gates alone read the upper bank: no word may be copied from them. */
const NO_WORD = [
  // Loaded, ln of these read −∞ ± πi/2.
  "ln(0/(-i)+0)",
  "ln(0/(i*2)+0)*1",
  "-(-(ln((1-1)/(-i)+0)))",
  "atanh(-((1+i)*(1-i)*10^67))",
  "atanh(-((1+i)*(1-i)*10^67))+1",
  "acosh(-((1+i)*(1-i)*10))+1",
];

const checkModule: CheckModule = {
  id: 334,
  weight: 6000,
  run(ctx) {
    for (const [source, want] of TYPED) {
      const [typed, wire] = isolateCircuit(() => both(compileExpression(source, {})));
      if (typed !== want) ctx.fail("FAIL check 334 typed", source, typed, "want", want);
      if (wire !== want && wire !== R) ctx.fail("FAIL check 334 wire", source, wire, "want", want);
    }
    for (const [label, keys, want] of KEYS) {
      const [app, wire] = isolateCircuit(() => {
        const item = keys();
        return both(item.target ?? item.node);
      });
      if (app !== want) ctx.fail("FAIL check 334 keys", label, app, "want", want);
      if (wire !== want && wire !== R) ctx.fail("FAIL check 334 keys-wire", label, wire, "want", want);
    }
    for (const source of FIELD) {
      const [typed, wire] = isolateCircuit(() => both(compileExpression(source, { x: compileField("1/(1/0+i)") })));
      if (typed !== R || wire !== R) ctx.fail("FAIL check 334 field", source, typed, wire);
    }
    for (const source of NO_WORD) {
      if (!isolateCircuit(() => signStamped(compileExpression(source, {})))) ctx.fail("FAIL check 334 word offered", source);
    }
    // The gate walk itself (fuzz seed 3009): a refusal, not the other bank.
    const gate = isolateCircuit(() => engineEnclose(compileExpression("atanh(((pi/2)/(-1)))", {}), {}, 320, { words: false, maxNodes: 80_000 }));
    if (gate.ok && gate.balls.some((b) => b.im.v.isNegative())) ctx.fail("FAIL check 334 gate walk", "atanh((pi/2)/(-1))", "negative imaginary part");
  },
};

export default checkModule;
