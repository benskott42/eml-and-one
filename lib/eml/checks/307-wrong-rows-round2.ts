import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { isolateCircuit, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Rows that printed a wrong value, now refused on the typed expression and the stack keys (app and
 * wire): a finite number over ln of a complex zero (−∞ ∓ πi, the signed zero was not followed), a
 * quotient zero whose type contradicts its leaf, a finite number whose float overflowed over an
 * infinity, atan of an overflowing finite argument (±π/2 beside a signed zero part), a reciprocal of
 * a square root of a trig zero, ln of a negative sine beside an imaginary zero, and a call on an
 * infinity over a complex number (its direction is not the real axis).
 *
 * The rows after them are neighbours that must keep printing their values.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

function read(node: Node): [string, string] {
  const packed = packCircuit(node);
  return [
    cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  ];
}

type Build = () => Entry;
const P = (text: string): Build => () => entry(readScalar(text, "x"), text, "exact");
const U = (name: string, a: Build): Build => () => {
  const x = a();
  const p = pressUnary(name, x);
  return entry(p.node, name, "exact", x.bound, x.boundNodes, x.skipAgreement, p.target);
};
const B = (name: string, a: Build, b: Build): Build => () => {
  const p = pressBinary(name, a(), b());
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};

const add = (a: Build, b: Build): Build => B("add", a, b);
const sub = (a: Build, b: Build): Build => B("sub", a, b);
const mul = (a: Build, b: Build): Build => B("mul", a, b);
const div = (a: Build, b: Build): Build => B("div", a, b);
const pow = (a: Build, b: Build): Build => B("pow", a, b);
const neg = (a: Build): Build => U("minus", a);
const ln = (a: Build): Build => U("ln", a);
const exp = (a: Build): Build => U("exp", a);
const sqrt = (a: Build): Build => U("sqrt", a);
const i = P("i");
const zi = mul(P("0"), i);
const imi = sub(i, i);
const e800 = exp(P("800"));
const em800 = exp(neg(P("800")));
const big = pow(P("10"), P("400"));
const bigNeg = neg(pow(P("10"), P("400")));
const atanNegE = U("arctan", neg(e800));
const two0 = add(P("2"), zi);
const m2 = add(neg(P("2")), zi);

/** [source, keys, x, y, z] */
const REFUSE: [string, Build | null, string?, string?, string?][] = [
  ["ln((10^400)/(ln((i-i))))", ln(div(big, ln(imi)))],
  ["ln((exp(-800))/(ln((i-i))))", ln(div(em800, ln(imi)))],
  ["ln((pi)/((ln(0*i)*2)))", ln(div(P("pi"), mul(ln(zi), P("2"))))],
  ["ln((2)/((ln(0*i)*2)))", ln(div(P("2"), mul(ln(zi), P("2"))))],
  ["atanh((-exp(800))/((i*inf)))", U("artanh", div(neg(e800), mul(i, P("inf"))))],
  ["(sqrt((exp(-800))*(sin(pi))))^-1", pow(sqrt(mul(em800, U("sin", P("pi")))), neg(P("1")))],
  ["(2+0*i)/atan(-exp(800))", div(two0, atanNegE)],
  ["ln((2+0*i)/atan(-10^400))", ln(div(two0, U("arctan", bigNeg)))],
  ["ln((2+0*i)/(atan(-exp(800))*2))", ln(div(two0, mul(atanNegE, P("2"))))],
  ["sqrt((exp(800)+(0*i))/atan(-exp(800)))", sqrt(div(add(e800, zi), atanNegE))],
  ["(y/tan(-i*inf))", null, "0", "0", "0"],
  ["((-z)/tan(inf*i))", null, "0", "0", "-1"],
  ["sqrt(x/(atan(-inf)+(0*i)))", null, "2", "0", "0"],
  ["ln((i-i)/(-2+0*i))", ln(div(imi, m2))],
  ["ln(0.5/ln(i-i))", ln(div(P("0.5"), ln(imi)))],
  ["ln(exp(-800)/ln(i-i))", ln(div(em800, ln(imi)))],
  // ln(sin((-2+0*i))) is now certified on the exact lower bank (−0.095083036095 − 3.14159265359i) by check 311.
  ["ln(inf/(1+2*i))", ln(div(P("inf"), add(P("1"), mul(P("2"), i))))],
];

/** Neighbours with a certain value: [source, typed value]. */
const KEEP: [string, string][] = [
  ["ln(0/(2+0*i))", "−∞"],
  ["ln(1/inf)", "−∞"],
  ["ln(inf/2)", "∞"],
  ["exp(800)/inf", "0"],
  ["2/(i*inf)", "refused"],
  ["1/atan(-exp(800))", "−0.636619772368"],
  ["atan(-exp(800))", "−1.570796326795"],
  ["ln(sin((2+0*i)))", "−0.095083036095"],
];

const checkModule: CheckModule = {
  id: 307,
  run(ctx) {
    for (const [source, keys, x = "0", y = "0", z = "0"] of REFUSE) {
      const typed = isolateCircuit(() => compileSubmission(source, x, y, z).node);
      const got: Record<string, string> = {};
      [got.typed, got.wire] = read(typed);
      if (keys) {
        const item = isolateCircuit(keys);
        [got.keys, got["keys-wire"]] = read(item.target ?? item.node);
      }
      for (const [route, value] of Object.entries(got)) {
        if (value !== "refused") ctx.fail(`FAIL wrong-rows-2 ${source} ${route}: ${value}, want refused`);
      }
    }
    for (const [source, want] of KEEP) {
      const [app, wire] = read(isolateCircuit(() => compileSubmission(source, "0", "0", "0").node));
      if (app !== want || wire !== want) ctx.fail(`FAIL wrong-rows-2 keep ${source}: app ${app} wire ${wire} want ${want}`);
    }
  },
};

export default checkModule;
