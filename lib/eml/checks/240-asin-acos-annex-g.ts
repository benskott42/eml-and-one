import Decimal from "decimal.js";
import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { applyUnaryNode } from "../library";
import { circuitStats, input, nodeFromRpn, V, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport, type Z } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Direct casin/cacos on the real cut, C99 Annex G (n1570 G.6.2), not mpmath's
 * default bank and not −i·casinh(iz). A real argument is Im +0. The imag sign
 * of asin matches the argument; acos takes the opposite sign. Magnitudes are
 * the ones in signed-zero-expected-values.md section (5); the screen prints
 * one more digit than that file's 12 figures.
 *
 * α = arcosh(2) = 1.31695789692, π/2 = 1.57079632679, π = 3.14159265359.
 * arcosh(1+2^(−52)) = 2.10734242554×10^(−8).
 */

const text = (r: ExactReport) => (r.unverified ? "refused" : reportText(r).replace(/\u200b/g, ""));

const app = (n: Node, env: Record<string, Z> = {}) => ballExactReport(n, env, { maxNodes: 40_000 });
const wireOf = (n: Node, env?: Record<string, Z>) => {
  const p = packCircuit(n);
  return reportUnpacked(p.tokens, p.root, 40_000, env ?? {}, undefined, "ball").report;
};

const D = Decimal.clone({ precision: 80 });
const JUST = new D(1).add(new D(2).pow(-52));
const NEG0 = new D(-0);
const POS0 = new D(0);

function partText(r: ExactReport, side: "re" | "im"): string {
  const part = r.parts?.[side];
  if (!part) return r.unverified ? "refused" : "missing";
  if (part.kind === "bound") return `bound ${part.n}`;
  return `${part.kind}:${part.text}`;
}

const PARSED: [string, string][] = [
  ["arcsin(2)", "1.570796326795 + 1.316957896925i"],
  ["arcsin(-2)", "−1.570796326795 + 1.316957896925i"],
  ["arccos(2)", "−1.316957896925i"],
  ["arccos(-2)", "3.14159265359 − 1.316957896925i"],
  ["arcsin(1)", "1.570796326795"],
  ["arcsin(-1)", "−1.570796326795"],
  ["arccos(1)", "0 − 0i"],
  ["arccos(-1)", "3.14159265359"],
  ["arcsin(1+2^(-52))", "1.570796326795 + 2.107342425545×10^−8i"],
  ["arccos(1+2^(-52))", "−2.107342425545×10^−8i"],
  ["arcsin(-(1+2^(-52)))", "−1.570796326795 + 2.107342425545×10^−8i"],
  ["arccos(-(1+2^(-52)))", "3.14159265359 − 2.107342425545×10^−8i"],
  // Not in the pin table. Same rule: asin(3+0i) = π/2 + i·arcosh(3).
  ["arcsin(3)", "1.570796326795 + 1.762747174039i"],
  // Typed x−0i. The ball promotes these to +0; the sign is still −0 (G.5.2).
  ["arcsin(2-0*i)", "1.570796326795 − 1.316957896925i"],
  ["arcsin(2-i*0)", "1.570796326795 − 1.316957896925i"],
  ["arcsin(2-0*i)+1", "2.570796326795 − 1.316957896925i"],
  ["arcsin(2-i*sin(0))", "1.570796326795 − 1.316957896925i"],
  // sin(π) is an exact 0 here, and no rule gives that zero a sign: refused.
  ["arcsin(2-i*sin(pi))", "refused"],
  ["arcsin(1+2^(-52)-0*i)", "1.570796326795 − 2.107342425545×10^−8i"],
  ["arccos(1+2^(-52)-0*i)", "2.107342425545×10^−8i"],
  ["arccos(2-0*i)", "1.316957896925i"],
  ["arccos(2-i*0)", "1.316957896925i"],
  ["arccos(2-i*(1-1))", "1.316957896925i"],
  // A pure real just below −1 is Im +0: π minus a positive imag. A word-built
  // −1−ε used to keep the other bank.
  ["arccos(-1-10^(-16))", "3.14159265359 − 1.414213562373×10^−8i"],
  ["arccos(-1-10^(-30))", "3.14159265359 − 1.414213562373×10^−15i"],
  ["arccos(-1-10^(-60))", "3.14159265359 − 1.414213562373×10^−30i"],
  ["arccos(-1-10^(-200))", "3.14159265359 − 1.414213562373×10^−100i"],
  ["arccos(-1-2^(-60))", "3.14159265359 − 1.317089015965×10^−9i"],
  ["arccos(-exp(10^(-20)))", "3.14159265359 − 1.414213562373×10^−10i"],
  // Real atanh beyond the cut is Annex G with +0i (+iπ/2); explicit −0i flips to −iπ/2.
  ["artanh(2)", "0.549306144334 + 1.570796326795i"],
  ["artanh(-2)", "−0.549306144334 + 1.570796326795i"],
  ["artanh(2-0*i)", "0.549306144334 − 1.570796326795i"],
  ["artanh(-2-0*i)", "−0.549306144334 − 1.570796326795i"],
  ["artanh(2-i*sin(pi))", "refused"],
  ["arccos(sqrt(2^(10^(-30))))+1", "1 − 8.325546111577×10^−16i"],
  ["arcosh(ln(2^(10^(-30)))+1)", "1.177410022515×10^−15"],
  // Non-finite 0 - inf*i must never be typed as 0 - 0i or stamped cutImag = -1.
  ["arcsin(0-inf*i)", "refused"],
  ["arccos(0-inf*i)", "refused"],
  ["artanh(0-inf*i)", "refused"],
];

/** Already-built x±0i. The typed `(-0)*i` sum is refused, so that sign is on the input. Typed `x-0*i` is in PARSED. */
const BUILT: [string, number, number, string, string][] = [
  ["arcsin", 1, 0, "1.570796326795", "exact:0"],
  ["arcsin", 1, -0, "1.570796326795", "exact:−0"],
  ["arccos", 1, 0, "0 − 0i", "exact:−0"],
  ["arccos", 1, -0, "0", "exact:0"],
  ["arcsin", -1, 0, "−1.570796326795", "exact:0"],
  ["arcsin", -1, -0, "−1.570796326795", "exact:−0"],
  ["arccos", -1, 0, "3.14159265359", "exact:−0"],
  ["arccos", -1, -0, "3.14159265359", "exact:0"],
  ["arcsin", 2, 0, "1.570796326795 + 1.316957896925i", "digits:1.316957896925"],
  ["arcsin", 2, -0, "1.570796326795 − 1.316957896925i", "digits:−1.316957896925"],
  ["arccos", 2, 0, "−1.316957896925i", "digits:−1.316957896925"],
  ["arccos", 2, -0, "1.316957896925i", "digits:1.316957896925"],
  ["arcsin", -2, 0, "−1.570796326795 + 1.316957896925i", "digits:1.316957896925"],
  ["arcsin", -2, -0, "−1.570796326795 − 1.316957896925i", "digits:−1.316957896925"],
  ["arccos", -2, 0, "3.14159265359 − 1.316957896925i", "digits:−1.316957896925"],
  ["arccos", -2, -0, "3.14159265359 + 1.316957896925i", "digits:1.316957896925"],
];

const OUTSIDE: [string, Decimal, Decimal, string][] = [
  ["arcsin", JUST, POS0, "1.570796326795 + 2.107342425545×10^−8i"],
  ["arcsin", JUST, NEG0, "1.570796326795 − 2.107342425545×10^−8i"],
  ["arccos", JUST, POS0, "−2.107342425545×10^−8i"],
  ["arccos", JUST, NEG0, "2.107342425545×10^−8i"],
  ["arcsin", JUST.neg(), POS0, "−1.570796326795 + 2.107342425545×10^−8i"],
  ["arcsin", JUST.neg(), NEG0, "−1.570796326795 − 2.107342425545×10^−8i"],
  ["arccos", JUST.neg(), POS0, "3.14159265359 − 2.107342425545×10^−8i"],
  ["arccos", JUST.neg(), NEG0, "3.14159265359 + 2.107342425545×10^−8i"],
];

/**
 * The x−0i forms on every route (Annex G type-aware truth, gen.mts in the
 * review of #229). The circuit folds (2 − 0·i)·1, −((−2) + 0·i) and the real 2
 * to one node, so the parser follows the types and stamps the −0; a loaded
 * word reads the stamped circuit. A route may refuse; it may not certify the
 * other bank. The typed route must give the value. (source, x, y, value, keys)
 * where keys is the same expression as key presses, or null.
 */
type Keys = string | [string, Keys] | [string, Keys, Keys];
const MINUS_ZERO_I: Keys = ["mul", "0", "i"];
const ROUTES: [string, string, string, string, Keys | null][] = [
  ["arcsin(2-0*i)", "0", "0", "1.570796326795 − 1.316957896925i", ["arcsin", ["sub", "2", MINUS_ZERO_I]]],
  ["arcsin(2-i*0)", "0", "0", "1.570796326795 − 1.316957896925i", null],
  ["arccos(2-0*i)", "0", "0", "1.316957896925i", ["arccos", ["sub", "2", MINUS_ZERO_I]]],
  ["arcsin((2-0*i)*1)", "0", "0", "1.570796326795 − 1.316957896925i", ["arcsin", ["mul", ["sub", "2", MINUS_ZERO_I], "1"]]],
  ["arcsin(2-0*i+1-1)", "0", "0", "1.570796326795 − 1.316957896925i", null],
  ["arcsin((2-0*i)/2*2)", "0", "0", "1.570796326795 − 1.316957896925i", null],
  ["arcsin(2*(1-0*i))", "0", "0", "1.570796326795 − 1.316957896925i", null],
  ["arcsin(-((-2)+0*i))", "0", "0", "1.570796326795 − 1.316957896925i", ["arcsin", ["minus", ["add", "-2", MINUS_ZERO_I]]]],
  ["arcsin(0-((-2)+0*i))", "0", "0", "1.570796326795 − 1.316957896925i", null],
  ["arcsin(((-2)+0*i)*(-1))", "0", "0", "1.570796326795 − 1.316957896925i", null],
  ["arccos(-((-2)+0*i))", "0", "0", "1.316957896925i", null],
  ["arcsin((1.5-0*i)*1)", "0", "0", "1.570796326795 − 0.962423650119i", null],
  ["arcsin(2+0/i)", "0", "0", "1.570796326795 − 1.316957896925i", null],
  ["arcsin(2-sin(0)*i)", "0", "0", "1.570796326795 − 1.316957896925i", null],
  // (−2 + 0i) − 0i keeps +0: (+0) − (+0) is +0. The left operand is not a real.
  ["arcsin((-2)+0*i-0*i)", "0", "0", "−1.570796326795 + 1.316957896925i", null],
  ["arcsin(2-0/i)", "0", "0", "1.570796326795 + 1.316957896925i", null],
  ["arcsin(2-0*i)+1", "0", "0", "2.570796326795 − 1.316957896925i", ["add", ["arcsin", ["sub", "2", MINUS_ZERO_I]], "1"]],
  ["-arcsin(2-0*i)", "0", "0", "−1.570796326795 + 1.316957896925i", null],
  ["2*arcsin(2-0*i)", "0", "0", "3.14159265359 − 2.63391579385i", null],
  ["arccos(-1-10^(-16)-0*i)", "0", "0", "3.14159265359 + 1.414213562373×10^−8i", null],
  // Fields: a complex field keeps its imaginary zero through −, ·(−1), ·1 and 0 − x.
  ["arcsin(x)", "2-0*i", "0", "1.570796326795 − 1.316957896925i", ["arcsin", "x"]],
  ["arcsin(x*1)", "2-0*i", "0", "1.570796326795 − 1.316957896925i", ["arcsin", ["mul", "x", "1"]]],
  ["arcsin(x*y)", "2-0*i", "1", "1.570796326795 − 1.316957896925i", ["arcsin", ["mul", "x", "y"]]],
  ["arcsin(-x)", "-2+0*i", "0", "1.570796326795 − 1.316957896925i", ["arcsin", ["minus", "x"]]],
  ["arcsin(x*(-1))", "-2+0*i", "0", "1.570796326795 − 1.316957896925i", ["arcsin", ["mul", "x", "-1"]]],
  ["arcsin(0-x)", "-2+0*i", "0", "1.570796326795 − 1.316957896925i", ["arcsin", ["sub", "0", "x"]]],
  ["arcsin(y-x)", "-2+0*i", "0", "1.570796326795 − 1.316957896925i", ["arcsin", ["sub", "y", "x"]]],
  ["arccos(-x)", "-2+0*i", "0", "1.316957896925i", ["arccos", ["minus", "x"]]],
  ["arcsin(x-0*i)", "-2+0*i", "0", "−1.570796326795 + 1.316957896925i", null],
  // A real is still +0 on every route.
  ["arcsin(2)", "0", "0", "1.570796326795 + 1.316957896925i", ["arcsin", "2"]],
  // arcosh of 0 − 0i is −iπ/2. The −0 must not slip past the sign-reader refusal (C4).
  ["arcosh(x*y-0*i)", "2", "0", "refused", null],
  // Real and −0i atanh and near-cut ±1±ε routes.
  ["artanh(2)", "0", "0", "0.549306144334 + 1.570796326795i", ["artanh", "2"]],
  ["artanh(-2)", "0", "0", "−0.549306144334 + 1.570796326795i", ["artanh", "-2"]],
  ["artanh(2-0*i)", "0", "0", "0.549306144334 − 1.570796326795i", ["artanh", ["sub", "2", MINUS_ZERO_I]]],
  ["artanh(x)", "2-0*i", "0", "0.549306144334 − 1.570796326795i", ["artanh", "x"]],
  ["artanh(-x)", "-2+0*i", "0", "0.549306144334 − 1.570796326795i", ["artanh", ["minus", "x"]]],
  ["arcsin(1+10^(-30))", "0", "0", "1.570796326795 + 1.414213562373×10^−15i", null],
  ["arcsin(-1-10^(-30)-0*i)", "0", "0", "−1.570796326795 − 1.414213562373×10^−15i", null],
  // asinh(2) and acosh(3) are real-typed (C99 G.7): their negation is a plain negative real, which promotes with +0i (upper bank).
  ["arcsin(-asinh(2))", "0", "0", "−1.570796326795 + 0.910203733965i", null],
  ["artanh(-asinh(2))", "0", "0", "−0.853119467441 + 1.570796326795i", null],
  ["arcsin(-acosh(3))", "0", "0", "−1.570796326795 + 1.167638751208i", null],
  ["artanh(-acosh(3))", "0", "0", "−0.643527098981 + 1.570796326795i", null],
];

function routeCert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}
function routeWire(node: Node): string {
  const packed = packCircuit(node);
  return routeCert(reportUnpacked(packed.tokens, packed.root, 80_000).report);
}
function loadedNode(source: string, x: string, y: string): Node | null {
  const word = variableRpnFromNode(compileExpression(source, { x: V("x"), y: V("y") }), 100_000);
  if (!word) return null;
  const text = Array.isArray(word) ? word.join("") : word;
  const bound: Record<string, Node> = {};
  if (text.includes("x")) bound.x = readScalar(x, "x");
  if (text.includes("y")) bound.y = readScalar(y, "y");
  const item: Entry = entry(nodeFromRpn(text.split("")), text, "exact", {}, bound);
  return item.target ?? item.node;
}
function keyEntry(keys: Keys, fields: Record<string, string>): Entry {
  if (typeof keys === "string") {
    if (keys !== "x" && keys !== "y") return entry(readScalar(keys, "x"), keys, "exact");
    const item = entry(nodeFromRpn([keys]), keys, "exact", {}, { [keys]: readScalar(fields[keys] ?? "0", keys) });
    item.fieldTexts = { [keys]: fields[keys] ?? "0" };
    return item;
  }
  if (keys.length === 2) {
    const arg = keyEntry(keys[1], fields);
    const pressed = pressUnary(keys[0], arg);
    const item = entry(pressed.node, keys[0], "exact", arg.bound, arg.boundNodes, arg.skipAgreement, pressed.target);
    item.fieldTexts = arg.fieldTexts;
    return item;
  }
  const left = keyEntry(keys[1], fields);
  const right = keyEntry(keys[2], fields);
  const pressed = pressBinary(keys[0], left, right);
  const item = entry(pressed.node, keys[0], "exact", pressed.bound, pressed.boundNodes, pressed.skipAgreement, pressed.target);
  item.fieldTexts = { ...left.fieldTexts, ...right.fieldTexts };
  return item;
}

/** The series blow-up. These trees were 10^12–10^17 presses before the narrow-range reading. */
const PRESS: [string, string, bigint][] = [
  ["arccos(sin(10^(-6)))", "1.570795326795", BigInt(100_000)],
  ["arccos(sin(10^(-8)))", "1.570796316795", BigInt(100_000)],
  ["arcsin(sin(10^(-7)))", "1×10^−7", BigInt(100_000)],
];

const checkModule: CheckModule = {
  id: 240,
  weight: 8000,
  run(ctx) {
    const both = (label: string, node: Node, want: string, env?: Record<string, Z>) => {
      const got = text(app(node, env ?? {}));
      if (got !== want) ctx.fail(`FAIL check 240 ${label}: got ${got}, want ${want}`);
      const sent = text(env ? wireOf(node, env) : wireOf(node));
      if (sent !== want) ctx.fail(`FAIL check 240 ${label} (worker): got ${sent}, want ${want}`);
    };
    for (const [source, want] of PARSED) both(source, compileExpression(source, {}), want);
    for (const [name, re, im, want, imag] of BUILT) {
      const sign = Object.is(im, -0) ? "−0" : String(im);
      const label = `${name}(${re}${sign === "−0" ? "−0i" : "+0i"})`;
      const node = applyUnaryNode(name, input({ re, im }, "z"));
      both(label, node, want);
      const imagApp = partText(app(node), "im");
      if (imagApp !== imag) ctx.fail(`FAIL check 240 ${label} imag: got ${imagApp}, want ${imag}`);
      const imagWire = partText(wireOf(node), "im");
      if (imagWire !== imag) ctx.fail(`FAIL check 240 ${label} imag (worker): got ${imagWire}, want ${imag}`);
    }
    for (const [name, re, im, want] of OUTSIDE) {
      const sign = im.isZero() && im.isNeg() ? "−0" : "+0";
      const label = `${name}(${re.isNeg() ? "−" : ""}(1+2^−52)${sign}i)`;
      const node = compileExpression(`${name}(x)`, { x: V("x") });
      const env = { x: { re, im } };
      both(label, node, want, env);
    }
    for (const [source, x, y, want, keys] of ROUTES) {
      const label = `${source} at x=${x}, y=${y}`;
      const typedNode = compileSubmission(source, x, y).node;
      const routes: [string, string][] = [
        ["typed", routeCert(ballExactReport(typedNode, {}, { maxNodes: 80_000 }))],
        ["wire", routeWire(typedNode)],
      ];
      // The loaded word of a C4 zero (0 − 0i) is the parked sign-reader work (#216).
      const loaded = want === "refused" ? null : loadedNode(source, x, y);
      if (loaded) {
        routes.push(["loaded", routeCert(ballExactReport(loaded, {}, { maxNodes: 80_000 }))]);
        routes.push(["loaded-wire", routeWire(loaded)]);
      }
      if (keys) {
        const item = keyEntry(keys, { x, y });
        const node = item.target ?? item.node;
        routes.push(["keys", routeCert(ballExactReport(node, {}, { maxNodes: 80_000 }))]);
        routes.push(["keys-wire", routeWire(node)]);
      }
      for (const [route, got] of routes) {
        // The typed route certifies; another route may refuse but never take the other bank.
        // A loaded word may leave the real part of acos's 0 as a tiny enclosure.
        const shown = got.replace(/^\(\|Re\| < 10\^[−-]\d+\) \+ /, "");
        const fine = got === want || (route !== "typed" && route !== "wire" && (got === "refused" || (route.startsWith("loaded") && shown === want)));
        if (!fine) ctx.fail(`FAIL check 240 ${route} ${label}: got ${got}, want ${want}`);
      }
    }
    for (const [source, want, cap] of PRESS) {
      const node = compileExpression(source, {});
      both(source, node, want);
      const presses = circuitStats(node).rpnLength;
      if (presses > cap) ctx.fail(`FAIL check 240 ${source} presses ${presses} above ${cap}`);
    }
  },
};

export default checkModule;
