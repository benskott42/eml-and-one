import { ballExactReport } from "../ball-report";
import { input, substituteFields, V, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * Annex G for an explicit imaginary zero on the real cuts of atanh and acos.
 * The sign of that zero picks the side. A bare real stays on mpmath's bank.
 * Magnitudes are the engine's twelve-digit screen text (the expected-values
 * file rounds the same numbers shorter). atanh(4+0i) is not its own row there.
 */

const ball = (n: Node) => shown(ballExactReport(n, {}, { maxNodes: 40_000 }));
const wire = (n: Node) => {
  const p = packCircuit(n);
  return shown(reportUnpacked(p.tokens, p.root, 40_000, {}, undefined, "ball").report);
};

const leaf = (re: number, im: number, label: string) => input({ re, im }, label);

function typed(fn: "atanh" | "acos", re: number, im: number): Node {
  const sign = Object.is(im, -0) ? "−0" : "+0";
  return compileExpression(`${fn}(x)`, { x: leaf(re, im, `${fn}(${re}${sign}i)`) });
}

function word(fn: "atanh" | "acos", re: number, im: number): Node {
  const sign = Object.is(im, -0) ? "−0" : "+0";
  const arg = leaf(re, im, `word ${fn}(${re}${sign}i)`);
  return substituteFields(compileExpression(`${fn}(x)`, { x: V("x") }), { x: arg });
}

const PLUS = " + ";
const MINUS = " − ";
const HALF_LN3 = "0.549306144334";
const HALF_TURN = "1.570796326795i";
const ARCOSH2 = "1.316957896925i";
const PI = "3.14159265359";

// atanh(x±0i) = ½ ln((x+1)/(x−1)) ± iπ/2. acos(x±0i) = 0 ∓ i arcosh(x) for x>1,
// and π ∓ i arcosh(|x|) for x<−1.
const CUT: [string, Node, string][] = [
  ["atanh(2+0i)", typed("atanh", 2, 0), `${HALF_LN3}${PLUS}${HALF_TURN}`],
  ["atanh(2−0i)", typed("atanh", 2, -0), `${HALF_LN3}${MINUS}${HALF_TURN}`],
  ["atanh(−2+0i)", typed("atanh", -2, 0), `−${HALF_LN3}${PLUS}${HALF_TURN}`],
  ["atanh(−2−0i)", typed("atanh", -2, -0), `−${HALF_LN3}${MINUS}${HALF_TURN}`],
  ["acos(2+0i)", typed("acos", 2, 0), `−${ARCOSH2}`],
  ["acos(2−0i)", typed("acos", 2, -0), ARCOSH2],
  ["acos(−2+0i)", typed("acos", -2, 0), `${PI}${MINUS}${ARCOSH2}`],
  ["acos(−2−0i)", typed("acos", -2, -0), `${PI}${PLUS}${ARCOSH2}`],
  // Unfiled neighbor: ½ ln((4+1)/(4−1)) = ½ ln(5/3), upper bank.
  ["atanh(4+0i)", typed("atanh", 4, 0), `0.255412811883${PLUS}${HALF_TURN}`],
];

const WORD: [string, Node, string][] = [
  ["word atanh(2+0i)", word("atanh", 2, 0), `${HALF_LN3}${PLUS}${HALF_TURN}`],
  ["word atanh(2−0i)", word("atanh", 2, -0), `${HALF_LN3}${MINUS}${HALF_TURN}`],
  ["word acos(2+0i)", word("acos", 2, 0), `−${ARCOSH2}`],
  ["word acos(2−0i)", word("acos", 2, -0), ARCOSH2],
  ["word atanh(4+0i)", word("atanh", 4, 0), `0.255412811883${PLUS}${HALF_TURN}`],
];

// A bare real, and a typed 0·i that collapses before the cut, stay on mpmath's bank.
const BARE: [string, string][] = [
  ["atanh(2)", `${HALF_LN3}${MINUS}${HALF_TURN}`],
  ["atanh(-2)", `−${HALF_LN3}${PLUS}${HALF_TURN}`],
  ["acos(2)", ARCOSH2],
  ["acos(-2)", `${PI}${MINUS}${ARCOSH2}`],
  ["atanh(2+0*i)", `${HALF_LN3}${MINUS}${HALF_TURN}`],
  ["acos(2+0*i)", ARCOSH2],
];

const checkModule: CheckModule = {
  id: 238,
  weight: 3000,
  run(ctx) {
    const check = (label: string, node: Node, want: string) => {
      const got = ball(node);
      if (got !== want) ctx.fail(`FAIL check 238 ${label}: got ${got}, want ${want}`);
      const sent = wire(node);
      if (sent !== want) ctx.fail(`FAIL check 238 ${label} (worker): got ${sent}, want ${want}`);
    };
    for (const [label, node, want] of CUT) check(label, node, want);
    for (const [label, node, want] of WORD) check(label, node, want);
    for (const [source, want] of BARE) check(source, compileExpression(source, {}), want);
  },
};

export default checkModule;
