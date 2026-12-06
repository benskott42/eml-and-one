import Decimal from "decimal.js";
import { ballExactReport } from "../ball-report";
import { applyUnaryNode } from "../library";
import { circuitStats, input, V, type Node } from "../node";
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
  ["arccos(1)", "0"],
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
  ["arcsin(2-i*sin(pi))", "1.570796326795 − 1.316957896925i"],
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
];

/** Already-built x±0i. The typed `(-0)*i` sum is refused, so that sign is on the input. Typed `x-0*i` is in PARSED. */
const BUILT: [string, number, number, string, string][] = [
  ["arcsin", 1, 0, "1.570796326795", "exact:0"],
  ["arcsin", 1, -0, "1.570796326795", "exact:−0"],
  ["arccos", 1, 0, "0", "exact:−0"],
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
    for (const [source, want, cap] of PRESS) {
      const node = compileExpression(source, {});
      both(source, node, want);
      const presses = circuitStats(node).rpnLength;
      if (presses > cap) ctx.fail(`FAIL check 240 ${source} presses ${presses} above ${cap}`);
    }
  },
};

export default checkModule;
