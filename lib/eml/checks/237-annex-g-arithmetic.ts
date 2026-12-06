import { engineEnclose } from "../ball-engine";
import { ballExactReport } from "../ball-report";
import { V } from "../node";
import { compileExpression } from "../parse";
import type { ExactReport } from "../report";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * Annex G G.5.1 and G.5.2 on the ball engine. A real or an imaginary is not
 * promoted to complex before the operation, so a signed zero on the unused
 * part is never added in.
 *
 * Pins are the rows of signed-zero-expected-values.md that differ from fully
 * promoted arithmetic (row 7, and the −4 construction in trap 1), plus one
 * neighbor that file does not list: (1 + i·(+0))·i. Screen text drops a ±0
 * part beside a zero of the other kind, so the pin is the parts.
 */
const z = (re: number, im: number) => ({ re, im });

function reportOf(src: string, env: Record<string, { re: number; im: number }>): ExactReport {
  const vars: Record<string, ReturnType<typeof V>> = {};
  for (const name of Object.keys(env)) vars[name] = V(name);
  return ballExactReport(compileExpression(src, vars), env, { maxNodes: 40_000 });
}

function signText(neg: boolean): "0" | "−0" {
  return neg ? "−0" : "0";
}

const checkModule: CheckModule = {
  id: 237,
  weight: 400,
  run(ctx) {
    const expectParts = (label: string, src: string, env: Record<string, { re: number; im: number }>, re: string, im: string) => {
      const report = reportOf(src, env);
      const text = shown(report);
      if (text === "unverified" || text.includes("disagrees")) ctx.fail("FAIL check 237", label, text);
      const parts = report.parts;
      const got = parts && parts.re.kind !== "bound" && parts.im.kind !== "bound" ? `${parts.re.text}+${parts.im.text}i` : text;
      if (got !== `${re}+${im}i`) ctx.fail("FAIL check 237", label, "got", got, "want", `${re}+${im}i`);
      if (report.value.re.isZero() !== (re === "0" || re === "−0") || (report.value.re.isZero() && report.value.re.isNeg() !== (re === "−0"))) {
        ctx.fail("FAIL check 237 value re", label, signText(report.value.re.isNeg()));
      }
      if (report.value.im.isZero() !== (im === "0" || im === "−0") || (report.value.im.isZero() && report.value.im.isNeg() !== (im === "−0"))) {
        ctx.fail("FAIL check 237 value im", label, signText(report.value.im.isNeg()));
      }
    };

    // Row 7. Promoted i·(−0) is −0+(+0)i.
    expectParts("i*(−0)", "i*x", { x: z(-0, 0) }, "0", "−0");
    expectParts("(−0)*i", "x*i", { x: z(-0, 0) }, "0", "−0");
    // Row 7. Promoted (+0+0i)·i is +0+(+0)i. The complex zero is a real plus an imaginary, not a binding.
    expectParts("(+0+0i)*i", "(x+(i*z))*i", { x: z(0, 0), z: z(0, 0) }, "−0", "0");
    expectParts("i*(+0+0i)", "i*(x+(i*z))", { x: z(0, 0), z: z(0, 0) }, "−0", "0");
    // Row 7. Promoted (−0+0i)·i is +0+(+0)i. Both zero signs survive.
    expectParts("(−0+0i)*i", "(x+(i*z))*i", { x: z(-0, 0), z: z(0, 0) }, "−0", "−0");
    expectParts("i*(−0+0i)", "i*(x+(i*z))", { x: z(-0, 0), z: z(0, 0) }, "−0", "−0");
    // Row 7. (+0−0i)·i is +0+(+0)i under both conventions. Pin it so the imag sign is not dropped on the way in.
    expectParts("(+0−0i)*i", "(x+(i*z))*i", { x: z(0, 0), z: z(-0, 0) }, "0", "0");
    expectParts("i*(+0−0i)", "i*(x+(i*z))", { x: z(0, 0), z: z(-0, 0) }, "0", "0");
    // Trap 1, the real×complex scale. Promoted 2·(1−0i) adds (+0) onto the imaginary and prints +0.
    expectParts("2*(1−0i)", "x*y", { x: z(2, 0), y: z(1, -0) }, "2", "−0");
    expectParts("(1−0i)*2", "y*x", { x: z(2, 0), y: z(1, -0) }, "2", "−0");
    // Trap 1, G.5.2. Promoted −4+(−0i) is −4+(+0)i.
    expectParts("−4+(−0i)", "x+y", { x: z(-4, 0), y: z(0, -0) }, "−4", "−0");
    expectParts("(−0i)+(−4)", "y+x", { x: z(-4, 0), y: z(0, -0) }, "−4", "−0");
    expectParts("−4+i*(−0)", "-4+i*x", { x: z(-0, 0) }, "−4", "−0");

    // Not in the table. (1+(+0)i)·i = −( (+0)·1 ) + i·1 = −0+i. Promoted real part is +0.
    expectParts("(1+0i)*i", "(1+(i*z))*i", { z: z(0, 0) }, "−0", "1");

    // These agree with promoted arithmetic and with the real rows. They must stay.
    expectParts("i*(+0)", "i*x", { x: z(0, 0) }, "0", "0");
    const same = (src: string, want: string) => {
      const text = shown(reportOf(src, {}));
      if (text !== want) ctx.fail("FAIL check 237 control", src, "got", text, "want", want);
    };
    same("0*(-1)", "−0");
    same("(-0)+(-0)", "−0");
    same("i*0", "0");
    same("i*i", "−1");

    // The parser still refuses the literal product. The ball underneath is the Annex G value.
    const literal = compileExpression("i*(0*(-1))", {});
    const refused = ballExactReport(literal, {}, { maxNodes: 40_000 });
    if (!refused.unverified) ctx.fail("FAIL check 237 literal product was certified");
    const enc = engineEnclose(literal, {}, 40, { maxNodes: 40_000, words: true, signed: true });
    if (!enc.ok || enc.balls.length !== 1) ctx.fail("FAIL check 237 literal enclosure", enc.ok ? enc.balls.length : enc.reason);
    else {
      const b = enc.balls[0];
      if (!b || !b.re.exact || !b.im.exact || !b.re.v.isZero() || b.re.v.isNeg() || !b.im.v.isZero() || !b.im.v.isNeg()) {
        ctx.fail("FAIL check 237 literal i*(−0)", "want +0−0i");
      }
    }
  },
};

export default checkModule;
