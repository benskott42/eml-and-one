import { ballExactReport } from "../ball-report";
import { engineEnclose } from "../ball-engine";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";
import type { Node } from "../node";

/**
 * Out 6: a pure Gaussian-rational circuit certifies from the rational itself,
 * including cancellations whose gates never return a ball.
 *
 * Registered in check-shards.json. docs/known-limitations.md Out 6 states
 * the lane's scope: exact on a pure Gaussian-rational circuit, off otherwise.
 */

function shown(report: ExactReport): string {
  return report.unverified ? `REFUSED:${report.ballReason ?? "?"}` : reportText(report).replace(/​/g, "");
}

function both(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: shown(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: shown(ballExactReport(unpackCircuit(packed.tokens, packed.root), {}, { maxNodes: 80_000 })),
  };
}

const checkModule: CheckModule = {
  id: 270,
  weight: 60000,
  run(ctx) {
    const eq = (source: string, want: string) => {
      const got = both(compileExpression(source, {}));
      if (got.app !== want) ctx.fail(`FAIL gaussian app ${source} got="${got.app}" want="${want}"`);
      if (got.wire !== want) ctx.fail(`FAIL gaussian wire ${source} got="${got.wire}" want="${want}"`);
    };

    // AC-1. The check-150 family, app and wire, at the exact rational.
    for (const n of [160, 200, 233, 300]) {
      const n2 = 2 * n;
      eq(`(10^${n}+i)/(10^${n}-i)-1`, `−2×10^−${n2} + 2×10^−${n}i`);
      eq(`i*((10^${n}+i)/(10^${n}-i)-1)`, `−2×10^−${n} − 2×10^−${n2}i`);
      eq(`((10^${n}+i)/(10^${n}-i)-1)*(2*i)`, `−4×10^−${n} − 4×10^−${n2}i`);
      eq(`10^${n}/(10^${n}+i)-1`, `−1×10^−${n2} − 1×10^−${n}i`);
      eq(`(10^${n}/(10^${n}+i)-1)/i`, `−1×10^−${n} + 1×10^−${n2}i`);
      eq(`(10^${n}+i)*(10^${n}-i)/10^${n2}-1`, `1×10^−${n2}`);
    }
    eq("(10^220+i)*(10^220-i)/10^440-1", "1×10^−440");
    eq("(10^400+i)*(10^400-i)/10^800-1", "1×10^−800");
    // A recorded decimal is in the lane, including 10^(−k) for k ≤ 1000 (check 266).
    eq("(10^160+10^-160*i)/10^160-1", "1×10^−320i");
    eq("(10^200+10^(-200)*i)/10^200-1", "1×10^−400i");
    eq("(10^233+1e-233*i)/10^233-1", "1×10^−466i");
    eq("(10^300+1e-300*i)/10^300-1", "1×10^−600i");
    eq("(10^233+10^-233*i)/10^233-1", "1×10^−466i");
    eq("(10^300+10^-300*i)/10^300-1", "1×10^−600i");
    eq("(10^300+10^(-300)*i)/10^300-1", "1×10^−600i");

    // Small Gaussian rationals, and rows the lane must not take over.
    eq("(1+2*i)/(3+4*i)", "0.44 + 0.08i");
    eq("(1+i)^-2", "−0.5i");
    eq("(10^300+2)^(-1)", "1×10^−300");
    eq("4*i+0.5*i", "4.5i");
    eq("(1+i)+(-1)", "i");
    eq("(-2-10^(-20)*i)+(-2+10^(-20)*i)", "−4");
    eq("(10^(-236)+10^(-236)*i)^2", "2×10^−472i");

    // AC-3. A square root of a non-rational, and π, stay off the lane.
    // sqrt(−1) is the imaginary-unit word, so a quotient written with it is the rational.
    eq("sqrt(-1)", "i");
    eq("sqrt((1+i)*(1-i))", "1.414213562373");
    eq("(1+2*i)/(3+4*i)+pi", "3.58159265359 + 0.08i");
    eq("acos(((pi)/(pi)))", "|Re| < 10^−238, |Im| < 10^−238");
    eq("10^233/(10^233+sqrt(-1))-1", "−1×10^−466 − 1×10^−233i");

    // AC-4. An exact 0 is not certified by the lane, and a refusal stays a refusal.
    eq("(1+i)*(1-i)-2", "REFUSED:fail");
    eq("i*0", "0");
    eq("(0+0*i)*i", "REFUSED:structural:unverified");
    eq("6*i+(-6*i)", "|Re| < 10^−474, |Im| < 10^−474");
    // The cancelled real part is the exact decimal. The lane prints it; a bound would hide it.
    eq("((1+10^-500)-1)+i/2", "1×10^−500 + 0.5i");
    eq("(10^(-600)+i)+i", "1×10^−600 + 2i");

    // AC-7. Past the digit cap, or a literal past DECIMAL_SCALE_MAX with no
    // recorded decimal, the lane stays off and the row is what it was.
    eq("(10^600+i)*(10^600-i)/10^1200-1", "REFUSED:fail");
    eq("1e-1100+i", "(|Re| < 10^−476) + i");
    eq("1e1100+i", "1×10^1100 + i");
    eq("1/(10^-900+10^900*i)", "(|Re| < 10^−1371) − 1×10^−900i");
    eq("1/(1e-900+1e900*i)", "(|Re| < 10^−1371) − 1×10^−900i");
    eq("1/(0)", "∞");
    eq("(1+i)/(0)", "∞ + ∞i");
    eq("1/(0+0*i)", "REFUSED:structural:unverified");

    // AC-6. A relative 10^−30 mutant of an exact lane value is outside the
    // outward rounding (radius 0, or one ulp at the rung). The walk refuses.
    // The digit-cap row is not a lane value, so the same mutant does not certify it.
    const perturb = { num: BigInt(1), den: BigInt(10) ** BigInt(30) };
    const mismatch = (source: string, want: string) => {
      const enc = engineEnclose(compileExpression(source, {}), {}, 120, { gaussianPerturb: perturb, maxNodes: 80_000 });
      const got = enc.ok ? "ok" : enc.reason;
      if (got !== want) ctx.fail(`FAIL gaussian perturb ${source} got="${got}" want="${want}"`);
    };
    mismatch("(1+2*i)/(3+4*i)", "gaussian-mismatch");
    mismatch("(10^233+i)*(10^233-i)/10^466-1", "gaussian-mismatch");
    mismatch("(10^300+i)*(10^300-i)/10^600-1", "gaussian-mismatch");
    mismatch("(10^600+i)*(10^600-i)/10^1200-1", "fail");
  },
};

export default checkModule;
