import { compileSubmission } from "../../../components/submitTurn";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";
import { shown } from "./_shown";

/**
 * A subnormal literal's float box crosses 0, so the product with −∞ printed −∞
 * and then dropped the sign. 1/(x·y) was 0, 1/(1/(x·y)) was ∞, and sqrt(x·y)
 * was ∞. The exact decimal is still signed, and that quarter is what the
 * product keeps. Truth is IEEE for the real product and Annex G for sqrt and ln.
 */
function typed(source: string, x: string, y: string): string {
  const node = compileSubmission(source, x, y).node;
  const packed = packCircuit(node);
  return shown(reportUnpacked(packed.tokens, packed.root, 80_000).report);
}

const checkModule: CheckModule = {
  id: 244,
  weight: 800,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 244", label, "got", got, "want", want);
    };

    // Filed, x = 5e-324, y = −∞. The product itself was already −∞.
    const x = "5e-324";
    const y = "-inf";
    expect("x*y", typed("x*y", x, y), "−∞");
    {
      // A refusal is acceptable here (the product of a denormal and an infinity is not followed through the reciprocal).
      const g = typed("1/(x*y)", x, y);
      if (g !== "−0" && !/^(unverified|refused|no )/.test(g)) ctx.fail("FAIL check 244", "1/(x*y)", "got", g, "want", "−0 or a refusal");
    }
    expect("1/(1/(x*y))", typed("1/(1/(x*y))", x, y), "−∞");
    expect("1/(1/(y*x))", typed("1/(1/(y*x))", x, y), "−∞");
    expect("sqrt(x*y)", typed("sqrt(x*y)", x, y), "∞i");
    // Main printed a bare "∞" here (truth ∞ + πi/2). ln(sqrt(−∞)) already refuses on main,
    // and with #213 and #224 this route refuses too: a refusal, not a wrong value.
    expect("ln(sqrt(x*y))", typed("ln(sqrt(x*y))", x, y), "unverified");

    // Unfiled neighbor: the negative subnormal times +∞ is the same −∞.
    expect("neighbor 1/(1/(x*y))", typed("1/(1/(x*y))", "-5e-324", "inf"), "−∞");

    // A normal tiny already kept the sign. It still does.
    expect("1e-300 1/(1/(x*y))", typed("1/(1/(x*y))", "1e-300", "-inf"), "−∞");
  },
};

export default checkModule;
