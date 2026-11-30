import { ballExactReport } from "../ball-report";
import { exactReport, formatExact, reportText } from "../exact";
import { compileExpression } from "../parse";
import type { CheckModule } from "./_types";

/**
 * arcsin of |z| < 10^(−60) (and asinh, acos through it) is a short Taylor polynomial
 * (library.ts arcsinSeries). It was marked unverified; it now records its dropped tail,
 * under 2·|z|^(2·terms+3), as a series error. Today's engine keeps its values, the ball
 * engine certifies them through that remainder, and a cancellation that exposes the tail
 * is still not an exact 0 in either.
 */
const CERTIFIED: Array<[string, string, string]> = [
  // Today's engine prints the real value. The ball's imaginary part is a bound around the true 0,
  // checked against 2,500-digit mpmath (the real digits match; |Im| is below 10^(−N)).
  ["asinh(exp(-1000))", "5.075958897549×10^−435", "5.075958897549×10^−435 + (0 to 2258 digits)i"],
  ["asinh(1e-240)", "1×10^−240", "1×10^−240 + (0 to 1675 digits)i"],
  ["asinh(1e-290)", "1×10^−290", "1×10^−290 + (0 to 762 digits)i"],
  ["acos(exp(-1000))", "1.570796326795", "1.570796326795 + (0 to 235 digits)i"],
  // The same rows in the round-9 spelling. asinh(10^(−240)) and asinh(10^(−290))
  // keep a different imaginary bound than the 1e-240 forms above; both match mpmath.
  ["acos((exp(-1000)))", "1.570796326795", "1.570796326795 + (0 to 235 digits)i"],
  ["asinh((exp(-1000)))", "5.075958897549×10^−435", "5.075958897549×10^−435 + (0 to 2258 digits)i"],
  ["asinh((10^(-240)))", "1×10^−240", "1×10^−240 + (0 to 473 digits)i"],
  ["asinh(((10^(-240))*(1e-50)))", "1×10^−290", "1×10^−290 + (0 to 2025 digits)i"],
  ["(acos((10^(-236)+10^(-236)*i))*(10^(-236)+10^(-236)*i))", "1.570796326795×10^−236 + 1.570796326795×10^−236i", "1.570796326795×10^−236 + 1.570796326795×10^−236i"],
  // (tan(atan(10^(−400))))^0 is 1. The base is a past-cap decade, so it is finite.
  ["((tan(atan((10^(-400)))))^(0))", "1", "1"],
  // tan(10^(−320)) / (ln(10^(−320)) / (10^(−130) − 1/2)). Float magnitude of the
  // denominator is ∞; the exact value is this multiple of 10^(−324).
  ["(((tan((1e-320)))^(1))/(ln((1e-320))/((10^(-130))-(0.5))))", "6.785851279738×10^−324", "6.785851279738×10^−324"],
];
const NOT_ZERO = ["asinh(1e-240)-1e-240", "(asinh(1e-240)+1)-(1e-240+1)"];

const checkModule: CheckModule = {
  id: 183,
  weight: 20000,
  run(ctx) {
    for (const [source, todayWant, ballWant] of CERTIFIED) {
      const node = compileExpression(source, {});
      const today = exactReport(node);
      const todayText = today.unverified ? null : formatExact(today.value);
      if (todayText !== todayWant) ctx.fail(`FAIL arcsin-tiny today ${source}: got ${todayText ?? "refused"} want ${todayWant}`);
      const ball = ballExactReport(node, {}, { deadline: performance.now() + 60_000 });
      const ballText = ball.unverified ? null : reportText(ball);
      if (ballText !== ballWant) ctx.fail(`FAIL arcsin-tiny ball ${source}: got ${ballText ?? "refused"} want ${ballWant}`);
    }
    for (const source of NOT_ZERO) {
      const today = exactReport(compileExpression(source, {}));
      if (!today.unverified && today.value.re.isZero() && today.value.im.isZero()) ctx.fail(`FAIL arcsin-tiny today ${source}: an exact 0`);
    }
  },
};

export default checkModule;
