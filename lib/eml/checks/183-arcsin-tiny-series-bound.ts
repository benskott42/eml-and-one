import { ballExactReport } from "../ball-report";
import { compileExpression } from "../parse";
import { reportText } from "../report";
import type { CheckModule } from "./_types";

/**
 * arcsin of |z| < 10^(−60) (and asinh, acos through it) is a short Taylor polynomial
 * (library.ts arcsinSeries). It was marked unverified; it now records its dropped tail,
 * under 2·|z|^(2·terms+3), as a series error. Today's engine keeps its values, the ball
 * engine certifies them through that remainder, and a cancellation that exposes the tail
 * is still not an exact 0 in either.
 */
const CERTIFIED: Array<[string, string]> = [
  ["asinh(exp(-1000))", "5.075958897549×10^−435"],
  ["asinh(1e-240)", "1×10^−240"],
  ["asinh(1e-290)", "1×10^−290"],
  ["acos(exp(-1000))", "1.570796326795"],
  // The same rows in the round-9 spelling.
  ["acos((exp(-1000)))", "1.570796326795"],
  ["asinh((exp(-1000)))", "5.075958897549×10^−435"],
  ["asinh((10^(-240)))", "1×10^−240"],
  ["asinh(((10^(-240))*(1e-50)))", "1×10^−290"],
  ["(acos((10^(-236)+10^(-236)*i))*(10^(-236)+10^(-236)*i))", "1.570796326795×10^−236 + 1.570796326795×10^−236i"],
  // (tan(atan(10^(−400))))^0 is 1. The base is a past-cap decade, so it is finite.
  ["((tan(atan((10^(-400)))))^(0))", "1"],
  // tan(10^(−320)) / (ln(10^(−320)) / (10^(−130) − 1/2)). Float magnitude of the
  // denominator is ∞; the exact value is this multiple of 10^(−324).
  ["(((tan((1e-320)))^(1))/(ln((1e-320))/((10^(-130))-(0.5))))", "6.785851279738×10^−324"],
];
const NOT_ZERO = ["asinh(1e-240)-1e-240", "(asinh(1e-240)+1)-(1e-240+1)"];

const checkModule: CheckModule = {
  id: 183,
  weight: 20000,
  run(ctx) {
    for (const [source, ballWant] of CERTIFIED) {
      const node = compileExpression(source, {});
      const ball = ballExactReport(node, {}, { deadline: performance.now() + 60_000 });
      const ballText = ball.unverified ? null : reportText(ball);
      if (ballText !== ballWant) ctx.fail(`FAIL arcsin-tiny ball ${source}: got ${ballText ?? "refused"} want ${ballWant}`);
    }
    for (const source of NOT_ZERO) {
      const ball = ballExactReport(compileExpression(source, {}));
      if (!ball.unverified && !ball.zeroBound && ball.value.re.isZero() && ball.value.im.isZero()) {
        ctx.fail(`FAIL arcsin-tiny ball ${source}: an exact 0`);
      }
    }
  },
};

export default checkModule;
