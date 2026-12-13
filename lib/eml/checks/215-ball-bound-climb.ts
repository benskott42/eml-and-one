import { ballExactReport, keeps } from "../ball-report";
import type { ExactPart, ExactParts } from "../exact-parts";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { exactPayload, reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A bound accepted at 240 digits is tried again at 480 (ball-report.ts climbBound).
 * The digits below were checked against 2,500-digit mpmath. In process and over the
 * packed wire the screen must get the same payload.
 */
const RESOLVED: ReadonlyArray<readonly [string, string]> = [
  ["(-5-10^(-300)*i)", "−5 − 1×10^−300i"],
  ["i*((10^200+i)/(10^200-i)-1)", "−2×10^−200 − 2×10^−400i"],
  ["asin(atanh(((10^(-500))-(10^(-240)))))", "−1×10^−240"],
  ["atan(tan((exp(-1000))))", "5.075958897549×10^−435"],
  ["acosh((10^(-236)+10^(-236)*i))", "1×10^−236 + 1.570796326795i"],
  // At 480 the other part would print hundreds of digits; it keeps the short 240 form.
  ["((10^(-400))-((-0)-(0.1)))", "0.1"],
  // −5 − 10^(−236) and −1 + 10^(−236). The exact decimal is decided at 120 digits,
  // so the tail is printed instead of the short form the 240-digit bound used to keep.
  ["((-5-10^(-300)*i)-(10^(-236)+10^(-236)*i))", "−5." + "0".repeat(235) + "1 − 1×10^−236i"],
  ["((10^(-236)+10^(-236)*i)+((-0)-(1)))", "−0." + "9".repeat(236) + " + 1×10^−236i"],
  // z²/2 and ±z²/2 for z = 10^(−236)(1+i) and x = 10^(−237).
  ["cos((10^(-236)+10^(-236)*i))", "1 − 1×10^−472i"],
  ["cosh((10^(-236)+10^(-236)*i))", "1 + 1×10^−472i"],
  ["exp(10^(-237))-1-10^(-237)", "5×10^−475"],
];

/** Residues of exact 0 (and a real value's imaginary part): still a bound, now from 480 digits. */
const STILL_BOUND = ["(2^0.5)^2-2"];

const shown = (r: ExactReport) => (r.unverified ? `refused ${r.ballReason}` : reportText(r).replace(/​/g, ""));
const app = (source: string) => ballExactReport(compileExpression(source, {}), {}, { maxNodes: 80_000, deadline: performance.now() + 60_000 });
const wire = (source: string) => {
  const p = packCircuit(compileExpression(source, {}));
  return reportUnpacked(p.tokens, p.root, 80_000, {}, undefined, "ball").report;
};

const checkModule: CheckModule = {
  id: 215,
  weight: 4000,
  run(ctx) {
    const both = (source: string): ExactReport => {
      const a = app(source);
      const w = wire(source);
      if (JSON.stringify(exactPayload(a)) !== JSON.stringify(exactPayload(w))) ctx.fail(`FAIL bound-climb wire ${source}: app ${shown(a)} wire ${shown(w)}`);
      return a;
    };
    for (const [source, want] of RESOLVED) {
      const got = shown(both(source));
      if (got !== want) ctx.fail(`FAIL bound-climb ${source}: got ${got} want ${want}`);
    }
    for (const source of STILL_BOUND) {
      const rep = both(source);
      const ns = Object.values(rep.zeroBound ?? {});
      if (rep.unverified || ns.length === 0 || ns.some((n) => n < 400)) ctx.fail(`FAIL bound-climb ${source}: want a bound past 400 digits, got ${shown(rep)}`);
    }

    // Over budget: a clock that jumps 1.5 s at each reading ends the 480-digit walk, and
    // the 240-digit answer stands. The timeout is not cached, so the next reading climbs.
    // 10^(−300) is an exact decimal at 120 digits, so the climb is exp(−700) instead.
    const node = compileExpression("(-7-exp(-700)*i)", {});
    const real = performance.now.bind(performance);
    let t = 0;
    let held: ExactReport;
    performance.now = () => (t += 1500);
    try {
      held = ballExactReport(node, {}, { maxNodes: 80_000, deadline: 1e12 });
    } finally {
      performance.now = real;
    }
    if (held.unverified || held.zeroBound?.im === undefined || held.zeroBound.im >= 240) ctx.fail(`FAIL bound-climb budget: got ${shown(held)} want the 240-digit bound`);
    const after = shown(ballExactReport(node, {}, { maxNodes: 80_000 }));
    if (after !== "−7 − 9.85967654376×10^−305i") ctx.fail(`FAIL bound-climb budget: after the timeout got ${after}`);

    // What the 480-digit answer may replace.
    const d = (text: string): ExactPart => ({ kind: "digits", text });
    const b = (n: number): ExactPart => ({ kind: "bound", n });
    const zero: ExactPart = { kind: "exact", text: "0" };
    const pairs: ReadonlyArray<readonly [ExactPart, ExactPart, boolean]> = [
      [b(230), d("1×10^−300"), true],
      [b(230), b(470), true],
      [b(230), zero, true],
      [b(230), b(229), false],
      [d("1"), b(470), false],
      [d("1"), d("0.9999999999999999999"), true],
      [d("0.9999999999999999999"), d("1"), false],
      [zero, zero, true],
      [zero, b(470), false],
    ];
    for (const [was, next, want] of pairs) {
      const one = (re: ExactPart): ExactParts => ({ re, im: zero });
      if (keeps(one(was), one(next)) !== want) ctx.fail(`FAIL bound-climb keeps: ${JSON.stringify(was)} -> ${JSON.stringify(next)} want ${want}`);
    }
  },
};

export default checkModule;
