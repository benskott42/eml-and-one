import { ballExactReport } from "../ball-report";
import { compileExpression } from "../parse";
import { reportText } from "../report";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * x − 1 near 1 built from i, integers and + − · /: the exact pass loses the
 * square under the linear term once it sits past the working digits. The
 * expression is a Gaussian rational, and that recorded value is what exact
 * mode prints when the pass agrees with it.
 *
 * - i·((10^n+i)/(10^n−i) − 1) dropped −2×10^(−2n) i for n = 160…300 on
 *   v1.0.15 and printed a pure real.
 * - 10^233/(10^233+i) − 1 printed −9.9999999998×10^−467 for −1×10^−466: the
 *   square was read at 480 digits with 14 to spare.
 * - (10^n+i)·(10^n−i)/10^(2n) − 1 and (10^n + 10^−n i)/10^n − 1 were refused
 *   for these n since v1.0.14. They are 10^(−2n) and 10^(−2n) i.
 *
 * Twins that write i as sqrt(−1) have no recorded value and go through the
 * square re-read alone: a refusal is right there, a dropped part or a wrong
 * digit is not. App and worker wire both.
 */
function family(n: number): Array<[string, string]> {
  const n2 = 2 * n;
  return [
    [`(10^${n}+i)/(10^${n}-i)-1`, `−2×10^−${n2} + 2×10^−${n}i`],
    [`i*((10^${n}+i)/(10^${n}-i)-1)`, `−2×10^−${n} − 2×10^−${n2}i`],
    [`((10^${n}+i)/(10^${n}-i)-1)*(2*i)`, `−4×10^−${n} − 4×10^−${n2}i`],
    [`10^${n}/(10^${n}+i)-1`, `−1×10^−${n2} − 1×10^−${n}i`],
    [`(10^${n}/(10^${n}+i)-1)/i`, `−1×10^−${n} + 1×10^−${n2}i`],
  ];
}

const checkModule: CheckModule = {
  id: 150,
  weight: 60000,
  run(ctx) {
    const judge = (source: string, want: string, allowRefusal: boolean) => {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      const reports = [
        ["app", ballExactReport(node)],
        ["wire", ballExactReport(unpackCircuit(packed.tokens, packed.root))],
      ] as const;
      for (const [path, report] of reports) {
        if (report.unverified) {
          if (!allowRefusal) ctx.fail(`FAIL x-1 exact ${path} ${source} refused`);
          continue;
        }
        const got = reportText(report);
        if (got !== want) ctx.fail(`FAIL x-1 exact ${path} ${source} got="${got}" want="${want}"`);
      }
    };
    for (const n of [160, 200, 233, 300]) for (const [source, want] of family(n)) judge(source, want, false);
    for (const n of [160, 200, 220, 300]) judge(`(10^${n}+i)*(10^${n}-i)/10^${2 * n}-1`, `1×10^−${2 * n}`, false);
    for (const n of [160, 200, 300]) {
      judge(`(10^${n}+10^-${n}*i)/10^${n}-1`, `1×10^−${2 * n}i`, false);
      judge(`(10^${n}+10^(-${n})*i)/10^${n}-1`, `1×10^−${2 * n}i`, false);
    }
    // Not a Gaussian rational, or i written as sqrt(−1): refused or right.
    for (const [source, want] of family(233)) judge(source.replaceAll("i", "sqrt(-1)"), want, true);
    judge("sqrt(10^232+i)/10^116-1", "1.25×10^−465 + 5×10^−233i", true);
    judge("i*(sqrt(10^232+i)/10^116-1)", "−5×10^−233 + 1.25×10^−465i", true);
    // A real circuit keeps its own path.
    judge("(10^300+2)^(-1)", "1×10^−300", false);
    // Small Gaussian rationals print as before.
    judge("(1+2*i)/(3+4*i)", "0.44 + 0.08i", false);
    judge("(1+i)^-2", "−0.5i", false);
  },
};

export default checkModule;
