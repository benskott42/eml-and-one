import Decimal from "decimal.js";
import { ballExactReport } from "../ball-report";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * tan of a real near a quarter-turn pole is a real number. The exp form left a
 * stray imaginary part (the rounding of the offset's square), and a branch function
 * read its sign: atanh(tan(π/2 + 10^(−30))) was certified −10^(−30) − π/2·i
 * (true +π/2·i), acosh(tan(acos(−10^(−30)))) 69.77 − πi (true +πi), and
 * acosh(tan(acos(10^(−40))) + 1) carried a −5×10^(−81)i. The sums the library
 * rebuilds (tan(…) ± 1 inside arcosh) needed the same proof as the tan itself.
 * Truth is mpmath at 1500 digits. Each probe is refused or certified true on the
 * app path and the worker wire; `must` rows are also required to certify.
 */
const D = Decimal.clone({ precision: 60 });

const probes: [string, string, string, boolean][] = [
  ["acosh(tan(acos(-1e-30)))", "69.77069997038131582995697576198910279611", "3.141592653589793238462643383279502884197", true],
  ["acosh(tan(acos(-1e-30))+1)", "69.77069997038131582995697576198810279611", "3.141592653589793238462643383279502884197", false],
  ["acosh(tan(acos(-1e-30))-1)", "69.77069997038131582995697576199010279611", "3.141592653589793238462643383279502884197", false],
  ["acosh(tan(acos(-1e-40)))", "92.79655090032177267013689030883274487212", "3.141592653589793238462643383279502884197", true],
  ["acosh(tan(acos(-1e-40))+1)", "92.79655090032177267013689030883274487212", "3.141592653589793238462643383279502884197", false],
  ["acosh(tan(acos(-1e-40))-1)", "92.79655090032177267013689030883274487212", "3.141592653589793238462643383279502884197", false],
  ["acosh(tan(acos(-1e-50))+1)", "115.8224018302622295103168048556763869481", "3.141592653589793238462643383279502884197", false],
  ["acosh(tan(acos(-1e-50))-1)", "115.8224018302622295103168048556763869481", "3.141592653589793238462643383279502884197", false],
  ["acosh(tan(acos(-1e-55))+1)", "127.3353272952324579304067621290982079861", "3.141592653589793238462643383279502884197", false],
  ["acosh(tan(acos(1e-100))+1)", "230.9516564799645137112163775898945973282", "0", true],
  ["acosh(tan(acos(1e-100))-1)", "230.9516564799645137112163775898945973282", "0", true],
  ["acosh(tan(acos(1e-30))+1)", "69.77069997038131582995697576199010279611", "0", true],
  ["acosh(tan(acos(1e-30))-1)", "69.77069997038131582995697576198810279611", "0", true],
  ["acosh(tan(acos(1e-40))+1)", "92.79655090032177267013689030883274487212", "0", true],
  ["acosh(tan(acos(1e-40))-1)", "92.79655090032177267013689030883274487212", "0", true],
  ["acosh(tan(acos(1e-50))+1)", "115.8224018302622295103168048556763869481", "0", true],
  ["acosh(tan(acos(1e-50))-1)", "115.8224018302622295103168048556763869481", "0", true],
  ["atanh(tan(pi/2+1e-50)+1)", "-1.0e-50", "1.570796326794896619231321691639751442099", false],
  ["acos(tan(acos(-1e-30))+1)", "3.141592653589793238462643383279502884197", "-69.77069997038131582995697576198810279611", false],
  ["sqrt(tan(acos(-1e-58))-1)", "0", "100000000000000000000000000000.0", false],
  ["ln(tan(acos(-1e-58)))", "133.5499353936546496730435043716931240409", "3.141592653589793238462643383279502884197", true],
  ["atanh(tan(pi/2+1e-30)-1)", "-9.99999999999999999999999999999e-31", "1.570796326794896619231321691639751442099", false],
  ["atanh(tan(-pi/2-1e-64)-1)", "1.0e-64", "-1.570796326794896619231321691639751442099", false],
  ["atanh(tan(acos(-1e-30))+1)", "-1.000000000000000000000000000001e-30", "1.570796326794896619231321691639751442099", false],
  ["ln(tan(acos(1e-30))+1)", "69.07755278982137052053974364053192622803", "0", true],
  ["sqrt(tan(acos(-1e-58))+1)", "0", "100000000000000000000000000000.0", false],
  ["asin(tan(acos(-1e-20)))", "-1.570796326794896619231321691639751442099", "46.7448490404408589897770612151454607201", true],
  ["tan(acos(-1e-40))", "-1.0e+40", "0", true],
  ["acosh(tan(pi/2+1e-58)+1)", "134.2430825742145949824607364931513006089", "3.141592653589793238462643383279502884197", false],
  ["sqrt(tan(pi/2+1e-64)+1)", "0", "100000000000000000000000000000000.0", false],
  ["ln(tan(pi/2+1e-50)+1)", "115.1292546497022842008995727342182103801", "3.141592653589793238462643383279502884197", false],
  ["ln(tan(pi/2+1e-50)-1)", "115.1292546497022842008995727342182103801", "3.141592653589793238462643383279502884197", false],
  ["ln(tan(pi/2+1e-30))", "69.07755278982137052053974364053092622803", "3.141592653589793238462643383279502884197", false],
  ["atanh(tan(pi/2+1e-30))", "-1.0e-30", "1.570796326794896619231321691639751442099", false],
  ["acosh(tan(-pi/2-1e-58)+1)", "134.2430825742145949824607364931513006089", "0", false],
  ["atanh(tan(-pi/2+1e-58)+1)", "-1.0e-58", "1.570796326794896619231321691639751442099", false],
];

function asD(part: Decimal): Decimal {
  if (!part.isFinite()) return new D(NaN);
  return new D(part.toExponential(45));
}

/** Each part on its own: a certified 0 beside a nonzero truth, or a part where truth is 0, is wrong. */
function complaint(rep: ExactReport, re: Decimal, im: Decimal, must: boolean): string | null {
  if (rep.unverified) return must ? "refused" : null;
  if (!rep.value.re.isFinite() || !rep.value.im.isFinite()) return "non-finite";
  const scale = D.max(re.abs(), im.abs());
  const part = (got: Decimal, want: Decimal): boolean => {
    const g = asD(got);
    if (want.isZero()) return g.isZero() || g.abs().lte(scale.mul("1e-470"));
    if (g.isZero()) return want.abs().lte(scale.mul("1e-470"));
    return g.sub(want).abs().lte(want.abs().mul("1e-10"));
  };
  if (part(rep.value.re, re) && part(rep.value.im, im)) return null;
  return reportText(rep).replace(/\u200b/g, "");
}

function run(ctx: { fail: (message: string) => void }, rows: typeof probes) {
  for (const [src, reText, imText, must] of rows) {
    const re = new D(reText);
    const im = new D(imText);
    const direct = ballExactReport(compileExpression(src, {}), {}, { maxNodes: 200_000, deadline: performance.now() + 60_000 });
    const packed = packCircuit(compileExpression(src, {}));
    const wire = reportUnpacked(packed.tokens, packed.root, 80_000).report;
    for (const [path, rep] of [
      ["app", direct],
      ["wire", wire],
    ] as const) {
      const why = complaint(rep, re, im, must);
      if (why) ctx.fail(`FAIL ${src} ${path} ${why} want=${reText} ${imText}i`);
    }
  }
}

const checks: CheckModule[] = [0, 1, 2].map((part) => ({
  id: 164 + part,
  weight: part === 1 ? 136000 : part === 2 ? 54000 : 28000,
  run(ctx) {
    run(
      ctx,
      probes.filter((_, i) => i % 3 === part),
    );
  },
}));

export default checks;
