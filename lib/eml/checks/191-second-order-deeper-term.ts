import { ballExactReport } from "../ball-report";
import { reportText } from "../report";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { reportUnpacked } from "../packed-eval";
import type { CheckModule } from "./_types";

/**
 * The deeper-term return in secondOrderGap must not certify a lost square.
 * ln(-(ln(1+10^(−130))−10^(−130))) was −867.604… + πi; the square is −599.365….
 * Rows that already agreed with 8f60be7 stay, including a refusal.
 * null means the report stays unverified.
 */
const ROWS: Array<[string, string | null]> = [
  ["ln(-(ln(1+10^(-130))-10^(-130)))", "−599.365271359012"],
  ["ln(-(sqrt(1+10^(-130))-1-10^(-130)/2))", "−600.751565720132"],
  ["ln(-(ln(1+10^(-150))-10^(-150)))", "−691.468675078774"],
  ["ln(-(ln(1+1e-170)-1e-170))", "−783.572078798535"],
  ["ln(-(ln(1+1e-200)-1e-200))", "−921.727184378178"],
  ["ln(-(ln(1+1e-245)-1e-245))", "−1128.959842747642"],
  ["ln(-(ln(1+1e-250)-1e-250))", "−1151.985693677583"],
  ["ln(-(ln(1+1e-300)-1e-300))", "−1382.244202976987"],
  ["ln(ln(1+10^(-240))-10^(-240))", "−1105.933991817702 + 3.14159265359i"],
  ["ln(ln(1+10^(-270))-10^(-270))", "−1244.089097397345 + 3.14159265359i"],
  // cosh(10^(−250))−1 is the tail 5·10^(−501). −ln of that is the value, not a lost square.
  ["-ln(cosh(1e-250)-1)", "1151.985693677583"],
  ["1/(exp(1e-250)-1-1e-250)", "2×10^500"],
  ["ln(-(sqrt(1+10^(-125))-1-10^(-125)/2))", "−577.725714790191"],
  ["ln(-(sqrt(1+10^(-140))-1-10^(-140)/2))", "−646.803267580013"],
  ["ln(-(sqrt(1+10^(-150))-1-10^(-150)/2))", "−692.854969439894"],
  ["10^300*(exp(10^(-100))-1-10^(-100))", "5×10^99"],
  ["10^200*(exp(10^(-180))-1-10^(-180))", "5×10^−161"],
  ["10^250*(exp(10^(-180))-1-10^(-180))", "5×10^−111"],
  ["10^300*(exp(10^(-180))-1-10^(-180))", "5×10^−61"],
  ["10^200*(exp(10^(-181))-1-10^(-181))", "5×10^−163"],
  ["10^200*(exp(10^(-185))-1-10^(-185))", "5×10^−171"],
  ["tanh(acosh(-10^(-130))+10^(-130))", "5×10^129 − 5×10^129i"],
  ["tan(acos(10^(-120)))", "1×10^120"],
  ["cos(10^(-300))", "1"],
  ["((1+10^(-130))-1)+i/2", "1×10^−130 + 0.5i"],
  ["(10^400+i)/7", "1.428571428571×10^399 + 0.142857142857i"],
];

function shown(source: string, wire: boolean): string | null {
  const node = compileExpression(source, {});
  const packed = wire ? packCircuit(node) : null;
  const report = packed
    ? reportUnpacked(packed.tokens, packed.root, 400_000).report
    : ballExactReport(node, {}, { maxNodes: 400_000 });
  if (report.unverified) return null;
  return reportText(report).replace(/\u200b/g, "");
}

const checkModule: CheckModule = {
  id: 191,
  weight: 80000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      for (const wire of [false, true]) {
        const got = shown(source, wire);
        const where = wire ? "wire" : "app";
        if (got !== want) ctx.fail(`FAIL deeper-term ${where} ${source}: got ${got ?? "refused"} want ${want ?? "refused"}`);
      }
    }
  },
};

export default checkModule;
