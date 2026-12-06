import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import type { Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { reportText } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * hypot took a refused operand's placeholder 0 for a zero and returned the other
 * operand, so the refusal was gone: with y = 0·(1+i), 2^hypot((10^400+π) − (10^400+e), y)
 * certified 1. The true value is 2^|π−e| = 1.341….
 */
function shown(node: Node): string {
  const packed = packCircuit(node);
  const report = reportUnpacked(packed.tokens, packed.root, 80_000, {}).report;
  return report.unverified ? "refused" : reportText(report);
}
const typed = (source: string) => compileSubmission(source, "1", "2").node;
const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");

const checkModule: CheckModule = {
  id: 224,
  weight: 2000,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 224", label, "got", got, "want", want);
    };
    const lost = ["(10^400+pi)-(10^400+e)", "(10^800+pi)-(10^400+e)", "ln(0*(1+i))-ln(0*(1+i))"];
    for (const a of lost) {
      for (const b of ["0*(1+i)", "(1+i)*0"]) {
        for (const source of [`hypot(${a},${b})`, `hypot(${b},${a})`, `2^hypot(${a},${b})`, `2^hypot(${b},${a})`]) {
          expect(source, shown(typed(source)), "refused");
        }
        const pressed = pressBinary("hypot", push(a), push(b));
        expect(`keys hypot ${a} ${b}`, shown(pressed.target ?? pressed.node), "refused");
      }
    }
    // Ordinary operands are unchanged.
    expect("hypot(3,4)", shown(typed("hypot(3,4)")), "5");
    expect("hypot(0,7)", shown(typed("hypot(0,7)")), "7");
    expect("hypot(sin(pi),7)", shown(typed("hypot(sin(pi),7)")), "7");
  },
};

export default checkModule;
