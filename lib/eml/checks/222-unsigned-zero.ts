import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import type { Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { reportText } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A finite zero refused only because its sign is unknown prints 0 at the root. It must
 * not print when anything else is wrong with the circuit, and nothing built on it may
 * read the sign.
 */
function shown(node: Node): string {
  const packed = packCircuit(node);
  const report = reportUnpacked(packed.tokens, packed.root, 80_000, {}).report;
  return report.unverified ? "refused" : reportText(report);
}
const typed = (source: string) => compileSubmission(source, "1", "2").node;
const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");

const PRINTS = ["0*(1+i)", "(1+i)*0", "0/(1+i)", "0*(3*pi/2)", "0/i", "-0/i", "0/(-i)", "0*(1-1*cos(0))", "(cos(2)*i)*0"];
const REFUSED = [
  // Something is built on the zero.
  "ln(0*(1+i))", "0*(1+i)+1", "1/(0*(1+i))", "sqrt(0*(1+i))", "(0*(1+i))^0.5",
  // The other factor or the divisor is not a known finite nonzero.
  "0/(1-cos(0))", "0/(pi-pi)", "0/(sin(pi))", "0/(i*sin(pi))", "0/(i*((1+10^(-500))-1))", "0/((10^20+1)-10^20-1)",
  "0*(1/0)*i", "0*ln(0)*(1+i)", "0*(1+i)/0", "0*(1+i)*exp(10^300)", "0*tan(pi/2)*i", "0*(1+i)*(1/(sin(pi)))",
  "0*(inf)*(1+i)", "(inf-inf)*0*i", "0*atanh(1)*i",
];

const checkModule: CheckModule = {
  id: 222,
  weight: 3000,
  run(ctx) {
    const expect = (label: string, got: string, want: string) => {
      if (got !== want) ctx.fail("FAIL check 222", label, "got", got, "want", want);
    };
    for (const source of PRINTS) {
      const node = typed(source);
      expect(source, shown(node), "0");
    }
    for (const source of REFUSED) expect(source, shown(typed(source)), "refused");
    // A later key on the printed 0 is refused.
    const zero = pressBinary("mul", push("0"), push("1+i"));
    const item = entry(zero.node, "0×(1+i)", "exact", zero.bound, zero.boundNodes, zero.skipAgreement, zero.target);
    expect("keys 0 (1+i) ×", shown(item.target ?? item.node), "0");
    for (const key of ["ln", "sqrt", "inv", "minus", "exp"]) {
      const next = pressUnary(key, item);
      expect(`then ${key}`, shown(next.target ?? next.node), "refused");
    }
  },
};

export default checkModule;
