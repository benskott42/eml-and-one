import { ballExactReport } from "../ball-report";
import { reportText } from "../report";
import { type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

const text = (r: ReturnType<typeof ballExactReport>) => (r.unverified ? "refused" : reportText(r).replace(/​/g, ""));

const app = (n: Node) => text(ballExactReport(n, {}, { maxNodes: 40_000 }));
const wire = (n: Node) => {
  const p = packCircuit(n);
  return text(reportUnpacked(p.tokens, p.root, 40_000, {}, undefined, "ball").report);
};

// Im ∈ [0, 5·10^(−324)] and its negative: the midpoint of each rounds to 0.
const ABOVE = "((pi+exp(-2000))-pi)";
const BELOW = "((pi-exp(-2000))-pi)";
// 1 + 6.9·10^(−31): float64 shows 1.
const NEAR = "2^(10^(-30))";

/** Values checked with mpmath at 3000 digits. */
const ROWS: [string, string][] = [
  // Off the cut by less than a float: each side keeps its own bank.
  [`atanh(2+i*${ABOVE})+1`, "1.549306144334 + 1.570796326795i"],
  [`atanh(2+i*${BELOW})+1`, "1.549306144334 − 1.570796326795i"],
  [`atanh(sqrt(2)+i*${ABOVE})+1`, "1.88137358702 + 1.570796326795i"],
  [`atanh(-2+i*${ABOVE})+1`, "0.450693855666 + 1.570796326795i"],
  [`atanh(-2+i*${BELOW})+1`, "0.450693855666 − 1.570796326795i"],
  // A real on the cut is Im +0: Annex G gives +iπ/2 on both x > 1 and x < −1.
  ["atanh(2)+1", "1.549306144334 + 1.570796326795i"],
  ["atanh(-2)+1", "0.450693855666 + 1.570796326795i"],
  ["atanh(sqrt(2))+1", "1.88137358702 + 1.570796326795i"],
  // A float 1 is not the exact value. A real above 1 is Im +0, so these
  // are the Annex G upper bank (negative acos imag), not mpmath's.
  [`arccos(${NEAR})+1`, "1 − 1.177410022515×10^−15i"],
  [`arcsin(${NEAR})+1`, "2.570796326795 + 1.177410022515×10^−15i"],
  [`arccos(sqrt(${NEAR}))+1`, "1 − 8.325546111577×10^−16i"],
  ["arccos(1.00000000000000000001e0)+1", "1 − 1.414213562373×10^−10i"],
  [`arsinh(ln(${NEAR}))`, "6.931471805599×10^−31"],
  [`arcosh(ln(${NEAR})+1)`, "1.177410022515×10^−15"],
  [`0^(ln(${NEAR}))`, "0"],
];

const checkModule: CheckModule = {
  id: 219,
  weight: 4000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      const got = app(compileExpression(source, {}));
      if (got !== want) ctx.fail(`FAIL check 219 ${source}: got ${got}, want ${want}`);
      const sent = wire(compileExpression(source, {}));
      if (sent !== want) ctx.fail(`FAIL check 219 ${source} (worker): got ${sent}, want ${want}`);
    }
  },
};

export default checkModule;
