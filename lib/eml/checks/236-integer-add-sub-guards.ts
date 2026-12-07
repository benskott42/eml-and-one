import { ballExactReport } from "../ball-report";
import { isUnverified } from "../facts";
import { domainAdd, domainSub } from "../lowering";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * The short add and mul words enclose exactly ±10^16 with a radius that
 * straddles the fixed/scientific boundary, so the ball refused an integer it
 * had. buildSub treated every proven integer 0 as an identity, including the
 * unverified product 0·10^400.
 */

const CERTIFIED: ReadonlyArray<readonly [string, string]> = [
  ["10000000000000000", "1×10^16"],
  ["10^16", "1×10^16"],
  ["-(10^16)", "−1×10^16"],
  ["9999999999999999+1", "1×10^16"],
  ["(10^16)+4*i", "1×10^16 + 4i"],
  ["2-(10^16)*i", "2 − 1×10^16i"],
  // Neighbor of the cliff, through a product rather than the add word.
  ["10^8*10^8", "1×10^16"],
  // Beside the cliff the units digit is past twelve places, so it stays 1×10^16.
  ["(10^16)+1", "1×10^16"],
];

const checkModule: CheckModule = {
  id: 236,
  weight: 400,
  run(ctx) {
    for (const [source, want] of CERTIFIED) {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      const app = ballExactReport(node, {}, { maxNodes: 80_000 });
      const wire = reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report;
      if (app.unverified || shown(app) !== want) {
        ctx.fail("FAIL check 236 app-ball", source, "got", shown(app), "want", want);
      }
      if (wire.unverified || shown(wire) !== want) {
        ctx.fail("FAIL check 236 wire-ball", source, "got", shown(wire), "want", want);
      }
    }

    const five = compileExpression("5", {});
    const hundred = compileExpression("100", {});
    const fourI = compileExpression("4*i", {});
    const zero = compileExpression("0", {});
    const bad = compileExpression("0*10^400", {});
    // Neighbor of 0·10^400: the factor is still past the float, plus one.
    const badBeside = compileExpression("0*(10^400+1)", {});

    const kept = domainSub(five, zero);
    const keptReport = ballExactReport(kept, {}, { maxNodes: 80_000 });
    if (keptReport.unverified || shown(keptReport) !== "5") {
      ctx.fail("FAIL check 236 identity 5-0", shown(keptReport));
    }

    for (const [label, node] of [
      ["5-(0*10^400)", domainSub(five, bad)],
      ["100-(0*(10^400+1))", domainSub(hundred, badBeside)],
      ["4i+(0*10^400)", domainAdd(fourI, bad)],
    ] as const) {
      const app = ballExactReport(node, {}, { maxNodes: 80_000 });
      const packed = packCircuit(node);
      const wire = reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report;
      if (app.unverified !== true || !isUnverified(node)) {
        ctx.fail("FAIL check 236 app refusal", label, "got", shown(app));
      }
      if (wire.unverified !== true) {
        ctx.fail("FAIL check 236 wire refusal", label, "got", shown(wire));
      }
    }
  },
};

export default checkModule;
