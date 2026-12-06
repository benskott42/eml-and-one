import { ballExactReport } from "../ball-report";
import { formatC } from "../format";
import { EmlError, evaluate } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * A fraction longer than 40 digits threw "Cannot read the number". A run of
 * 300 zeros is 0, and 1 followed by 300 zeros is 1. A 1 in the 300th place is
 * the same number as 1e-300. More than 40 significant digits names the limit.
 */
const zeros = (n: number) => "0".repeat(n);

function certify(source: string): { screen: string; wire: string; float: string } {
  const node = compileExpression(source, {});
  const screen = shown(ballExactReport(node, {}, { maxNodes: 80_000 }));
  const packed = packCircuit(node);
  const wire = shown(reportUnpacked(packed.tokens, packed.root, 80_000).report);
  return { screen, wire, float: formatC(evaluate(node)) };
}

const checkModule: CheckModule = {
  id: 234,
  weight: 800,
  run(ctx) {
    const expect = (source: string, want: string) => {
      let got: ReturnType<typeof certify>;
      try {
        got = certify(source);
      } catch (err) {
        ctx.fail(
          "FAIL check 234 threw",
          source.slice(0, 16),
          err instanceof Error ? `${err.name}: ${err.message.slice(0, 80)}` : err,
        );
        return;
      }
      if (got.screen !== want || got.wire !== want || got.float !== want) {
        ctx.fail("FAIL check 234", source.slice(0, 16), "len", source.length, got, "want", want);
      }
    };
    expect("0." + zeros(300), "0");
    expect("." + zeros(300), "0");
    expect("1." + zeros(300), "1");
    expect("-0." + zeros(300), "−0");

    // Neighbor, not the filed all-zero literal: one significant digit past the old cap.
    const neighbor = certify("0." + zeros(299) + "1");
    const exponent = certify("1e-300");
    const same =
      neighbor.screen === "1×10^−300" &&
      neighbor.screen === exponent.screen &&
      neighbor.wire === exponent.wire &&
      neighbor.float === exponent.float;
    if (!same) ctx.fail("FAIL check 234 neighbor", neighbor, "want", exponent);

    try {
      compileExpression("0." + "1".repeat(41), {});
      ctx.fail("FAIL check 234 long significand was accepted");
    } catch (err) {
      if (!(err instanceof EmlError) || err.message !== "That integer is too long to build from 1.") {
        ctx.fail("FAIL check 234 long significand", err instanceof Error ? `${err.name}: ${err.message}` : err);
      }
    }
  },
};

export default checkModule;
