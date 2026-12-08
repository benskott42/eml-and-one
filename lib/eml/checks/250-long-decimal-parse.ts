import { ballExactReport } from "../ball-report";
import { decadeOf, exactDecimalOf } from "../facts";
import { EmlError } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * Stripping trailing zeros with /0+$/ is quadratic when the fraction is a
 * long run of zeros that ends in another digit. On main at 09b9efd, parsing
 * `0.` + 100,000 zeros + `1` took 8.6 s (5.3 s in review). A million of that
 * form was stopped after minutes. The walk from the end stays under a second.
 *
 * The limit is 1 s. The walk itself is a few tens of milliseconds here, so a
 * busy runner does not trip it, and the old regex still fails it.
 */
const zeros = (n: number) => "0".repeat(n);
const PARSE_LIMIT_MS = 1000;

const checkModule: CheckModule = {
  id: 250,
  weight: 323,
  run(ctx) {
    try {
      compileExpression("0." + zeros(1_000) + "1", {});
    } catch (err) {
      ctx.fail("FAIL check 250 warmup", err instanceof Error ? err.message : err);
      return;
    }

    const time = (source: string) => {
      const t0 = performance.now();
      try {
        const node = compileExpression(source, {});
        return { ms: performance.now() - t0, error: null as string | null, node };
      } catch (err) {
        const error =
          err instanceof EmlError
            ? err.message
            : err instanceof Error
              ? `${err.name}: ${err.message}`
              : String(err);
        return { ms: performance.now() - t0, error, node: null };
      }
    };

    const slow = time("0." + zeros(100_000) + "1");
    if (slow.ms > PARSE_LIMIT_MS || slow.error || !slow.node) {
      ctx.fail("FAIL check 250 1e5", slow.ms, slow.error);
    } else {
      const screen = shown(ballExactReport(slow.node, {}, { maxNodes: 80_000 }));
      const packed = packCircuit(slow.node);
      const wire = shown(reportUnpacked(packed.tokens, packed.root, 80_000).report);
      const decimal = exactDecimalOf(slow.node);
      const decade = decadeOf(slow.node);
      // 10^−100001 is past the exact-decimal cap, so only the decade is recorded.
      if (screen !== "1×10^−100001" || wire !== screen || decimal !== null || decade !== -100001) {
        ctx.fail("FAIL check 250 1e5 value", screen, wire, decimal, decade);
      }
    }

    // Neighbor: the same zeros-then-1 fraction after a 1. The significand is
    // past 40 digits, so it is refused, and the refusal must still be quick.
    const neighbor = time("1." + zeros(100_000) + "1");
    if (neighbor.ms > PARSE_LIMIT_MS || neighbor.error !== "That integer is too long to build from 1.") {
      ctx.fail("FAIL check 250 neighbor", neighbor.ms, neighbor.error);
    }

    // A million zeros then a 1 is past the 10^6 scale cap. Parsing must name
    // that limit instead of spending minutes in the regex.
    const capped = time("0." + zeros(1_000_000) + "1");
    if (capped.ms > PARSE_LIMIT_MS || capped.error !== "That exponent is too large to build.") {
      ctx.fail("FAIL check 250 1e6", capped.ms, capped.error);
    }
  },
};

export default checkModule;
