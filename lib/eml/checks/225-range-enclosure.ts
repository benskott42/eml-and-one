import Decimal from "decimal.js";
import { rangeOf } from "../lowering";
import { isolateCircuit, type Node } from "../node";
import { engineReport } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText } from "../report";
import { packCircuit, unpackCircuit } from "../wire";
import reference from "./225-range-ref.json";
import type { CheckModule } from "./_types";

/**
 * A recorded range was the float value, widened by an ulp at most, not an enclosure
 * of the value: π, e and every square root and power were points at the nearest
 * float, so sqrt(2)^2 − 2 was [4.4×10^(−16), 4.4×10^(−16)] and the builders read it
 * as positive. 0/(sqrt(2)^2 − 2), which is 0/0, was certified 0. The reference
 * values are mpmath's at 1,500 digits.
 */
const D = Decimal.clone({ precision: 1200 });

/** The float itself: Decimal reads a number as its shortest decimal, which is not it. */
function exactly(x: number): Decimal {
  if (!Number.isFinite(x)) return new D(x);
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, x);
  const bits = view.getBigUint64(0);
  const exponent = Number((bits >> BigInt(52)) & BigInt(0x7ff));
  const fraction = bits & ((BigInt(1) << BigInt(52)) - BigInt(1));
  const mantissa = exponent === 0 ? fraction : fraction + (BigInt(1) << BigInt(52));
  const value = new D(mantissa.toString()).times(new D(2).pow(Math.max(exponent, 1) - 1075));
  return x < 0 ? value.neg() : value;
}

function read(node: Node): string {
  const report = engineReport(node, {}, { maxNodes: 80_000 });
  return report.unverified ? "unverified" : reportText(report).replace(/​/g, "");
}

/** The page's reading and the worker's. */
function both(source: string): [string, string] {
  const node = compileExpression(source, {});
  const direct = read(node);
  const packed = packCircuit(node);
  return [direct, isolateCircuit(() => read(unpackCircuit(packed.tokens, packed.root)))];
}

const checkModule: CheckModule = {
  id: 225,
  weight: 1000,
  run(ctx) {
    let bounded = 0;
    for (const row of reference) {
      const range = rangeOf(compileExpression(row.source, {}));
      for (const part of ["re", "im"] as const) {
        const iv = range[part];
        if (!iv) continue;
        bounded += 1;
        const value = new D(row[part]);
        // 60 reference digits: a value that is not exactly 0 or a short decimal may sit 10^(−55) off its string.
        const slack = value.abs().times("1e-55");
        if (exactly(iv.lo).gt(value.plus(slack)) || exactly(iv.hi).lt(value.minus(slack))) {
          ctx.fail("FAIL check 225", row.source, part, `[${iv.lo}, ${iv.hi}]`, "does not hold", row[part].slice(0, 30));
        }
      }
    }
    // A range that is never recorded would pass the loop above.
    if (bounded < reference.length * 1.5) ctx.fail("FAIL check 225 too few bounds", bounded, "of", reference.length * 2);

    // 0/0, 0·∞ and 0·ln 0. Each was a certified signed zero.
    for (const zero of ["sqrt(2)^2-2", "sqrt(3)^2-3", "sqrt(2)*sqrt(3)-sqrt(6)"]) {
      for (const source of [`0/(${zero})`, `0*(${zero})^(-1)`, `0*ln(${zero})`, `0^(${zero})`]) {
        const got = both(source);
        if (got[0] !== "unverified" || got[1] !== "unverified") ctx.fail("FAIL check 225", source, "read", got.join(" | "));
      }
    }
    // A sign the ranges do hold still decides.
    const kept: [string, string][] = [
      ["0/(sqrt(2)-1)", "0"],
      ["0/(sqrt(2)-2)", "−0"],
      ["0*ln(1/2)", "−0"],
      ["0*(pi-3)", "0"],
      ["0*(e^2-8)", "−0"],
      ["sqrt(4)-2", "0"],
      ["0^pi", "0"],
    ];
    for (const [source, want] of kept) {
      const got = both(source);
      if (got[0] !== want || got[1] !== want) ctx.fail("FAIL check 225", source, "read", got.join(" | "), "want", want);
    }
  },
};

export default checkModule;
