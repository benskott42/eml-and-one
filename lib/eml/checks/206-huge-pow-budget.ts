import { entry } from "../../../components/calculator/entry";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { exactPayload, formatExact } from "../exact";
import { CIRCUIT_INT_DIGITS_MAX, intPowerFits, provenInteger } from "../facts";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Huge integer powers must not compute multi-million-digit BigInts (found by
 * tools/fuzz/parse-fuzz.ts, seed 123: `12345678967890123456789012345E67890 **2.5e+3`
 * took 12.5 s in tPow's `ia ** ib`, and `(1e1000000)**64` hit the small-int fold).
 * Integer powers within CIRCUIT_INT_DIGITS_MAX stay exact; larger ones stay on
 * the pow circuit and keep ball/wire parity.
 */
const checkModule: CheckModule = {
  id: 206,
  weight: 1000,
  run(ctx) {
    const p1e6 = BigInt(10) ** BigInt(1_000_000);
    const seed123Base = BigInt("12345678967890123456789012345") * BigInt(10) ** BigInt(67890);

    const fitCases: Array<[string, bigint, bigint, boolean]> = [
      ["0^10000", BigInt(0), BigInt(10000), true],
      ["1^10000", BigInt(1), BigInt(10000), true],
      ["(-1)^10000", BigInt(-1), BigInt(10000), true],
      ["1e1000000^0", p1e6, BigInt(0), true],
      ["1e1000000^1", p1e6, BigInt(1), true],
      ["1e1000000^2", p1e6, BigInt(2), true],
      ["2^10000", BigInt(2), BigInt(10000), true],
      ["seed123^2500", seed123Base, BigInt(2500), false],
      ["1e1000000^64", p1e6, BigInt(64), false],
      ["1e1000000^3", p1e6, BigInt(3), false],
      ["2^10000000", BigInt(2), BigInt(10_000_000), false],
    ];
    for (const [label, ia, ib, want] of fitCases) {
      const got = intPowerFits(ia, ib, CIRCUIT_INT_DIGITS_MAX);
      if (got !== want) ctx.fail(`FAIL intPowerFits(${label}): got ${got}, want ${want}`);
    }

    const hugeCases: Array<[string, string]> = [
      ["12345678967890123456789012345E67890 **2.5e+3", "6.129836541383×10^169795228"],
      ["1e1000000 ** 64", "1×10^64000000"],
      ["1e1000000 ** 10000", "1×10^10000000000"],
    ];
    for (const [source, want] of hugeCases) {
      const t0 = performance.now();
      const { node, numbers } = compileSubmission(source, "pi", "-1");
      entry(node, source, "float", numbers);
      const ms = performance.now() - t0;
      if (ms > 3000) ctx.fail(`FAIL ${source} took ${Math.round(ms)} ms to compile+float`);
      if (provenInteger(node) !== undefined) ctx.fail(`FAIL ${source} unexpectedly tagged provenInteger`);
      const ball = ballExactReport(node, numbers, { maxNodes: 80_000 });
      const packed = packCircuit(node);
      const wire = reportUnpacked(packed.tokens, packed.root, 80_000, numbers, undefined, "ball").report;
      const ballText = ball.unverified ? null : formatExact(ball.value);
      const wireText = wire.unverified ? null : formatExact(wire.value);
      if (ballText !== want || wireText !== want) {
        ctx.fail(`FAIL ${source}: ball=${ballText} wire=${wireText} want=${want}`);
      }
      if (JSON.stringify(exactPayload(wire)) !== JSON.stringify(exactPayload(ball))) {
        ctx.fail(`FAIL ${source}: wire payload disagrees with ball`);
      }
    }

    // Powers within CIRCUIT_INT_DIGITS_MAX stay exact.
    const exactCases: Array<[string, string]> = [
      ["1e1000000^2 - 1e1000000*1e1000000", "0"],
      ["(10^1000 + 1)^2 - (10^2000 + 2*10^1000 + 1)", "0"],
      ["(-2)^6 - 64", "0"],
      ["2^1000 - 2^1000", "0"],
    ];
    for (const [source, want] of exactCases) {
      const node = compileExpression(source, {});
      const ball = ballExactReport(node, {}, { maxNodes: 80_000 });
      const got = ball.unverified ? null : formatExact(ball.value);
      if (got !== want) ctx.fail(`FAIL exact ${source}: got ${got}, want ${want}`);
    }
  },
};

export default checkModule;
