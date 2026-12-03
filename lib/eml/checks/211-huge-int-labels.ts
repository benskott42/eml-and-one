import { entry } from "../../../components/calculator/entry";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { formatExact } from "../exact";
import { intLabel, showIntLabel } from "../int-label";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Labels of huge exact integers (int-label.ts). The nightly parse fuzz (run 47001085776,
 * seed 173) found a 390-term chain of ±1, ±2 and x with x = 1e300300 that took 13–16 s to
 * compile: each partial sum built its 300,000-digit decimal label. Past ~2,000 digits the
 * label is now the exact hex. Distinct integers must keep distinct labels (the label is
 * the leaf's interning key), so huge sums that cancel must still cancel exactly.
 */
const SEED_173 =
  "2-1-x-1-2-x-x-2-2-x-2-x-2-x-2-x-x-2-x-1-2-2-x-x-2-1-2-1-x-x-x-1-x-2-2-x-x-2-x-2-1-2-2-1-x-2-2-x-1-1-2-x-x-x-x-1-1-1-1-1-x-1-x-1-2-x-x-1-1-2-1-x-x-2-1-1-1-x-2-x-2-x-2-x-1-2-1-1-2-x-2-1-1-2-2-2-x-1-x-2-x-1-2-1-2-2-1-2-2-2-2-2-2-2-1-2-x-2-1-2-x-1-x-x-2-1-2-x-2-1-x-x-1-2-x-1-x-2-1-2-x-2-x-1-1-2-1-2-x-x-1-2-1-1-1-2-2-x-x-2-1-1-2-2-x-x-x-2-2-x-2-2-1-2-2-2-2-x-1-x-x-x-2-2-2-2-x-2-2-x-2-x-x-x-2-x-x-2-2-1-2-x-2-1-1-x-x-2-2-1-2-x-x-x-1-x-x-1-2-1-x-1-2-2-x-1-2-1-2-x-2-2-x-x-1-2-1-2-x-1-2-1-2-2-1-2-1-x-2-1-2-x-1-x-2-x-x-x-2-2-1-1-1-x-x-2-1-1-x-1-x-2-1-2-x-1-2-2-1-x-1-1-1-2-x-2-1-2-x-1-2-x-x-2-1-x-1-1-1-x-2-x-x-1-1-2-x-1-2-x-2-x-1-x-x-x-1-2-1-1-x-1-1-1-x-1-2-2-2-1-2-1-2-x-x-2-x-x-x-1-x-x-1-x-2-2-1-2-2-x-1-2-1-2-x-1-1-1-x-1-x-2-2-x-2-1-1-2-x-1-x-2-2-1-1-1-x";

const ten = (k: number) => BigInt(10) ** BigInt(k);

const checkModule: CheckModule = {
  id: 211,
  weight: 3000,
  run(ctx) {
    const t0 = performance.now();
    const { node, numbers } = compileSubmission(SEED_173, "1e300300", "1/0");
    entry(node, SEED_173, "float", numbers);
    const ms = performance.now() - t0;
    if (ms > 4000) ctx.fail(`FAIL check 211 seed-173 chain took ${Math.round(ms)} ms to compile+float`);

    // Sums of x = 1e300300 that cancel: exact on the page and over the wire.
    for (const [source, want] of [
      ["(x+1)-(x+2)", "−1"],
      ["x+3-x", "3"],
      ["x-1-x-2", "−3"],
      ["(x-1)-(x-2)", "1"],
      ["x+7-(x+2)", "5"],
    ] as const) {
      const c = compileSubmission(source, "1e300300", "0");
      const app = ballExactReport(c.node, c.numbers, { maxNodes: 80_000 });
      const packed = packCircuit(c.node);
      const wire = reportUnpacked(packed.tokens, packed.root, 80_000, c.numbers, undefined, "ball").report;
      const a = app.unverified ? "refused" : formatExact(app.value);
      const w = wire.unverified ? "refused" : formatExact(wire.value);
      if (a !== want || w !== want) ctx.fail("FAIL check 211", source, "app", a, "wire", w, "want", want);
    }

    // The label names the integer exactly: decimal up to ~2,000 digits, hex past it.
    const rows: Array<[string, bigint, RegExp, string]> = [
      ["12345", BigInt(12345), /^int:12345$/, "12345"],
      ["-10^400-1", -(ten(400) + BigInt(1)), /^int:-10{399}1$/, `-1${"0".repeat(399)}1`],
      ["10^300300", ten(300300), /^int:0x[0-9a-f]+$/, "≈1.000×10^300300"],
      ["-(10^300300-7)", -(ten(300300) - BigInt(7)), /^int:-0x[0-9a-f]+$/, "≈−1.000×10^300300"],
      ["9×10^5000+99", BigInt(9) * ten(5000) + BigInt(99), /^int:0x[0-9a-f]+$/, "≈9.000×10^5000"],
      ["2^10000", BigInt(2) ** BigInt(10000), /^int:0x10+$/, "≈1.995×10^3010"],
    ];
    for (const [name, value, shape, shown] of rows) {
      const label = intLabel(value);
      if (!shape.test(label)) ctx.fail("FAIL check 211 label shape", name, label.slice(0, 40));
      if (showIntLabel(label) !== shown) ctx.fail("FAIL check 211 label display", name, showIntLabel(label).slice(0, 40), "want", shown.slice(0, 40));
      const back = label.startsWith("int:-0x") ? -BigInt(label.slice(5)) : label.startsWith("int:0x") ? BigInt(label.slice(4)) : BigInt(label.slice(4));
      if (back !== value) ctx.fail("FAIL check 211 label round trip", name);
    }
    if (intLabel(ten(300300) - BigInt(1)) === intLabel(ten(300300) - BigInt(2))) ctx.fail("FAIL check 211 distinct huge integers share a label");
  },
};

export default checkModule;
