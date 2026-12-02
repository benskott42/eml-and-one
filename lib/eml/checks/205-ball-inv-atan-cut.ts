import Decimal from "decimal.js";
import { engineEnclose } from "../ball-engine";
import { encloseInv } from "../ball-inv";
import { ballExactReport } from "../ball-report";
import { formatExact, type ExactReport } from "../exact";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

const D1000 = Decimal.clone({ precision: 1000, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });

function refAtanImagCut(y: Decimal): { re: Decimal; im: Decimal } {
  const yy = new D1000(y);
  const halfPi = D1000.acos(-1).div(2);
  const re = yy.gt(1) ? halfPi : halfPi.neg();
  const im = yy.add(1).div(yy.sub(1)).ln().div(2);
  return { re, im };
}

function shown(report: ExactReport): string {
  return report.unverified ? "unverified" : formatExact(report.value).replace(/\u200b/g, "");
}

function containsRef(v: Decimal | string, r: Decimal | string, target: Decimal): boolean {
  const err = new D1000(v).sub(target).abs();
  return err.lte(new D1000(r));
}

const checkModule: CheckModule = {
  id: 205,
  weight: 2000,
  run(ctx) {
    // 1. Direct encloseInv soundness on the y0 = 1.01, ry = 0.009 counterexample and mirror.
    for (const P of [24, 50, 120]) {
      const above = encloseInv("atan", new Decimal(0), new Decimal("1.01"), new Decimal(0), new Decimal("0.009"), true, true, P);
      if (above.kind !== "balls" || above.balls.length !== 1) {
        ctx.fail(`FAIL check 205 above p=${P}: expected 1 ball, got ${above.kind}`);
      } else {
        const b = above.balls[0];
        if (b.re.q?.n !== BigInt(1) || b.re.q?.d !== BigInt(2)) {
          ctx.fail(`FAIL check 205 above p=${P}: expected re=pi/2`);
        }
        for (const yStr of ["1.001", "1.01", "1.019"]) {
          const ref = refAtanImagCut(new D1000(yStr));
          if (!containsRef(b.im.v, b.im.r, ref.im)) {
            ctx.fail(`FAIL check 205 above p=${P} y=${yStr}: ball [${b.im.v} ± ${b.im.r}] misses 1000-digit ref ${ref.im.toPrecision(30)}`);
          }
        }
      }

      const below = encloseInv("atan", new Decimal(0), new Decimal("-1.01"), new Decimal(0), new Decimal("0.009"), true, true, P);
      if (below.kind !== "balls" || below.balls.length !== 1) {
        ctx.fail(`FAIL check 205 below p=${P}: expected 1 ball, got ${below.kind}`);
      } else {
        const b = below.balls[0];
        if (b.re.q?.n !== BigInt(-1) || b.re.q?.d !== BigInt(2)) {
          ctx.fail(`FAIL check 205 below p=${P}: expected re=-pi/2`);
        }
        for (const yStr of ["-1.001", "-1.01", "-1.019"]) {
          const ref = refAtanImagCut(new D1000(yStr));
          if (!containsRef(b.im.v, b.im.r, ref.im)) {
            ctx.fail(`FAIL check 205 below p=${P} y=${yStr}: ball [${b.im.v} ± ${b.im.r}] misses 1000-digit ref ${ref.im.toPrecision(30)}`);
          }
        }
      }
    }

    // 2. Outward-rounded DF/DC endpoints & gap <= 0 fallback (never inward DD/DU or slope=1 fallback).
    const fallbackCases: Array<[string, string, string, number]> = [
      ["neg-straddle-tiny", "-1.0000000000000000000000000000000001", "2e-34", 50],
      ["pos-straddle-tiny", "1.0000000000000000000000000000000001", "2e-34", 50],
      ["neg-within-30d", "-1.0000000000000000000000000000000001", "0", 50],
      ["pos-within-30d", "1.0000000000000000000000000000000001", "0", 50],
      ["pos-touch-1", "1.01", "0.01", 24],
      ["neg-touch-neg1", "-1.01", "0.01", 24],
    ];
    for (const [label, y0, ry, P] of fallbackCases) {
      const ans = encloseInv("atan", new Decimal(0), new D1000(y0), new Decimal(0), new D1000(ry), true, true, P);
      if (ans.kind !== "fallback") {
        ctx.fail(`FAIL check 205 ${label}: expected fallback, got ${ans.kind}`);
      }
    }

    // Strictly below -1 at 30-digit outward boundary must still enclose soundly.
    const negEdge = encloseInv("atan", new Decimal(0), new D1000("-1.00000000000000000000000000002"), new Decimal(0), new D1000("1e-29"), true, true, 50);
    if (negEdge.kind !== "balls" || negEdge.balls.length !== 1) {
      ctx.fail(`FAIL check 205 negEdge: expected 1 ball, got ${negEdge.kind}`);
    } else {
      const b = negEdge.balls[0];
      for (const yStr of ["-1.00000000000000000000000000001", "-1.00000000000000000000000000002", "-1.00000000000000000000000000003"]) {
        const ref = refAtanImagCut(new D1000(yStr));
        if (!containsRef(b.im.v, b.im.r, ref.im)) {
          ctx.fail(`FAIL check 205 negEdge y=${yStr}: missed 1000-digit ref`);
        }
      }
    }

    // 3. touches / distDown must not round |x0 - 1| upward in caller's ROUND_HALF_UP precision.
    const B24 = Decimal.clone({ precision: 24, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
    const poleTouch = encloseInv("atanh", new B24("4e-24"), new Decimal(0), new Decimal("0.999999999999999999999996"), new Decimal(0), true, true, 24);
    if (poleTouch.kind !== "refuse") {
      ctx.fail(`FAIL check 205 touches/distDown: expected refuse when x0+rx == 1 for atanh, got ${poleTouch.kind}`);
    }

    // 4. End-to-end expressions (app, wire, and engineEnclose containment vs 1000-digit reference).
    const exprs: Array<[string, Decimal, number[]]> = [
      ["atan((1.01+0.009*sin(1))*i)", new D1000("1.01").add(new D1000("0.009").mul(new D1000(1).sin())), [40, 120]],
      ["atan((-1.01-0.009*sin(1))*i)", new D1000("-1.01").sub(new D1000("0.009").mul(new D1000(1).sin())), [40, 120]],
      ["atan((1.01+0.009*((10^24-0.49)-10^24))*i)", new D1000("1.01").add(new D1000("0.009").mul(new D1000("-0.49"))), [40, 120]],
      ["atan((-1.01-0.009*((10^24-0.49)-10^24))*i)", new D1000("-1.01").sub(new D1000("0.009").mul(new D1000("-0.49"))), [40, 120]],
      ["atan((1+10^-10)*i)", new D1000(1).add(new D1000(10).pow(-10)), [40, 120]],
      ["atan((-1-10^-10)*i)", new D1000(-1).sub(new D1000(10).pow(-10)), [40, 120]],
      ["atan((1+10^-40)*i)", new D1000(1).add(new D1000(10).pow(-40)), [60, 120]],
      ["atan((-1-10^-40)*i)", new D1000(-1).sub(new D1000(10).pow(-40)), [60, 120]],
    ];

    for (const [source, yRef, precs] of exprs) {
      const ref = refAtanImagCut(yRef);
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      const app = shown(ballExactReport(node, {}, { maxNodes: 80_000 }));
      const wire = shown(reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report);
      if (app === "unverified" || wire === "unverified" || app !== wire) {
        ctx.fail(`FAIL check 205 expr ${source}: app=${app} wire=${wire}`);
      }
      for (const P of precs) {
        const enc = engineEnclose(node, {}, P, { maxNodes: 80_000, deadline: performance.now() + 10_000 });
        if (!enc.ok) {
          ctx.fail(`FAIL check 205 engineEnclose ${source} p=${P}: ${enc.reason}`);
          continue;
        }
        const ok = enc.balls.some((b) => containsRef(b.re.v, b.re.r, ref.re) && containsRef(b.im.v, b.im.r, ref.im));
        if (!ok) {
          ctx.fail(`FAIL check 205 engineEnclose ${source} p=${P}: no ball contains 1000-digit ref`);
        }
      }
    }
  },
};

export default checkModule;
