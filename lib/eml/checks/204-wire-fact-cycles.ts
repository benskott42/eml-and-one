import { engineEnclose } from "../ball-engine";
import { ballExactReport } from "../ball-report";
import { formatExact } from "../exact";
import { invMeaningsOf, meaningsOf, noteInvMeaning, noteMeaning, noteSeriesMeaning, seriesMeaningsOf } from "../facts";
import { tArcosh, tSqrt, tZero } from "../library";
import { E, ONE, isolateCircuit, precisionNoteOf } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Nightly fuzz seed 101 hit V8 heap OOM in packCircuit on
 * `((10^(-130))*acosh(sqrt((1))))`: tArcosh(sqrt(1)) folded tLn(tAdd(t, 0))
 * onto the shared tZero() node and attached invMeanings/precisionNote pointing
 * back to sqrt(1), which already contained tZero() as a sub-gate.
 */
const ACOSH_ONE_CASES = [
  "((10^(-130))*acosh(sqrt((1))))",
  "acosh(sqrt(1))",
  "acosh(0+sqrt(1))",
  "acosh(cos(0))",
  "acosh(1+0)",
  "acosh(1)",
];

const checkModule: CheckModule = {
  id: 204,
  weight: 500,
  run(ctx) {
    for (const source of ACOSH_ONE_CASES) {
      const node = compileExpression(source, {});
      const packed = packCircuit(node);
      if (packed.tokens.length > 500) {
        ctx.fail("FAIL 204 oversized circuit", source, packed.tokens.length);
      }
      const appRep = ballExactReport(node, {}, { maxNodes: 80_000 });
      const wireRep = reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report;
      const appText = appRep.unverified ? null : formatExact(appRep.value).replace(/\u200b/g, "");
      const wireText = wireRep.unverified ? null : formatExact(wireRep.value).replace(/\u200b/g, "");
      if (appText !== "0" || wireText !== "0") {
        ctx.fail("FAIL 204 acosh(1) value", source, "app", appText, "wire", wireText);
      }
      const plain = engineEnclose(node, {}, 120, { words: false, maxNodes: 80_000 });
      if (!plain.ok) {
        ctx.fail("FAIL 204 plain gate walk", source, plain.reason);
      }
    }

    // Shared tZero() is never polluted by tArcosh(sqrt(1)), and unverified sqrt(1) stays refused.
    isolateCircuit(() => {
      const zero = tZero();
      const out = tArcosh(tSqrt(ONE));
      if (invMeaningsOf(zero).length > 0 || precisionNoteOf(zero)?.kind === "arcosh") {
        ctx.fail("FAIL 204 polluted tZero", invMeaningsOf(zero).length, precisionNoteOf(zero)?.kind);
      }
      if (out !== zero) {
        ctx.fail("FAIL 204 tArcosh(tSqrt(ONE)) did not return tZero");
      }

      const unverifiedOut = compileExpression("acosh(sqrt(1)+0*(10^400+pi))", {});
      const packed = packCircuit(unverifiedOut);
      const appUnv = ballExactReport(unverifiedOut, {}, { maxNodes: 80_000 });
      const wireUnv = reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report;
      if (!appUnv.unverified || !wireUnv.unverified) {
        ctx.fail("FAIL 204 unverified acosh(sqrt(1)) certified", appUnv.unverified, wireUnv.unverified);
      }
      if (invMeaningsOf(zero).length > 0 || precisionNoteOf(zero)?.kind === "arcosh") {
        ctx.fail("FAIL 204 unverified polluted tZero", invMeaningsOf(zero).length, precisionNoteOf(zero)?.kind);
      }
    });

    // Fact link helpers refuse cyclic edges rather than hanging packCircuit.
    isolateCircuit(() => {
      const a = tZero();
      const b = E(ONE, a);
      noteInvMeaning(a, "acosh", b);
      noteSeriesMeaning(a, "sin", b);
      noteMeaning(a, "sin", b);
      if (invMeaningsOf(a).some((m) => m.arg === b)) ctx.fail("FAIL 204 cyclic invMeaning added");
      if (seriesMeaningsOf(a).some((m) => m.arg === b)) ctx.fail("FAIL 204 cyclic seriesMeaning added");
      if (meaningsOf(a).some((m) => m.arg === b)) ctx.fail("FAIL 204 cyclic meaning added");
      // Direct self-loop series meaning (arg === node) is allowed and packs cleanly.
      noteSeriesMeaning(b, "sinh", b);
      if (!seriesMeaningsOf(b).some((m) => m.fn === "sinh" && m.arg === b)) ctx.fail("FAIL 204 self seriesMeaning dropped");
      const packed = packCircuit(b);
      if (packed.tokens.length === 0) ctx.fail("FAIL 204 empty packed circuit");
    });
  },
};

export default checkModule;
