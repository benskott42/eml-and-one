import { ballExactReport } from "../ball-report";
import { V } from "../node";
import { reportUnpacked, WORKER_NODE_BUDGET } from "../packed-eval";
import { compileExpression } from "../parse";
import { OPERATOR_RECORDS } from "../records";
import { packCircuit, unpackCircuit, WIRE_VERSION } from "../wire";
import { shown } from "./_shown";
import type { CheckModule } from "./_types";

/**
 * Out 7 engineering checks:
 * 1. packCircuit emits WIRE_VERSION; unpackCircuit and reportUnpacked reject mismatched versions.
 * 2. OPERATOR_RECORDS documents the K=17 short word for x².
 * 3. Repeated ballExactReport calls with matchOpCache warm produce identical results.
 */
const checkModule: CheckModule = {
  id: 314,
  weight: 1000,
  run(ctx) {
    // 1. WIRE_VERSION emission & mismatch rejection.
    const node = compileExpression("exp(10^(-500))-1-10^(-500)", {});
    const packed = packCircuit(node);
    if (packed.version !== WIRE_VERSION) {
      ctx.fail("FAIL check 314 packCircuit version", packed.version, "want", WIRE_VERSION);
    }

    // Matching version and omitted version both unpack cleanly.
    try {
      unpackCircuit(packed.tokens, packed.root, WIRE_VERSION);
      unpackCircuit(packed.tokens, packed.root);
    } catch (err) {
      ctx.fail("FAIL check 314 valid wire unpack threw", err);
    }

    // Older and newer versions must throw.
    for (const badVersion of [WIRE_VERSION - 1, WIRE_VERSION + 1, 0]) {
      let threw = false;
      try {
        unpackCircuit(packed.tokens, packed.root, badVersion);
      } catch (err) {
        threw = err instanceof Error && err.message.includes("Unsupported wire version");
      }
      if (!threw) ctx.fail("FAIL check 314 unpackCircuit accepted bad version", badVersion);

      let unpackedThrew = false;
      try {
        reportUnpacked(packed.tokens, packed.root, WORKER_NODE_BUDGET, {}, undefined, "ball", badVersion);
      } catch (err) {
        unpackedThrew = err instanceof Error && err.message.includes("Unsupported wire version");
      }
      if (!unpackedThrew) ctx.fail("FAIL check 314 reportUnpacked accepted bad version", badVersion);
    }

    // Mismatched version inside packed envNodes must also throw.
    const varNode = compileExpression("x + 1", { x: V("x") });
    const packedVar = packCircuit(varNode);
    const badEnv = { x: { ...packCircuit(compileExpression("2", {})), version: WIRE_VERSION + 1 } };
    let envThrew = false;
    try {
      reportUnpacked(packedVar.tokens, packedVar.root, WORKER_NODE_BUDGET, { x: { re: 2, im: 0 } }, badEnv, "ball", WIRE_VERSION);
    } catch (err) {
      envThrew = err instanceof Error && err.message.includes("Unsupported wire version");
    }
    if (!envThrew) ctx.fail("FAIL check 314 reportUnpacked accepted bad envNode version");

    // 2. x² short word record in OPERATOR_RECORDS.
    const sqRecord = OPERATOR_RECORDS.find((r) => r.source === "x^2");
    if (!sqRecord?.short || sqRecord.short.word !== "1111xEE1EExE1EE1E") {
      ctx.fail("FAIL check 314 x^2 short word record missing or wrong", sqRecord?.short);
    }

    // 3. matchOpCache consistency across repeated walks on the same compiled DAG.
    for (const source of [
      "(10^233+i)/(10^233-i)-1",
      "min(2, 5) + max(-3, 4)",
      "acosh(0.5-0*i)",
      "acos(acos(0))",
      "sqrt(1+10^(-500))-1-10^(-500)/2",
    ]) {
      const dag = compileExpression(source, {});
      const first = shown(ballExactReport(dag, {}));
      const second = shown(ballExactReport(dag, {}));
      if (first !== second) {
        ctx.fail("FAIL check 314 matchOpCache repeat mismatch", source, first, second);
      }
    }
  },
};

export default checkModule;
