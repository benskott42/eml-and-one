import { engineEnclose } from "../ball-engine";
import { KeyCheckTripwire, keyCheckEnabled, syncKeyCheck, type KeyProbeBall } from "../key-check";
import { compileExpression } from "../parse";
import type { CheckModule } from "./_types";

/**
 * Key-check debug mode. Off unless `EML_KEY_CHECK=1`. Overlap of the two
 * enclosures is the compatibility test, and it is necessary, not sufficient.
 *
 * With the mode on, merging or subtracting opposite-branch balls under one key
 * throws `KeyCheckTripwire`. `EML_226_MUTANT=stub` disables that check, and this
 * self-test then fails. `EML_226_MUTANT=opposite` reports that same trip as a
 * failure, which is the mutant a reviewer runs.
 */
const OPPOSITE: { a: KeyProbeBall; b: KeyProbeBall } = {
  a: { re: ["0", "0.01"], im: ["3.141592653589793", "0.01"] },
  b: { re: ["0", "0.01"], im: ["-3.141592653589793", "0.01"] },
};
/** Centers differ, and each interval still meets the other. */
const OVERLAP: { a: KeyProbeBall; b: KeyProbeBall } = {
  a: { re: ["1", "0.2"], im: ["0", "0.1"] },
  b: { re: ["1.1", "0.2"], im: ["0.05", "0.1"] },
};

const root = compileExpression("1", {});

function probe(op: "merge" | "sub", pair: { a: KeyProbeBall; b: KeyProbeBall }): KeyCheckTripwire | null {
  try {
    engineEnclose(root, {}, 40, { keyProbe: { op, a: pair.a, b: pair.b } });
    return null;
  } catch (err) {
    if (err instanceof KeyCheckTripwire) return err;
    throw err;
  }
}

const checkModule: CheckModule = {
  id: 226,
  weight: 50,
  run(ctx) {
    const savedCheck = process.env.EML_KEY_CHECK;
    const savedMutant = process.env.EML_226_MUTANT;
    const mutant = savedMutant;
    try {
      delete process.env.EML_KEY_CHECK;
      delete process.env.EML_226_MUTANT;
      syncKeyCheck();
      if (keyCheckEnabled()) ctx.fail("FAIL check 226 mode defaults on");
      else console.log("key check default: off");
      if (savedMutant !== undefined) process.env.EML_226_MUTANT = savedMutant;

      delete process.env.EML_KEY_CHECK;
      syncKeyCheck();
      for (const op of ["sub", "merge"] as const) {
        const off = probe(op, OPPOSITE);
        if (off) ctx.fail("FAIL check 226 mode off tripped", op, off.message);
      }

      process.env.EML_KEY_CHECK = "1";
      syncKeyCheck();
      const tripped = (["sub", "merge"] as const).map((op) => probe(op, OPPOSITE));
      const overlap = (["sub", "merge"] as const).map((op) => probe(op, OVERLAP));
      if (mutant === "stub") {
        if (tripped.some((hit) => hit)) ctx.fail("FAIL check 226 stub still tripped");
        else ctx.fail("FAIL check 226 stubbed check let opposite-branch balls share a key");
        return;
      }
      for (const hit of tripped) {
        if (!hit) ctx.fail("FAIL check 226 opposite-branch balls did not trip");
      }
      for (const hit of overlap) {
        if (hit) ctx.fail("FAIL check 226 overlapping enclosures tripped", hit.message);
      }
      if (mutant === "opposite") {
        for (const hit of tripped) if (hit) ctx.fail("FAIL check 226 opposite-branch balls under one key", hit.message);
      }
    } finally {
      if (savedCheck === undefined) delete process.env.EML_KEY_CHECK;
      else process.env.EML_KEY_CHECK = savedCheck;
      if (savedMutant === undefined) delete process.env.EML_226_MUTANT;
      else process.env.EML_226_MUTANT = savedMutant;
      syncKeyCheck();
    }
  },
};

export default checkModule;
