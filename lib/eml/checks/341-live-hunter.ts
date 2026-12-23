import { binaryToRpn, rpnToBinary } from "../binary";
import { parseHunterTarget } from "../hunter-target";
import { createHunterSession, evalBinaryFast, isValidBinaryWord } from "../live-hunter";
import { evaluateReport, nodeFromRpn } from "../node";
import type { CheckModule } from "./_types";

const check: CheckModule = {
  id: 341,
  run(ctx) {
    // 1. Target parser tests: numbers, fractions, complex, unicode, and symbolic expressions
    const targetCases: Array<[string, number, number, number]> = [
      ["42", 42, 0, 1e-12],
      ["137", 137, 0, 1e-12],
      ["22/7", 22 / 7, 0, 1e-12],
      ["phi", (1 + Math.sqrt(5)) / 2, 0, 1e-12],
      ["φ", (1 + Math.sqrt(5)) / 2, 0, 1e-12],
      ["e^pi", Math.exp(Math.PI), 0, 1e-10],
      ["e^π", Math.exp(Math.PI), 0, 1e-10],
      ["√7", Math.sqrt(7), 0, 1e-12],
      ["pi/3", Math.PI / 3, 0, 1e-12],
      ["1+2i", 1, 2, 1e-12],
      ["−0.5 − 1.5i", -0.5, -1.5, 1e-12],
      ["cos(1)", Math.cos(1), 0, 1e-12],
    ];
    for (const [raw, expRe, expIm, tol] of targetCases) {
      const parsed = parseHunterTarget(raw);
      if (!parsed) {
        ctx.fail(`FAIL 341 parseHunterTarget(${JSON.stringify(raw)}) returned null`);
        continue;
      }
      if (Math.abs(parsed.re - expRe) > tol || Math.abs(parsed.im - expIm) > tol) {
        ctx.fail(`FAIL 341 parseHunterTarget(${JSON.stringify(raw)}) = (${parsed.re}, ${parsed.im})`, {
          expRe,
          expIm,
        });
      }
    }
    for (const bad of ["", "   ", "???", "1/0", "foo_bar_baz"]) {
      if (parseHunterTarget(bad) !== null) {
        ctx.fail(`FAIL 341 parseHunterTarget(${JSON.stringify(bad)}) should be null`);
      }
    }

    // 2. Fast evaluator agrees with evaluateReport on strict and ln0 closed words
    const evalWords: Array<[string, boolean]> = [
      ["1", false],
      ["11E", false], // e
      ["111EE", false], // e - 1
      ["111E1EE", false], // 0
      ["11111E1EEEE11EE", true], // -1 (uses ln 0)
      ["111111E1EEEE11EEE1E", true], // 2 via ln 0 (K=19)
      ["111111EEE1EE1EE11EE", false], // 2 strict (0x7e264, K=19)
      ["111111EEE1EE1EE11EE1E", false], // e^2 strict (K=21)
    ];
    for (const [rpn, expectLn0] of evalWords) {
      const bits = rpnToBinary(rpn);
      if (!isValidBinaryWord(bits)) {
        ctx.fail(`FAIL 341 isValidBinaryWord(${bits}) should be true`);
      }
      const fastNonStrict = evalBinaryFast(bits, false);
      const rep = evaluateReport(nodeFromRpn(rpn.split("")));
      if (!fastNonStrict) {
        ctx.fail(`FAIL 341 evalBinaryFast(${rpn}, false) returned null`);
        continue;
      }
      if (
        Math.abs(fastNonStrict.re - rep.value.re) > 1e-11 ||
        Math.abs(fastNonStrict.im - rep.value.im) > 1e-11
      ) {
        ctx.fail(`FAIL 341 evalBinaryFast mismatch on ${rpn}`, { fastNonStrict, ref: rep.value });
      }
      if (fastNonStrict.usesLn0 !== expectLn0) {
        ctx.fail(`FAIL 341 evalBinaryFast usesLn0 mismatch on ${rpn}`, {
          got: fastNonStrict.usesLn0,
          expectLn0,
        });
      }
      const fastStrict = evalBinaryFast(bits, true);
      if (expectLn0 && fastStrict !== null) {
        ctx.fail(`FAIL 341 strict mode accepted ln0 word ${rpn}`);
      }
      if (!expectLn0 && fastStrict === null) {
        ctx.fail(`FAIL 341 strict mode rejected strict word ${rpn}`);
      }
    }

    // 3. Deterministic exact convergence on small/medium known targets
    const exactTargets: Array<[string, number, number, number, boolean]> = [
      ["2", 2, 0, 35, true],
      ["e+1", Math.E + 1, 0, 45, true],
      ["1/2", 0.5, 0, 45, false],
      ["e^2", Math.E * Math.E, 0, 35, true],
    ];
    for (const [label, re, im, maxK, strict] of exactTargets) {
      const session = createHunterSession({
        targetRe: re,
        targetIm: im,
        maxK,
        strict,
        seed: 20260401,
        topCount: 5,
      });
      const snap = session.stepBatch(300);
      if (!snap.best) {
        ctx.fail(`FAIL 341 hunter returned no best hit for ${label}`);
        continue;
      }
      if (!snap.best.exactMatch || snap.best.relError > 1e-11) {
        ctx.fail(`FAIL 341 hunter missed exact match for ${label}`, { best: snap.best });
      }
      if (snap.best.k > maxK) {
        ctx.fail(`FAIL 341 hunter exceeded maxK=${maxK} on ${label}: got K=${snap.best.k}`);
      }
      if (strict && snap.topHits.some((h) => h.usesLn0)) {
        ctx.fail(`FAIL 341 strict hunter emitted ln0 hit for ${label}`);
      }
      for (const hit of snap.topHits) {
        if (!isValidBinaryWord(hit.bits) || binaryToRpn(hit.bits) !== hit.rpn) {
          ctx.fail(`FAIL 341 invalid hit word on ${label}`, { hit });
        }
      }
    }

    // 4. Evolutionary search on novel targets (42 and 1+2i) improves error & respects invariants
    for (const [label, re, im, strict] of [
      ["42", 42, 0, true],
      ["1+2i", 1, 2, false],
    ] as const) {
      const session = createHunterSession({
        targetRe: re,
        targetIm: im,
        maxK: 65,
        strict,
        seed: 424242,
        topCount: 6,
      });
      const s0 = session.stepBatch(1);
      const s1 = session.stepBatch(900);
      if (!s1.best || s1.evals <= s0.evals) {
        ctx.fail(`FAIL 341 hunter did not advance on ${label}`, { s0: s0.evals, s1: s1.evals });
        continue;
      }
      if (s1.best.relError > 0.05) {
        ctx.fail(`FAIL 341 hunter failed to approach ${label} within 5%`, { best: s1.best });
      }
      if (s1.best.k > 65) {
        ctx.fail(`FAIL 341 hunter exceeded maxK=65 on ${label}`);
      }
      if (strict && s1.topHits.some((h) => h.usesLn0)) {
        ctx.fail(`FAIL 341 strict hunter leaked ln0 hit on ${label}`);
      }
      for (const hit of s1.topHits) {
        if (!isValidBinaryWord(hit.bits)) {
          ctx.fail(`FAIL 341 non-Dyck bitstring in topHits for ${label}: ${hit.bits}`);
        }
      }
    }
  },
};

export default check;
