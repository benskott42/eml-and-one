import {
  extractCompactVarRpn,
  isValidVarRpn,
  parseGateTree,
  tamariMovesForRpn,
  wrapRpnWithOpcode,
} from "../gate-inspector";
import { evaluate, nodeFromRpn } from "../node";
import type { CheckModule } from "./_types";

const check: CheckModule = {
  id: 342,
  run(ctx) {
    // 1. Parse ln(x) = 11xE1EE (K=7, 3 gates) and verify exact bit-slice spans & intermediate evaluations
    const lnTree = parseGateTree("11xE1EE");
    if (!lnTree) {
      ctx.fail("FAIL 342 parseGateTree('11xE1EE') returned null");
      return;
    }
    if (lnTree.k !== 7 || lnTree.gateCount !== 3 || lnTree.maskBits !== "1110100") {
      ctx.fail("FAIL 342 unexpected ln(x) tree metadata", {
        k: lnTree.k,
        gateCount: lnTree.gateCount,
        maskBits: lnTree.maskBits,
      });
    }
    if (lnTree.xStepIds.length !== 4 || lnTree.xStepIds[0] !== 2 || lnTree.xStepIds[3] !== 6) {
      ctx.fail("FAIL 342 unexpected ln(x) xStepIds", { xStepIds: lnTree.xStepIds });
    }
    // Check each gate's exact slice & numerical value at z = 2 + i
    const z = { re: 2, im: 1 };
    const gate1 = lnTree.nodes[3]!; // 1xE = e - ln(x)
    const gate2 = lnTree.nodes[5]!; // 1xE1E = exp(e - ln(x)) = e^e / x
    const gate3 = lnTree.nodes[6]!; // 11xE1EE = ln(x)
    if (gate1.subRpn !== "1xE" || gate1.start !== 1 || gate1.end !== 4) {
      ctx.fail("FAIL 342 wrong gate1 slice in ln(x)", { gate1 });
    }
    if (gate2.subRpn !== "1xE1E" || gate2.start !== 1 || gate2.end !== 6) {
      ctx.fail("FAIL 342 wrong gate2 slice in ln(x)", { gate2 });
    }
    if (gate3.subRpn !== "11xE1EE" || gate3.start !== 0 || gate3.end !== 7) {
      ctx.fail("FAIL 342 wrong gate3 slice in ln(x)", { gate3 });
    }
    const v3 = evaluate(gate3.subNode, { x: z });
    const expLn = { re: Math.log(Math.hypot(2, 1)), im: Math.atan2(1, 2) };
    if (Math.abs(v3.re - expLn.re) > 1e-12 || Math.abs(v3.im - expLn.im) > 1e-12) {
      ctx.fail("FAIL 342 ln(x) root subNode mismatch", { v3, expLn });
    }

    // 2. Parse K=33 strict sigma(x) and verify extractCompactVarRpn round-trip
    const sigmaRpn = "11x1EE111111EEE1EE11E1EEE1E1EEE1E";
    const sigmaNode = nodeFromRpn(sigmaRpn.split(""));
    const extracted = extractCompactVarRpn(sigmaNode);
    if (extracted !== sigmaRpn) {
      ctx.fail("FAIL 342 extractCompactVarRpn failed on K=33 sigma(x)", { extracted });
    }
    const sigmaTree = parseGateTree(sigmaRpn);
    if (!sigmaTree || sigmaTree.gateCount !== 16 || sigmaTree.rootId !== 32) {
      ctx.fail("FAIL 342 parseGateTree failed on K=33 sigma(x)");
    } else {
      const sv = evaluate(sigmaTree.nodes[sigmaTree.rootId]!.subNode, { x: { re: 0.7, im: -0.3 } });
      // 1 / (1 + exp(-(0.7 - 0.3i)))
      const exRe = Math.exp(-0.7) * Math.cos(0.3);
      const exIm = Math.exp(-0.7) * Math.sin(0.3);
      const dRe = 1 + exRe;
      const dIm = exIm;
      const den = dRe * dRe + dIm * dIm;
      const refRe = dRe / den;
      const refIm = -dIm / den;
      if (Math.abs(sv.re - refRe) > 1e-11 || Math.abs(sv.im - refIm) > 1e-11) {
        ctx.fail("FAIL 342 sigma(x) root evaluation mismatch", { sv, refRe, refIm });
      }
    }

    // 3. Tamari rotations on {1, x, E} preserve validity, length K, and x count
    const moves = tamariMovesForRpn("11xE1EE");
    if (moves.length !== 2) {
      ctx.fail(`FAIL 342 expected 2 Tamari moves for 11xE1EE, got ${moves.length}`, { moves });
    }
    for (const m of moves) {
      if (!isValidVarRpn(m.rpn) || m.rpn.length !== 7) {
        ctx.fail("FAIL 342 invalid Tamari move", { m });
      }
      const xCount = [...m.rpn].filter((c) => c === "x").length;
      if (xCount !== 1) {
        ctx.fail("FAIL 342 Tamari move changed x count", { m });
      }
    }

    // 4. Bit-opcode wraps on x produce valid f(x) circuits matching their exact formulas
    const wraps: Array<[Parameters<typeof wrapRpnWithOpcode>[1], number, number]> = [
      ["exp", 0.5, Math.exp(0.5)],
      ["ln", 2.5, Math.log(2.5)],
      ["eMinus", 1.2, Math.E - 1.2],
      ["oneMinus", 0.4, 0.6],
      ["mobiusOneMinus", 0.25, 0.25 / 0.75],
      ["ln1p", 1.5, Math.log(2.5)],
      ["sigmaStrict", 0.8, 1 / (1 + Math.exp(-0.8))],
    ];
    for (const [opId, xVal, expected] of wraps) {
      const wrapped = wrapRpnWithOpcode("x", opId);
      if (!wrapped || !isValidVarRpn(wrapped)) {
        ctx.fail(`FAIL 342 wrapRpnWithOpcode('x', ${opId}) returned invalid RPN`, { wrapped });
        continue;
      }
      const val = evaluate(nodeFromRpn(wrapped.split("")), { x: { re: xVal, im: 0 } });
      if (Math.abs(val.re - expected) > 1e-11 || Math.abs(val.im) > 1e-11) {
        ctx.fail(`FAIL 342 wrapRpnWithOpcode('x', ${opId}) value mismatch at x=${xVal}`, {
          val,
          expected,
        });
      }
    }

    // 5. Reject invalid inputs
    for (const bad of ["", "1x", "1E", "11EE", "1yE"]) {
      if (isValidVarRpn(bad) || parseGateTree(bad) !== null) {
        ctx.fail(`FAIL 342 accepted invalid RPN ${JSON.stringify(bad)}`);
      }
    }
  },
};

export default check;
