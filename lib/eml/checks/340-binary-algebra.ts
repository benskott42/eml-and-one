import type { CheckModule } from "./_types";
import {
  applyBitOpcode,
  balanceBitstring,
  bigintToEmlBinary,
  cycleOrbitAll,
  disassembleBinary,
  emlBinaryToBigint,
  emlBinaryToText,
  integerBinaryProgram,
  tamariNeighbors,
  textToEmlBinary,
} from "../binary-ops";
import { binaryProgramInfo, binaryToRpn, isValidBinaryProgram, rpnToBinary } from "../binary";
import { evaluateReport, nodeFromRpn } from "../node";
import bestKnown from "../best-known.json";

const check: CheckModule = {
  id: 340,
  weight: 200,
  run(ctx) {
    const assert = (cond: boolean, msg: string, ...details: unknown[]) => {
      if (!cond) ctx.fail(`check 340 (binary algebra): ${msg}`, ...details);
    };

    const evalBits = (bits: string) => evaluateReport(nodeFromRpn(binaryToRpn(bits).split(""))).value;
    const close = (a: number, b: number, tol = 1e-11) => Math.abs(a - b) <= tol;

    // 1. Bit-level opcodes on e (110) and 2 (0x7e264)
    const eBits = "110";
    const expE = applyBitOpcode(eBits, "exp");
    assert(expE === "11010", "exp(e) should append 10", expE);
    assert(isValidBinaryProgram(BigInt(`0b${expE}`)), "exp(e) must be valid");
    assert(close(evalBits(expE).re, Math.exp(Math.E), 1e-10) && close(evalBits(expE).im, 0), "exp(e) numeric", evalBits(expE));

    const expM1E = applyBitOpcode(eBits, "expMinus1");
    assert(expM1E === "1101100", "exp(e)-1 should append 1100", expM1E);
    assert(close(evalBits(expM1E).re, Math.exp(Math.E) - 1, 1e-10) && close(evalBits(expM1E).im, 0), "exp(e)-1 numeric");

    const lnE = applyBitOpcode(eBits, "ln");
    assert(lnE === "111100100", "ln(e) should wrap 11..0100", lnE);
    assert(close(evalBits(lnE).re, 1) && close(evalBits(lnE).im, 0), "ln(e) == 1", evalBits(lnE));

    const eMinusE = applyBitOpcode(eBits, "eMinus");
    assert(close(evalBits(eMinusE).re, 0) && close(evalBits(eMinusE).im, 0), "e - e == 0", evalBits(eMinusE));

    const decE = applyBitOpcode(eBits, "dec");
    assert(close(evalBits(decE).re, Math.E - 1) && close(evalBits(decE).im, 0), "e - 1 numeric", evalBits(decE));

    const negE = applyBitOpcode(eBits, "neg");
    assert(close(evalBits(negE).re, -Math.E) && close(evalBits(negE).im, 0), "-e numeric", evalBits(negE));

    const invE = applyBitOpcode(eBits, "inv");
    assert(close(evalBits(invE).re, 1 / Math.E) && close(evalBits(invE).im, 0), "1/e numeric", evalBits(invE));

    const twoBits = integerBinaryProgram(2);
    const threeBits = integerBinaryProgram(3);
    const mobSub3 = applyBitOpcode(threeBits, "mobiusSub");
    assert(mobSub3.length === threeBits.length + 14 && isValidBinaryProgram(BigInt(`0b${mobSub3}`)), "mobiusSub(3) valid");
    assert(close(evalBits(mobSub3).re, 3 / 2) && close(evalBits(mobSub3).im, 0), "mobiusSub(3) == 3/2", evalBits(mobSub3));

    const mob1m3 = applyBitOpcode(threeBits, "mobiusOneMinus");
    assert(mob1m3.length === threeBits.length + 14 && isValidBinaryProgram(BigInt(`0b${mob1m3}`)), "mobiusOneMinus(3) valid");
    assert(close(evalBits(mob1m3).re, -3 / 2) && close(evalBits(mob1m3).im, 0), "mobiusOneMinus(3) == -3/2", evalBits(mob1m3));

    const invSub13 = applyBitOpcode(threeBits, "invSub1");
    assert(invSub13.length === threeBits.length + 16 && isValidBinaryProgram(BigInt(`0b${invSub13}`)), "invSub1(3) valid");
    assert(close(evalBits(invSub13).re, 1 / 2) && close(evalBits(invSub13).im, 0), "invSub1(3) == 1/2", evalBits(invSub13));

    const inc2 = applyBitOpcode(twoBits, "inc");
    assert(inc2.length === twoBits.length + 18 && isValidBinaryProgram(BigInt(`0b${inc2}`)), "inc(2) valid");
    assert(close(evalBits(inc2).re, 3) && close(evalBits(inc2).im, 0), "inc(2) == 3", evalBits(inc2));

    const negStrict2 = applyBitOpcode(twoBits, "negStrict");
    assert(negStrict2.length === twoBits.length + 16 && isValidBinaryProgram(BigInt(`0b${negStrict2}`)), "negStrict(2) valid");
    const negStrict2Rep = evaluateReport(nodeFromRpn(binaryToRpn(negStrict2).split("")));
    assert(!negStrict2Rep.touchedLn0 && close(negStrict2Rep.value.re, -2) && close(negStrict2Rep.value.im, 0), "negStrict(2) == -2 without ln 0", negStrict2Rep);

    const invStrict2 = applyBitOpcode(twoBits, "invStrict");
    assert(invStrict2.length === twoBits.length + 16 && isValidBinaryProgram(BigInt(`0b${invStrict2}`)), "invStrict(2) valid");
    const invStrict2Rep = evaluateReport(nodeFromRpn(binaryToRpn(invStrict2).split("")));
    assert(!invStrict2Rep.touchedLn0 && close(invStrict2Rep.value.re, 0.5) && close(invStrict2Rep.value.im, 0), "invStrict(2) == 1/2 without ln 0", invStrict2Rep);

    // Disassembly round-trips for newly mined opcodes
    assert(disassembleBinary(mobSub3).layers[0]?.opcode.id === "mobiusSub", "disassemble mobiusSub(3)");
    assert(disassembleBinary(mob1m3).layers[0]?.opcode.id === "mobiusOneMinus", "disassemble mobiusOneMinus(3)");
    assert(disassembleBinary(invSub13).layers[0]?.opcode.id === "invSub1", "disassemble invSub1(3)");
    assert(disassembleBinary(inc2).layers[0]?.opcode.id === "inc", "disassemble inc(2)");
    assert(disassembleBinary(negStrict2).layers[0]?.opcode.id === "negStrict", "disassemble negStrict(2)");
    assert(disassembleBinary(invStrict2).layers[0]?.opcode.id === "invStrict", "disassemble invStrict(2)");

    // 2. Infinite integer family matches best-known 2, 3, 4 and evaluates to n for n = 1..7
    const programs = bestKnown.programs as Record<string, string>;
    for (const n of [2, 3, 4]) {
      const bits = integerBinaryProgram(n);
      const expected = rpnToBinary(programs[String(n)]!);
      assert(bits === expected, `integerBinaryProgram(${n}) matches best-known`, { bits, expected });
    }
    for (let n = 1; n <= 7; n += 1) {
      const bits = integerBinaryProgram(n);
      assert(bits.length === 10 * n - 1, `integerBinaryProgram(${n}) length == ${10 * n - 1}`, bits.length);
      assert(isValidBinaryProgram(BigInt(`0b${bits}`)), `integerBinaryProgram(${n}) valid`);
      const v = evalBits(bits);
      assert(close(v.re, n, 1e-8) && close(v.im, 0, 1e-8), `integerBinaryProgram(${n}) == ${n}`, v);
    }

    // 3. Disassembler recognizes exact algebraic wrappers on best-known constants
    const minus1Dis = disassembleBinary(rpnToBinary(programs["-1"]!));
    assert(minus1Dis.layers.length === 1 && minus1Dis.layers[0]!.opcode.id === "neg", "-1 peels neg(1)", minus1Dis);
    assert(minus1Dis.coreName === "1", "-1 core is 1", minus1Dis.coreName);

    const minus2Dis = disassembleBinary(rpnToBinary(programs["-2"]!));
    assert(
      minus2Dis.layers.map((l) => l.opcode.id).join(",") === "mobiusNeg,eMinusLn" && minus2Dis.coreName === "0",
      "-2 disassembles via 0x1a8c Möbius map on e - ln(0)",
      minus2Dis,
    );
    const expM1Dis = disassembleBinary(expM1E);
    assert(
      expM1Dis.layers.length === 1 && expM1Dis.layers[0]!.opcode.id === "expMinus1" && expM1Dis.coreName === "e",
      "exp(e)-1 peels 0xc to core e",
      expM1Dis,
    );

    const ln2Dis = disassembleBinary(rpnToBinary(programs["ln2"]!));
    assert(ln2Dis.layers[0]?.opcode.id === "ln", "ln2 outer layer is ln", ln2Dis);

    const fourDis = disassembleBinary(rpnToBinary(programs["4"]!));
    assert(
      fourDis.layers.map((l) => l.opcode.id).join(",") === "eMinus,dec,dec,dec" && fourDis.coreName === "e − 1",
      "4 disassembles as e - (((e-1)-1)-1)-1",
      fourDis,
    );
    const twoThirdsDis = disassembleBinary(rpnToBinary(programs["2/3"]!));
    assert(
      twoThirdsDis.layers[0]?.opcode.id === "mobiusHalf",
      "2/3 outer layer is 0x3522 Möbius involution x/(2x-1)",
      twoThirdsDis,
    );
    const minusThreeDis = disassembleBinary(rpnToBinary(programs["-3"]!));
    assert(
      minusThreeDis.layers[0]?.opcode.id === "mobiusNeg",
      "-3 outer layer is 0x1a8c Möbius map (2x-1)/(1-x)",
      minusThreeDis,
    );
    // Segments concatenate back to exact bits
    for (const id of ["-1", "2", "ln2", "3", "4", "-2", "e^2", "2/3", "-3", "1/3"]) {
      const bits = rpnToBinary(programs[id]!);
      const dis = disassembleBinary(bits);
      assert(dis.segments.map((s) => s.bits).join("") === bits, `disassemble segments concat == bits for ${id}`);
    }

    // 4. Tamari rotations: length-preserving, strictly monotonic in binary value, symmetric (involutive)
    const zeroBits = "1110100"; // 0x74 (K = 7)
    const zeroInt = BigInt(`0b${zeroBits}`);
    const zeroMoves = tamariNeighbors(zeroBits);
    assert(zeroMoves.length === 2, "0x74 has 2 Tamari neighbors (one left, one right)", zeroMoves);
    for (const move of zeroMoves) {
      assert(move.bits.length === zeroBits.length, "Tamari preserves K");
      const mInt = BigInt(`0b${move.bits}`);
      assert(isValidBinaryProgram(mInt), "Tamari neighbor is valid binary program", move);
      if (move.direction === "right") {
        assert(mInt > zeroInt, "right rotation strictly increases binary integer", { zeroInt, mInt });
      } else {
        assert(mInt < zeroInt, "left rotation strictly decreases binary integer", { zeroInt, mInt });
      }
      // Inverse edge must return to zeroBits
      const back = tamariNeighbors(move.bits).some((m) => m.bits === zeroBits);
      assert(back, "Tamari graph is undirected / symmetric", move);
    }

    // Check K = 7 Tamari associahedron (pentagon: 5 vertices, every vertex has degree 2)
    const k7 = ["1101010", "1101100", "1110010", "1110100", "1111000"];
    for (const b of k7) {
      assert(tamariNeighbors(b).length === 2, `K=7 associahedron pentagon degree 2 for ${b}`);
    }

    // 5. Cycle Lemma full orbit
    const wheel = cycleOrbitAll("1001110"); // 0x4e -> rotates left by 3 to 1110100 (0x74)
    assert(wheel.rotations.length === 7, "orbit size is 2g+1 = 7");
    assert(wheel.rotations.filter((r) => r.valid).length === 1, "exactly one valid rotation in orbit");
    assert(wheel.canonicalOffset === 3 && wheel.canonicalHex === "0x74", "0x4e rotates by 3 to 0x74", wheel);

    const balanced = balanceBitstring("1011");
    assert(cycleOrbitAll(balanced).rotations.filter((r) => r.valid).length === 1, "balanceBitstring produces valid orbit");

    // 6. Lossless UTF-8 & BigInt Catalan codec round-trip
    for (const sample of ["", "hi", "EML", "42", "π", "ben"]) {
      const enc = textToEmlBinary(sample);
      assert(isValidBinaryProgram(enc.binaryInt), `encoded "${sample}" is valid binary program`);
      assert(binaryProgramInfo(enc.bits)?.hex === enc.hex, `hex matches for "${sample}"`);
      const dec = emlBinaryToText(enc.bits);
      assert(dec === sample, `text codec round-trip for "${sample}"`, { enc, dec });
    }
    for (const n of [BigInt(0), BigInt(1), BigInt(5), BigInt(2431), BigInt(999999)]) {
      const enc = bigintToEmlBinary(n);
      assert(emlBinaryToBigint(enc.bits) === n, `bigint codec round-trip for ${n}`);
    }
  },
};

export default check;
