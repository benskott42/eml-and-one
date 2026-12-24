import { ballExactReport } from "../ball-report";
import { binaryProgramInfo, isValidBinaryProgram, rpnToBinary } from "../binary";
import { evaluateReport, nodeFromRpn } from "../node";
import type { CheckModule } from "./_types";

type CensusEntry = {
  name: string;
  re: number;
  im: number;
  kAny: number;
  wAny: string;
  usesLn0: boolean;
  kStrict: number | null;
  wStrict: string | null;
};

const E = Math.E;
const PI = Math.PI;
const EE = Math.exp(E);
const LNE1 = Math.log(E - 1);

/**
 * All 51 unconditionally proved exact minimalities from `docs/minimality.md`
 * and `tools/minimality/census.py` (48 at K <= 21 + 3 at K = 23).
 */
const CENSUS_ENTRIES: readonly CensusEntry[] = [
  { name: "1", re: 1, im: 0, kAny: 1, wAny: "1", usesLn0: false, kStrict: 1, wStrict: "1" },
  { name: "e", re: E, im: 0, kAny: 3, wAny: "11E", usesLn0: false, kStrict: 3, wStrict: "11E" },
  { name: "e-1", re: E - 1, im: 0, kAny: 5, wAny: "111EE", usesLn0: false, kStrict: 5, wStrict: "111EE" },
  { name: "e^e", re: EE, im: 0, kAny: 5, wAny: "11E1E", usesLn0: false, kStrict: 5, wStrict: "11E1E" },
  { name: "0", re: 0, im: 0, kAny: 7, wAny: "111E1EE", usesLn0: false, kStrict: 7, wStrict: "111E1EE" },
  { name: "e-ln(e-1)", re: E - LNE1, im: 0, kAny: 7, wAny: "1111EEE", usesLn0: false, kStrict: 7, wStrict: "1111EEE" },
  { name: "e^(e-1)", re: Math.exp(E - 1), im: 0, kAny: 7, wAny: "111EE1E", usesLn0: false, kStrict: 7, wStrict: "111EE1E" },
  { name: "e^e-1", re: EE - 1, im: 0, kAny: 7, wAny: "11E11EE", usesLn0: false, kStrict: 7, wStrict: "11E11EE" },
  { name: "e-e^e", re: E - EE, im: 0, kAny: 9, wAny: "111E1E1EE", usesLn0: false, kStrict: 9, wStrict: "111E1E1EE" },
  { name: "e^(e-1)-1", re: Math.exp(E - 1) - 1, im: 0, kAny: 9, wAny: "111EE11EE", usesLn0: false, kStrict: 9, wStrict: "111EE11EE" },
  { name: "e^e-e", re: EE - E, im: 0, kAny: 9, wAny: "11E11E1EE", usesLn0: false, kStrict: 9, wStrict: "11E11E1EE" },
  { name: "e-ln(e^e-e)", re: E - Math.log(EE - E), im: 0, kAny: 11, wAny: "111E11E1EEE", usesLn0: false, kStrict: 11, wStrict: "111E11E1EEE" },
  { name: "ln(e-1)", re: LNE1, im: 0, kAny: 11, wAny: "11111EEE1EE", usesLn0: false, kStrict: 11, wStrict: "11111EEE1EE" },
  { name: "1-e", re: 1 - E, im: 0, kAny: 13, wAny: "111E1EE11E1EE", usesLn0: false, kStrict: 13, wStrict: "111E1EE11E1EE" },
  { name: "1-ln(e-1)", re: 1 - LNE1, im: 0, kAny: 13, wAny: "111E1EE111EEE", usesLn0: false, kStrict: 13, wStrict: "111E1EE111EEE" },
  { name: "ln(e^e-1)", re: Math.log(EE - 1), im: 0, kAny: 13, wAny: "1111E11EEE1EE", usesLn0: false, kStrict: 13, wStrict: "1111E11EEE1EE" },
  { name: "-1", re: -1, im: 0, kAny: 15, wAny: "11111E1EEEE11EE", usesLn0: true, kStrict: 17, wStrict: "11111EEE1EE11E1EE" },
  { name: "1-e^e", re: 1 - EE, im: 0, kAny: 15, wAny: "111E1EE11E1E1EE", usesLn0: false, kStrict: 15, wStrict: "111E1EE11E1E1EE" },
  { name: "2-e", re: 2 - E, im: 0, kAny: 15, wAny: "111E1EE111EE1EE", usesLn0: false, kStrict: 15, wStrict: "111E1EE111EE1EE" },
  { name: "e-2", re: E - 2, im: 0, kAny: 15, wAny: "11111EEE1EE11EE", usesLn0: false, kStrict: 15, wStrict: "11111EEE1EE11EE" },
  { name: "e-ln(e-1)+ipi", re: E - LNE1, im: PI, kAny: 15, wAny: "1111E1EE11E1EEE", usesLn0: false, kStrict: 15, wStrict: "1111E1EE11E1EEE" },
  { name: "e/(e-1)", re: E / (E - 1), im: 0, kAny: 15, wAny: "111E1EE111EEE1E", usesLn0: false, kStrict: 15, wStrict: "111E1EE111EEE1E" },
  { name: "e^(1-e)", re: Math.exp(1 - E), im: 0, kAny: 15, wAny: "111E1EE11E1EE1E", usesLn0: false, kStrict: 15, wStrict: "111E1EE11E1EE1E" },
  { name: "ln(e^e-e)", re: Math.log(EE - E), im: 0, kAny: 15, wAny: "1111E11E1EEE1EE", usesLn0: false, kStrict: 15, wStrict: "1111E11E1EEE1EE" },
  { name: "-e", re: -E, im: 0, kAny: 17, wAny: "11111E1EEEE11E1EE", usesLn0: true, kStrict: 23, wStrict: "11111E1EE11E1EEE1EE11EE" },
  { name: "-ln(e-1)", re: -LNE1, im: 0, kAny: 17, wAny: "11111E1EEEE111EEE", usesLn0: true, kStrict: 19, wStrict: "111111EEEE1EE11E1EE" },
  { name: "1/(e-1)", re: 1 / (E - 1), im: 0, kAny: 17, wAny: "111E1EE111EEE11EE", usesLn0: false, kStrict: 17, wStrict: "111E1EE111EEE11EE" },
  { name: "1/e", re: 1 / E, im: 0, kAny: 17, wAny: "11111E1EEEE11EE1E", usesLn0: true, kStrict: 19, wStrict: "11111EEE1EE11E1EE1E" },
  { name: "2e-1", re: 2 * E - 1, im: 0, kAny: 17, wAny: "1111E1EE11E1EE1EE", usesLn0: false, kStrict: 17, wStrict: "1111E1EE11E1EE1EE" },
  { name: "e+ipi", re: E, im: PI, kAny: 17, wAny: "111111E1EEEE11EEE", usesLn0: true, kStrict: 19, wStrict: "111111EEE1EE11E1EEE" },
  { name: "-e^e", re: -EE, im: 0, kAny: 19, wAny: "111111E1EEEE11EEE1E", usesLn0: true, kStrict: 21, wStrict: "111111EEE1EE11E1EEE1E" },
  { name: "1/e-1", re: 1 / E - 1, im: 0, kAny: 19, wAny: "11111E1EEEE11EE11EE", usesLn0: true, kStrict: 21, wStrict: "11111EEE1EE11E1EE11EE" },
  { name: "1/e^e", re: Math.exp(-E), im: 0, kAny: 19, wAny: "11111E1EEEE11E1EE1E", usesLn0: true, kStrict: null, wStrict: null },
  { name: "2", re: 2, im: 0, kAny: 19, wAny: "111111EEE1EE11EE1EE", usesLn0: false, kStrict: 19, wStrict: "111111EEE1EE11EE1EE" },
  { name: "e+1", re: E + 1, im: 0, kAny: 19, wAny: "111111E1EEEE11EE1EE", usesLn0: true, kStrict: 21, wStrict: "111111EEE1EE11E1EE1EE" },
  { name: "e-1+ipi", re: E - 1, im: PI, kAny: 19, wAny: "111111E1EEEE11E1EEE", usesLn0: true, kStrict: null, wStrict: null },
  { name: "e^(1/e)", re: Math.exp(1 / E), im: 0, kAny: 19, wAny: "11111E1EEEE11EE1E1E", usesLn0: true, kStrict: 21, wStrict: "11111EEE1EE11E1EE1E1E" },
  { name: "e^e+ipi", re: EE, im: PI, kAny: 19, wAny: "11E11111E1EEEE11EEE", usesLn0: true, kStrict: 21, wStrict: "11E11111EEE1EE11E1EEE" },
  { name: "ln(e-1)+ipi", re: LNE1, im: PI, kAny: 19, wAny: "11111E1EE11E1EEE1EE", usesLn0: false, kStrict: 19, wStrict: "11111E1EE11E1EEE1EE" },
  { name: "+ipi", re: 0, im: PI, kAny: 21, wAny: "1111111E1EEEE11EEE1EE", usesLn0: true, kStrict: 23, wStrict: "1111111EEE1EE11E1EEE1EE" },
  { name: "2e", re: 2 * E, im: 0, kAny: 21, wAny: "111111E1EEEE11E1EE1EE", usesLn0: true, kStrict: null, wStrict: null },
  { name: "e-1/e", re: E - 1 / E, im: 0, kAny: 21, wAny: "111111E1EEEE11EE1E1EE", usesLn0: true, kStrict: 23, wStrict: "111111EEE1EE11E1EE1E1EE" },
  { name: "e-e^2", re: E - E * E, im: 0, kAny: 21, wAny: "1111EE1111EEE1E1EEE1E", usesLn0: false, kStrict: 21, wStrict: "1111EE1111EEE1E1EEE1E" },
  { name: "e^(e+1)", re: Math.exp(E + 1), im: 0, kAny: 21, wAny: "111111E1EEEE11EE1EE1E", usesLn0: true, kStrict: 23, wStrict: "111111EEE1EE11E1EE1EE1E" },
  { name: "e^2", re: E * E, im: 0, kAny: 21, wAny: "111111EEE1EE11EE1EE1E", usesLn0: false, kStrict: 21, wStrict: "111111EEE1EE11EE1EE1E" },
  { name: "e^2-e", re: E * E - E, im: 0, kAny: 21, wAny: "11111EEE111EE1E1EEE1E", usesLn0: false, kStrict: 21, wStrict: "11111EEE111EE1E1EEE1E" },
  { name: "e^e+1", re: EE + 1, im: 0, kAny: 21, wAny: "11E11111E1EEEE11EE1EE", usesLn0: true, kStrict: 23, wStrict: "111111E1E1EEE1EE11EE1EE" },
  { name: "ln(e-2)", re: Math.log(E - 2), im: 0, kAny: 21, wAny: "1111111EEE1EE11EEE1EE", usesLn0: false, kStrict: 21, wStrict: "1111111EEE1EE11EEE1EE" },
  { name: "1+ipi", re: 1, im: PI, kAny: 23, wAny: "1111111E1EEEE11E1EEE1EE", usesLn0: true, kStrict: null, wStrict: null },
  { name: "1-1/e", re: 1 - 1 / E, im: 0, kAny: 23, wAny: "1111111EEE1EEE1EE11EE1E", usesLn0: false, kStrict: 23, wStrict: "1111111EEE1EEE1EE11EE1E" },
  { name: "e^2-1", re: E * E - 1, im: 0, kAny: 23, wAny: "111111EEE1EE11EE1EE11EE", usesLn0: false, kStrict: 23, wStrict: "111111EEE1EE11EE1EE11EE" },
];

const check: CheckModule = {
  id: 343,
  run(ctx) {
    const verifyWitness = (
      label: string,
      rpn: string,
      expectedK: number,
      expectLn0: boolean,
      targetRe: number,
      targetIm: number,
    ) => {
      if (rpn.length !== expectedK) {
        ctx.fail(`FAIL 343 ${label}: expected K=${expectedK}, got ${rpn.length}`);
        return;
      }
      const bits = rpnToBinary(rpn);
      if (!isValidBinaryProgram(BigInt(`0b${bits}`)) || !binaryProgramInfo(bits)?.hex) {
        ctx.fail(`FAIL 343 ${label}: invalid binary program ${rpn}`);
        return;
      }
      const node = nodeFromRpn(rpn.split(""));
      const rep = evaluateReport(node);
      if (rep.overflowed || rep.underflowed) {
        ctx.fail(`FAIL 343 ${label}: float overflow/underflow on ${rpn}`);
        return;
      }
      if (rep.touchedLn0 !== expectLn0) {
        ctx.fail(`FAIL 343 ${label}: touchedLn0=${rep.touchedLn0}, expected ${expectLn0}`);
      }
      const scale = Math.max(1, Math.hypot(targetRe, targetIm));
      const err = Math.hypot(rep.value.re - targetRe, rep.value.im - targetIm) / scale;
      if (!Number.isFinite(err) || err > 1e-11) {
        ctx.fail(`FAIL 343 ${label}: float value mismatch`, { got: rep.value, targetRe, targetIm, err });
      }
      const exact = ballExactReport(node);
      if (exact.unverified === true) {
        ctx.fail(`FAIL 343 ${label}: ballExactReport returned unverified for ${rpn}`);
      }
    };

    for (const entry of CENSUS_ENTRIES) {
      verifyWitness(entry.name, entry.wAny, entry.kAny, entry.usesLn0, entry.re, entry.im);
      if (entry.wStrict && entry.kStrict !== null && entry.wStrict !== entry.wAny) {
        verifyWitness(
          `${entry.name}[strict]`,
          entry.wStrict,
          entry.kStrict,
          false,
          entry.re,
          entry.im,
        );
      }
    }
  },
};

export default check;
