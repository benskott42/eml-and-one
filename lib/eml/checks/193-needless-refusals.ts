import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import Decimal from "decimal.js";
import { E, ONE, V, isolateCircuit, nodeFromRpn, type Node } from "../node";
import * as lib from "../library";
import { ballExactReport } from "../ball-report";
import { exactParts } from "../exact-format";
import type { ExactReport } from "../report";
import { packCircuit } from "../wire";
import { reportUnpacked } from "../packed-eval";
import type { CheckModule } from "./_types";

/**
 * The 28 listed refusals of a correct value certify again. The −i rows at
 * k = 114 and k = 120 match the 3,000-digit truth as well.
 * (a) holdDustBand / the huge-intermediate refusal, for N3.
 * (b) the dust-band precision jump, for T1 and T3 at ±i·10^(−200) and ±i·10^(−300).
 * (c) proveDustSnap, for the two K10 words, which are +∞ the enclosure never opens.
 * Truths are tools/fuzz/needless-refusal-ref.py at 3,000 digits. The N3 grid
 * (k = 20…120, five shapes, two h) certifies nothing wrong.
 */
type Ref = { inf: 1 | -1 } | { re: string; im: string };

const KS = ["20", "50", "105", "110", "114", "120"];
const SHAPES = ["+r", "-r", "+i", "-i", "c"];
const HS = ["1e-10", "1e-40"];
const WORDS = ["1111E1111EE1EEEE11EEE", "1111E1EE11111EE1EEEEE"];

function restores(shape: string, k: string, h: string): boolean {
  if (shape !== "+i" && shape !== "-i") return false;
  if (["20", "50", "105", "110"].includes(k)) return true;
  if ((k === "114" || k === "120") && h === "1e-40") return true;
  // −i at k = 114 certifies for both h. The point walk used to refuse it.
  return shape === "-i" && k === "114";
}

function staysRefused(): boolean {
  return false;
}

function gOf(shape: string, k: string): [string, string] {
  if (shape === "+r") return [`1e-${k}`, "0"];
  if (shape === "-r") return [`-1e-${k}`, "0"];
  if (shape === "+i") return ["0", `1e-${k}`];
  if (shape === "-i") return ["0", `-1e-${k}`];
  return [`1e-${k}`, `3e-${k}`];
}

function n3(): Node {
  const g = () => V("g");
  const h = () => V("h");
  return E(ONE, lib.tSub(lib.tLn(lib.tExp(g())), lib.tSub(g(), lib.tMul(g(), h()))));
}

function t1(): Node {
  return lib.tLn(lib.tSub(lib.tExp(V("g")), ONE));
}

function t3(): Node {
  return E(ONE, lib.tSub(lib.tExp(V("g")), ONE));
}

function evaluate(node: Node, env: Record<string, ReturnType<typeof exactParts>>, wire: boolean): ExactReport {
  if (!wire) return isolateCircuit(() => ballExactReport(node, env));
  const packed = packCircuit(node);
  return isolateCircuit(() => reportUnpacked(packed.tokens, packed.root, 80_000, env).report);
}

function matches(report: ExactReport, truth: Ref): boolean {
  const re = report.value.re;
  const im = report.value.im;
  if ("inf" in truth) {
    const positive = truth.inf > 0;
    return !re.isFinite() && !re.isNaN() && re.isNeg() !== positive;
  }
  if (!re.isFinite() || !im.isFinite()) return false;
  const wantRe = new Decimal(truth.re);
  const wantIm = new Decimal(truth.im);
  const close = (got: Decimal, want: Decimal): boolean => {
    if (want.isZero()) return got.isZero();
    return got.sub(want).abs().div(want.abs()).lte("1e-11");
  };
  return close(re, wantRe) && close(im, wantIm);
}

const checkModule: CheckModule = {
  id: 193,
  weight: 280000,
  run(ctx) {
    const file = path.join(path.dirname(fileURLToPath(import.meta.url)), "193-needless-refusal-ref.json");
    const ref = JSON.parse(readFileSync(file, "utf8")) as Record<string, Ref>;
    let wrong = 0;
    for (const k of KS) {
      for (const shape of SHAPES) {
        for (const h of HS) {
          const key = `N3 ${shape}${k} ${h}`;
          const truth = ref[key];
          if (!truth) {
            ctx.fail(`FAIL needless ${key}: no truth`);
            continue;
          }
          const [gre, gim] = gOf(shape, k);
          const env = { g: exactParts(gre, gim), h: exactParts(h, "0") };
          const wires = restores(shape, k, h) || staysRefused();
          for (const wire of wires ? [false, true] : [false]) {
            const report = evaluate(n3(), env, wire);
            const where = wire ? "wire" : "app";
            if (staysRefused()) {
              if (!report.unverified) ctx.fail(`FAIL needless ${where} ${key}: a wrong value was certified`);
              continue;
            }
            if (report.unverified) {
              if (restores(shape, k, h)) ctx.fail(`FAIL needless ${where} ${key}: still refused`);
              continue;
            }
            if (!matches(report, truth)) {
              wrong += 1;
              ctx.fail(`FAIL needless ${where} ${key}: certified value does not match the 3,000-digit truth`);
            }
          }
        }
      }
    }
    if (wrong !== 0) ctx.fail(`FAIL needless N3 grid: ${wrong} wrong certificates`);
    for (const k of ["200", "300"]) {
      for (const shape of ["+i", "-i"]) {
        for (const name of ["T1", "T3"] as const) {
          const key = `${name} ${shape}${k}`;
          const truth = ref[key];
          const [gre, gim] = gOf(shape, k);
          const env = { g: exactParts(gre, gim) };
          const node = name === "T1" ? t1() : t3();
          for (const wire of [false, true]) {
            const report = evaluate(node, env, wire);
            const where = wire ? "wire" : "app";
            if (report.unverified || !truth || !matches(report, truth)) {
              ctx.fail(`FAIL needless ${where} ${key}: want the certified truth`);
            }
          }
        }
      }
    }
    for (const word of WORDS) {
      const truth = ref[`K10 ${word}`];
      for (const wire of [false, true]) {
        const report = evaluate(nodeFromRpn(word.split("")), {}, wire);
        const where = wire ? "wire" : "app";
        if (report.unverified || !truth || !matches(report, truth)) {
          ctx.fail(`FAIL needless ${where} ${word}: want certified ∞`);
        }
      }
    }
  },
};

export default checkModule;
