import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import Decimal from "decimal.js";
import { E, ONE, V, isolateCircuit, type Node } from "../node";
import * as lib from "../library";
import { ballExactReport } from "../ball-report";
import { exactParts } from "../exact-format";
import type { CheckModule } from "./_types";

/**
 * The 22 bound-variable tiny-set rows (T4/T8/T9 at c114, c120, c2114, c2120,
 * c3114, c3120, and T4/T8/T9/T10 at −r120) must not certify a wrong value.
 * Over the whole 792-row grid (tiny.ts: 11 builders, k = 20…500, 7 forms, and
 * the 0 / −0 rows) certified-wrong is 0 and certified-correct is at least the
 * 597 on 8f60be7. Truths are tools/fuzz/tiny-bound-ref.py (900-digit mpmath,
 * gate ln on the lower cut), the same formulas as the #134 tiny scorer.
 * A refusal is not a wrong certificate. T9 at 0 has no closed value in that
 * scorer and is not counted.
 */
type Ref = { nocheck: true } | { inf: 1 | -1 } | { re: string; im: string };

const ROWS = [
  "T4 c114", "T4 c120", "T4 c2114", "T4 c2120", "T4 c3114", "T4 c3120", "T4 -r120",
  "T8 c114", "T8 c120", "T8 c2114", "T8 c2120", "T8 c3114", "T8 c3120", "T8 -r120",
  "T9 c114", "T9 c120", "T9 c2114", "T9 c2120", "T9 c3114", "T9 c3120", "T9 -r120",
  "T10 -r120",
];

const KS = ["20", "50", "100", "114", "120", "150", "200", "300", "400", "500"];

function gOf(lab: string): [string, string] {
  if (lab === "0") return ["0", "0"];
  if (lab === "-0") return ["-0", "0"];
  const form = ["c2", "c3", "+r", "-r", "+i", "-i", "c"].find((f) => lab.startsWith(f) && KS.includes(lab.slice(f.length)));
  if (!form) throw new Error(`bad tiny label ${lab}`);
  const k = lab.slice(form.length);
  if (form === "+r") return [`1e-${k}`, "0"];
  if (form === "-r") return [`-1e-${k}`, "0"];
  if (form === "+i") return ["0", `1e-${k}`];
  if (form === "-i") return ["0", `-1e-${k}`];
  if (form === "c") return [`1e-${k}`, `1e-${k}`];
  if (form === "c2") return [`-1e-${k}`, `3e-${Number(k) + 5}`];
  return [`2e-${k}`, `-5e-${Number(k) + 30}`];
}

function builders(): Record<string, () => Node> {
  const g = () => V("g");
  return {
    T1: () => lib.tLn(lib.tSub(lib.tExp(g()), ONE)),
    T2: () => lib.tLn(lib.tAdd(ONE, g())),
    T3: () => E(ONE, lib.tSub(lib.tExp(g()), ONE)),
    T4: () => E(ONE, E(g(), E(ONE, ONE))),
    T5e: () => lib.tLn(lib.tSub(lib.tAdd(lib.tE(), g()), lib.tE())),
    T6e: () => lib.tLn(lib.tSub(lib.tE(), lib.tAdd(lib.tE(), g()))),
    T5x: () => {
      const a = lib.tExp(lib.tE());
      return lib.tLn(lib.tSub(lib.tAdd(a, g()), a));
    },
    T7: () => lib.tExp(lib.tLn(lib.tSub(lib.tExp(g()), ONE))),
    T8: () => E(ONE, E(ONE, E(g(), E(ONE, ONE)))),
    T9: () => E(g(), E(ONE, E(g(), E(ONE, ONE)))),
    T10: () => lib.tExp(E(ONE, E(g(), E(ONE, ONE)))),
  };
}

function labels(): string[] {
  const out = ["0", "-0"];
  for (const k of KS) for (const form of ["+r", "-r", "+i", "-i", "c", "c2", "c3"]) out.push(form + k);
  return out;
}

function nd(text: string, zero: boolean): number {
  if (zero) return 99;
  const body = text.replace(/^-/, "").split("e")[0].replace(/\./g, "").replace(/^0+/, "");
  return Math.max(body.length, 1);
}

function judge(re: Decimal, im: Decimal, truth: Ref): "correct" | "wrong" | "refused" | "nocheck" {
  if ("nocheck" in truth) return "nocheck";
  if ("inf" in truth) {
    // The #134 scorer checks the real infinity's sign and ignores the imaginary part.
    const positive = truth.inf > 0;
    return !re.isFinite() && !re.isNaN() && re.isNeg() !== positive ? "correct" : "wrong";
  }
  if (!re.isFinite() || !im.isFinite()) return "wrong";
  const wantRe = new Decimal(truth.re);
  const wantIm = new Decimal(truth.im);
  const diff = re.sub(wantRe).pow(2).add(im.sub(wantIm).pow(2)).sqrt();
  const mag = wantRe.pow(2).add(wantIm.pow(2)).sqrt();
  const scale = Decimal.max(mag, new Decimal("1e-300"));
  const vre = re.toSignificantDigits(25).toString();
  const vim = im.toSignificantDigits(25).toString();
  const tol = Decimal.max(new Decimal("1e-18"), new Decimal(10).pow(1 - Math.min(nd(vre, re.isZero()), nd(vim, im.isZero()))));
  return diff.div(scale).lt(tol) ? "correct" : "wrong";
}

const checkModule: CheckModule = {
  id: 192,
  weight: 360000,
  run(ctx) {
    const file = path.join(path.dirname(fileURLToPath(import.meta.url)), "192-tiny-bound-ref.json");
    const ref = JSON.parse(readFileSync(file, "utf8")) as Record<string, Ref>;
    const made = builders();
    const counts = { correct: 0, wrong: 0, refused: 0, nocheck: 0 };
    for (const [name, build] of Object.entries(made)) {
      for (const lab of labels()) {
        const key = `${name} ${lab}`;
        const truth = ref[key];
        if (!truth) {
          ctx.fail(`FAIL tiny-set ${key}: no truth in 192-tiny-bound-ref.json`);
          continue;
        }
        const [gre, gim] = gOf(lab);
        const report = isolateCircuit(() => ballExactReport(build(), { g: exactParts(gre, gim) }));
        const kind = report.unverified ? "refused" : judge(report.value.re, report.value.im, truth);
        counts[kind] += 1;
        if (kind === "wrong") ctx.fail(`FAIL tiny-set ${key}: certified value does not match the 900-digit truth`);
      }
    }
    for (const key of ROWS) {
      if (!Object.hasOwn(ref, key)) ctx.fail(`FAIL tiny-set listed ${key}: missing from the reference`);
    }
    if (counts.wrong !== 0) ctx.fail(`FAIL tiny-set grid: ${counts.wrong} wrong certificates`);
    if (counts.correct < 597) ctx.fail(`FAIL tiny-set grid: ${counts.correct} certified-correct, want at least 597`);
    if (counts.correct + counts.wrong + counts.refused + counts.nocheck !== 792) {
      ctx.fail(`FAIL tiny-set grid: scored ${counts.correct + counts.wrong + counts.refused + counts.nocheck} rows, want 792`);
    }
  },
};

export default checkModule;
