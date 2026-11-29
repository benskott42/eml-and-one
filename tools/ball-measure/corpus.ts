/**
 * Corpora for the ball-only measurement (docs/design/ball-measure.md).
 *
 * - golden: every `expr:` row of lib/eml/golden/golden.txt (203 rows).
 * - fuzz: tools/fuzz/generate.ts, seeds 1–4.
 * - open: the open-item families named for this measurement: signed zeros,
 *   near-pole tan, the x−1 square, exp(x)−1−x, and ln(sin(x)−x).
 */
import { readFileSync } from "node:fs";
import path from "node:path";
import { generateFuzzCases } from "../fuzz/generate";

export type Case = { corpus: "golden" | "fuzz" | "open"; category: string; source: string };

export function goldenCases(root: string): Case[] {
  const text = readFileSync(path.join(root, "lib/eml/golden/golden.txt"), "utf8");
  const out: Case[] = [];
  for (const line of text.split(/\r?\n/)) {
    const m = /^expr: (.*?) \| exact:/.exec(line);
    if (m && m[1]) out.push({ corpus: "golden", category: "golden", source: m[1].trim() });
  }
  return out;
}

export function fuzzCases(countPerSeed: number, seeds: number[]): Case[] {
  const out: Case[] = [];
  for (const seed of seeds) {
    for (const c of generateFuzzCases(countPerSeed, seed)) out.push({ corpus: "fuzz", category: `${c.category}/s${seed}`, source: c.source });
  }
  return out;
}

export function openCases(): Case[] {
  const fam: Record<string, string[]> = {
    // Signed zeros: products, quotients and powers of ±0, and the infinities they feed.
    "signed-zero": [
      "((-(10^(-500)))*0)^3",
      "1/(((-(10^(-500)))*0)^3)",
      "((-0)*(-0))/(-(exp(0.5)^2))",
      "((-0)*(-0))/((-pi)^3)",
      "((-0)*(-0))/(-(10^(-400)))",
      "0/(-(exp(0.5)^2))",
      "atan(1/ln(0))",
      "atan(1/0)",
      "atan(1/(0*sin(1)))",
      "exp(1/0-2)",
      "0*(0-10^(-500))",
      "-(0*(exp(0.5)^2))",
      "((-1)*0)*(exp(0.5)^2)",
      "((cos(2)*i)+0)*0",
      "cos(2)*((i*0)/1)",
      "(0*cos(2))/i",
      "ln(-0)",
      "sqrt(-0)",
      "1/(-0)",
      "1/sqrt(-0)",
      "-0",
      "0-5e-324",
    ],
    // Near-pole tan: odd multiples of pi/2, with and without tiny offsets.
    "tan-pole": [
      "tan(pi/2)",
      "tan(3*pi/2)",
      "tan(-pi/2)",
      "tan(5*pi/2)",
      "tan(pi/2+10^(-30))",
      "tan(pi/2-10^(-30))",
      "tan(pi/2+10^(-200))",
      "tan(pi/2+10^(-400))",
      "tan(pi/2+10^(-20)*i)",
      "1/tan(pi/2)",
      "tan(pi/2)*0",
      "atan(tan(pi/2))",
      "tan(1e22)",
      "tan(1e100)",
      "tan(50000)",
    ],
    // The x−1 square: (x−1) lost to rounding and then squared or scaled by i.
    "x-minus-one": [
      "i*((10^200+i)/(10^200-i)-1)",
      "((10^200+i)/(10^200-i)-1)*i",
      "((10^200+i)/(10^200-i)-1)",
      "((10^100+i)/(10^100-i)-1)*i",
      "(10^300+2)^(-1)",
      "((1+10^(-100))-1)^2",
      "((1+10^(-200))-1)^2",
      "(((1+10^(-130))-1)*i)^2",
      "((1+10^(-130)*i)-1)^2",
      "(exp(10^(-150))-1)^2",
    ],
    // exp(x)−1−x and scaled versions: the square g²/2 sits below the cap.
    "expm1-x": [
      "exp(1e-100)-1-1e-100",
      "exp(1e-200)-1-1e-200",
      "exp(1e-237)-1-1e-237",
      "exp(1e-300)-1-1e-300",
      "10^200*(exp(1e-200)-1-1e-200)",
      "10^400*(exp(1e-200)-1-1e-200)",
      "10^399*(exp(1e-200)-1-1e-200)",
      "10^100*(exp(1e-100)-1-1e-100)",
      "10^200*(exp(1e-100)-1-1e-100)",
      "(exp(1e-100)-1-1e-100)/1e-200",
      "ln(exp(1e-100)-1-1e-100)",
      "ln(exp(1e-200)-1-1e-200)",
      "exp(1e-60)-1-1e-60-1e-120/2",
      "exp(10^(-237))-1-10^(-237)",
      "sqrt(1+10^(-250))-1-10^(-250)/2",
    ],
    // ln(sin(x)−x): the cube x³/6 sits below the cap for small x.
    "ln-sin-x": [
      "ln(sin(1e-100)-1e-100)",
      "ln(sin(1e-50)-1e-50)",
      "ln(sin(1e-30)-1e-30)",
      "ln(sin(1e-160)-1e-160)",
      "ln(1e-100-sin(1e-100))",
      "ln(tan(1e-100)-1e-100)",
      "ln(sinh(1e-100)-1e-100)",
      "(sin(1e-50)-1e-50)*1e150",
      "(sin(1e-100)-1e-100)*1e300",
      "sin(1e-100)-1e-100",
    ],
  };
  const out: Case[] = [];
  for (const [category, list] of Object.entries(fam)) for (const source of list) out.push({ corpus: "open", category, source });
  return out;
}
