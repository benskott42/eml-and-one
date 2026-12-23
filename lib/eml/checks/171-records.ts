import { APP_SUB_WORD, APP_WORDS, variableRpnFromNode } from "../export";
import { V, evaluateReport } from "../node";
import { compileExpression } from "../parse";
import { SHORT_PROGRAMS, nodeFromCompact } from "../programs";
import { CONSTANT_RECORDS, OPERATOR_RECORDS, sameOnPrincipalBranch, wordValue } from "../records";
import type { CheckModule } from "./_types";

/**
 * The records panel (components/calculator/RecordsPanel.tsx, lib/eml/records.ts) claims:
 * each stored constant word is that constant; each operator's key circuit is the exact word
 * its named Lean theorem proves; each shorter word is exact where the panel says; and only
 * the i word changes on the principal branch.
 */
const CONSTANT_VALUE: Record<string, [number, number]> = {
  "0": [0, 0], "−1": [-1, 0], "2": [2, 0], "−2": [-2, 0], "1/2": [0.5, 0], "−1/2": [-0.5, 0],
  "2/3": [2 / 3, 0], "−2/3": [-2 / 3, 0], "√2": [Math.SQRT2, 0], i: [0, 1], e: [Math.E, 0], π: [Math.PI, 0],
};

const THEOREM_WORD: Record<string, () => string> = {
  "Eml.AppSub.appSub_correct": () => APP_SUB_WORD,
  "Eml.AppOps.add_correct": () => APP_WORDS.add!.word,
  "Eml.AppOps.mul_correct": () => APP_WORDS.mul!.word,
  "Eml.AppOps.div_correct": () => APP_WORDS.div!.word,
  "Eml.AppOps.pow_correct": () => APP_WORDS.pow!.word,
  "Eml.AppOps.logBase_correct": () => APP_WORDS.logBase!.word,
  "Eml.AppOps.avg_correct": () => APP_WORDS.avg!.word,
  "Eml.AppOps.hypot_real_correct": () => APP_WORDS.hypot!.word,
  "Eml.AppOps.sigma_correct": () => APP_WORDS.sigma!.word,
  "Eml.AppOps.sinh_correct": () => APP_WORDS.sinh!.word,
  "Eml.AppOps.cosh_correct": () => APP_WORDS.cosh!.word,
  "Eml.AppOps.tanh_correct": () => APP_WORDS.tanh!.word,
  "Eml.AppOps.cube_correct": () => APP_WORDS.cube!.word,
  "Eml.AppOps.neg_correct": () => APP_WORDS.neg!.word,
  "Eml.AppOps.inv_correct": () => APP_WORDS.inv!.word,
  "Eml.AppOps.subOne_correct": () => APP_WORDS.subOne!.word,
  "Eml.AppOps.addOne_correct": () => APP_WORDS.addOne!.word,
  "Eml.AppOps.twoMul_correct": () => APP_WORDS.twoMul!.word,
  "Eml.AppOps.divTwo_correct": () => APP_WORDS.divTwo!.word,
  "Eml.AppOps.sqrt_correct": () => APP_WORDS.sqrt!.word,
  "Eml.AppOps.sq_correct": () => APP_WORDS.sq!.word,
  "Eml.AppOps.exp_correct": () => APP_WORDS.exp!.word,
  "Eml.AppOps.ln_correct": () => APP_WORDS.ln!.word,
};

type Cx = { re: number; im: number };
/** Sample inputs inside each shorter word's stated domain, and the operation. */
const SHORT_CHECK: Record<string, { want: (x: Cx, y: Cx) => Cx; points: [Cx, Cx][] }> = {
  "x − y": { want: (x, y) => ({ re: x.re - y.re, im: x.im - y.im }), points: [[{ re: 3, im: 7 }, { re: -1, im: 3 }], [{ re: 0, im: 0 }, { re: 2, im: -3.1 }]] },
  "x + y": { want: (x, y) => ({ re: x.re + y.re, im: x.im + y.im }), points: [[{ re: 3, im: 0.5 }, { re: -1, im: 1 }], [{ re: 0, im: 0 }, { re: 5, im: 0 }]] },
  "(x + y)/2": { want: (x, y) => ({ re: (x.re + y.re) / 2, im: (x.im + y.im) / 2 }), points: [[{ re: 3, im: 0.5 }, { re: -1, im: 1 }]] },
  "hypot(x, y)": {
    want: (x, y) => {
      const sRe = x.re * x.re - x.im * x.im + y.re * y.re - y.im * y.im;
      const sIm = 2 * x.re * x.im + 2 * y.re * y.im;
      const r = Math.hypot(sRe, sIm);
      const a = Math.atan2(sIm, sRe) / 2;
      return { re: Math.sqrt(r) * Math.cos(a), im: Math.sqrt(r) * Math.sin(a) };
    },
    points: [[{ re: 3, im: 0 }, { re: 4, im: 0 }], [{ re: 1.2, im: 0.3 }, { re: 0.7, im: -0.2 }]],
  },
  "σ(x)": {
    want: (x) => {
      const m = Math.exp(-x.re);
      const dr = 1 + m * Math.cos(-x.im);
      const di = m * Math.sin(-x.im);
      const d = dr * dr + di * di;
      return { re: dr / d, im: -di / d };
    },
    points: [[{ re: 1, im: 0 }, { re: 0, im: 0 }], [{ re: 0.7, im: 0.4 }, { re: 0, im: 0 }]],
  },
  "sinh x": {
    want: (x) => ({ re: Math.sinh(x.re) * Math.cos(x.im), im: Math.cosh(x.re) * Math.sin(x.im) }),
    points: [[{ re: 1.1, im: 0.3 }, { re: 0, im: 0 }], [{ re: -0.7, im: -0.4 }, { re: 0, im: 0 }]],
  },
  "cosh x": {
    want: (x) => ({ re: Math.cosh(x.re) * Math.cos(x.im), im: Math.sinh(x.re) * Math.sin(x.im) }),
    points: [[{ re: 1.1, im: 0.3 }, { re: 0, im: 0 }], [{ re: -0.7, im: -0.4 }, { re: 0, im: 0 }]],
  },
  "tanh x": {
    want: (x) => {
      const sr = Math.sinh(x.re) * Math.cos(x.im);
      const si = Math.cosh(x.re) * Math.sin(x.im);
      const cr = Math.cosh(x.re) * Math.cos(x.im);
      const ci = Math.sinh(x.re) * Math.sin(x.im);
      const d = cr * cr + ci * ci;
      return { re: (sr * cr + si * ci) / d, im: (si * cr - sr * ci) / d };
    },
    points: [[{ re: 0.8, im: 0.3 }, { re: 0, im: 0 }], [{ re: -0.6, im: -0.2 }, { re: 0, im: 0 }]],
  },
  "x³": {
    want: (x) => {
      const r2 = x.re * x.re - x.im * x.im;
      const i2 = 2 * x.re * x.im;
      return { re: r2 * x.re - i2 * x.im, im: r2 * x.im + i2 * x.re };
    },
    points: [[{ re: 2, im: 0.5 }, { re: 0, im: 0 }], [{ re: -1.5, im: -0.3 }, { re: 0, im: 0 }]],
  },
  "−x": { want: (x) => ({ re: -x.re, im: -x.im }), points: [[{ re: 3, im: 0.5 }, { re: 0, im: 0 }], [{ re: -7, im: -3 }, { re: 0, im: 0 }]] },
  "1/x": {
    want: (x) => {
      const d = x.re * x.re + x.im * x.im;
      return { re: x.re / d, im: -x.im / d };
    },
    points: [[{ re: 3, im: 0.5 }, { re: 0, im: 0 }], [{ re: -4, im: 0 }, { re: 0, im: 0 }]],
  },
  "x − 1": { want: (x) => ({ re: x.re - 1, im: x.im }), points: [[{ re: 3, im: 40 }, { re: 0, im: 0 }], [{ re: 0, im: 0 }, { re: 0, im: 0 }], [{ re: 2.5, im: -9 }, { re: 0, im: 0 }]] },
  "x + 1": { want: (x) => ({ re: x.re + 1, im: x.im }), points: [[{ re: 3, im: 2 }, { re: 0, im: 0 }], [{ re: -6, im: -3 }, { re: 0, im: 0 }]] },
  "2x": { want: (x) => ({ re: 2 * x.re, im: 2 * x.im }), points: [[{ re: 3, im: 1.2 }, { re: 0, im: 0 }], [{ re: -6, im: -1.5 }, { re: 0, im: 0 }]] },
  "x²": {
    want: (x) => ({ re: x.re * x.re - x.im * x.im, im: 2 * x.re * x.im }),
    points: [[{ re: 3, im: 1.5 }, { re: 0, im: 0 }], [{ re: -4, im: 0 }, { re: 0, im: 0 }], [{ re: 0, im: 0 }, { re: 0, im: 0 }]],
  },
};

const checkModule: CheckModule = {
  id: 171,
  weight: 1500,
  run(ctx) {
    for (const record of CONSTANT_RECORDS) {
      const want = CONSTANT_VALUE[record.label];
      if (!want) {
        ctx.fail(`FAIL records: no value for ${record.label}`);
        continue;
      }
      const words = [...record.ours.map((id) => SHORT_PROGRAMS[id] ?? ""), ...(record.oursNoLn0Word ? [record.oursNoLn0Word] : [])];
      for (const word of words) {
        const got = wordValue(word, false);
        if (!word || !got || Math.abs(got.re - want[0]) > 1e-9 || Math.abs(got.im - want[1]) > 1e-9) {
          ctx.fail(`FAIL records: ${record.label} word K ${word.length} is ${got ? `${got.re}+${got.im}i` : "invalid"}`);
        }
      }
      const changes = !sameOnPrincipalBranch(SHORT_PROGRAMS[record.ours[0] ?? ""] ?? "");
      if (changes !== (record.label === "i")) ctx.fail(`FAIL records: principal-branch tag on ${record.label} is ${changes}`);
    }
    for (const record of OPERATOR_RECORDS) {
      const proved = THEOREM_WORD[record.proof];
      const word = variableRpnFromNode(compileExpression(record.source, { x: V("x"), y: V("y") }), 1_000_000);
      if (!proved || word !== proved()) ctx.fail(`FAIL records: ${record.label} circuit is not the word ${record.proof} proves`);
      if (!record.short) continue;
      const sample = SHORT_CHECK[record.label];
      if (!sample) {
        ctx.fail(`FAIL records: no sample check for the shorter ${record.label}`);
        continue;
      }
      const node = nodeFromCompact(record.short.word);
      for (const [x, y] of sample.points) {
        const got = evaluateReport(node, { x, y }).value;
        const w = sample.want(x, y);
        const scale = Math.max(1, Math.hypot(w.re, w.im));
        if (Math.abs(got.re - w.re) > 1e-9 * scale || Math.abs(got.im - w.im) > 1e-9 * scale) {
          ctx.fail(`FAIL records: shorter ${record.label} at x=${x.re}+${x.im}i y=${y.re}+${y.im}i is ${got.re}+${got.im}i`);
        }
      }
    }
  },
};

export default checkModule;
