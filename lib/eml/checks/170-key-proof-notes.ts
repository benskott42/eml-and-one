import { APP_LONG_WORDS } from "../appLongWords";
import { cyrb53 } from "../hash";
import { APP_SUB_WORD, APP_WORDS, variableRpnFromNode } from "../export";
import { binaryNode, unaryNode } from "../library";
import { evaluateReport } from "../node";
import { OP_NOTES } from "../opNotes";
import { nodeFromCompact } from "../programs";
import type { CheckModule } from "./_types";

/**
 * Each key's tooltip says what Lean proves about the circuit it presses (lib/eml/opNotes.ts).
 * That claim must be about this exact circuit: the key's word for variables equals the word
 * the named theorem is about. The `log` key is log base x of y, the proved log(b, x) word
 * with x and y swapped. Each shorter word must compute the operation on its stated inputs.
 */
const PROVED_WORD: Record<string, () => string> = {
  add: () => APP_WORDS.add!.word,
  sub: () => APP_SUB_WORD,
  mul: () => APP_WORDS.mul!.word,
  div: () => APP_WORDS.div!.word,
  pow: () => APP_WORDS.pow!.word,
  log: () => swapXY(APP_WORDS.logBase!.word),
  avg: () => APP_WORDS.avg!.word,
  hypot: () => APP_WORDS.hypot!.word,
  exp: () => APP_WORDS.exp!.word,
  ln: () => APP_WORDS.ln!.word,
  sqrt: () => APP_WORDS.sqrt!.word,
  sqr: () => APP_WORDS.mul!.word.replace("y", "x"),
  inv: () => APP_WORDS.inv!.word,
  minus: () => APP_WORDS.neg!.word,
  sin: () => APP_WORDS.sin!.word,
  cos: () => APP_WORDS.cos!.word,
  tan: () => APP_WORDS.tan!.word,
  sinh: () => APP_WORDS.sinh!.word,
  cosh: () => APP_WORDS.cosh!.word,
  tanh: () => APP_WORDS.tanh!.word,
  arctan: () => APP_WORDS.arctan!.word,
  sigma: () => APP_WORDS.sigma!.word,
};

/** Keys whose proved word is too long to store: APP_LONG_WORDS pins it by length and hash. */
const LONG_WORD: Record<string, string> = { arcsin: "asin", arccos: "acos", arsinh: "asinh" };

function swapXY(word: string): string {
  return word.replace(/[xy]/g, (c) => (c === "x" ? "y" : "x"));
}

type Cx = { re: number; im: number };
const add = (a: Cx, b: Cx): Cx => ({ re: a.re + b.re, im: a.im + b.im });
const sub = (a: Cx, b: Cx): Cx => ({ re: a.re - b.re, im: a.im - b.im });

/** Reference values and sample inputs inside each shorter word's stated domain. */
const SHORT_CASES: Record<string, { want: (x: Cx, y: Cx) => Cx; points: [Cx, Cx][] }> = {
  add: { want: add, points: [[{ re: 3, im: 0.5 }, { re: -1.2, im: 1 }], [{ re: -2, im: -1 }, { re: 0.3, im: 0.2 }], [{ re: 0, im: 0 }, { re: 5, im: 0 }]] },
  sub: { want: sub, points: [[{ re: 3, im: 7 }, { re: -1.2, im: 3 }], [{ re: -2, im: -1 }, { re: 0.3, im: -3.1 }], [{ re: 0, im: 0 }, { re: 5, im: 0 }]] },
  avg: { want: (x, y) => ({ re: (x.re + y.re) / 2, im: (x.im + y.im) / 2 }), points: [[{ re: 3, im: 0.5 }, { re: -1.2, im: 1 }], [{ re: 4, im: 0 }, { re: 6, im: 0 }]] },
  inv: {
    want: (x) => {
      const d = x.re * x.re + x.im * x.im;
      return { re: x.re / d, im: -x.im / d };
    },
    points: [[{ re: 3, im: 0.5 }, { re: 0, im: 0 }], [{ re: -0.25, im: -2 }, { re: 0, im: 0 }], [{ re: -4, im: 0 }, { re: 0, im: 0 }]],
  },
  minus: { want: (x) => ({ re: -x.re, im: -x.im }), points: [[{ re: 3, im: 0.5 }, { re: 0, im: 0 }], [{ re: -0.25, im: -3 }, { re: 0, im: 0 }], [{ re: 7, im: 3.1 }, { re: 0, im: 0 }]] },
};

const checkModule: CheckModule = {
  id: 170,
  weight: 1500,
  run(ctx) {
    for (const [id, note] of Object.entries(OP_NOTES)) {
      if (!note.proof) continue;
      const long = LONG_WORD[id] ? APP_LONG_WORDS[LONG_WORD[id]!] : undefined;
      const proved = PROVED_WORD[id];
      if (!proved && !long) {
        ctx.fail(`FAIL key ${id} claims ${note.proof} but check 117 has no proved word for it`);
        continue;
      }
      let node;
      try {
        node = unaryNode(id);
      } catch {
        node = binaryNode(id);
      }
      const word = variableRpnFromNode(node, 1_000_000);
      const same = long ? !!word && word.length === long.length && cyrb53(word) === long.hash : word === proved?.();
      if (!same) ctx.fail(`FAIL key ${id}: its circuit (K ${word?.length ?? "?"}) is not the word ${note.proof} proves`);
    }
    for (const [id, note] of Object.entries(OP_NOTES)) {
      if (!note.short) continue;
      const cases = SHORT_CASES[id];
      if (!cases) {
        ctx.fail(`FAIL key ${id}: no sample check for its shorter word`);
        continue;
      }
      const node = nodeFromCompact(note.short.word);
      for (const [x, y] of cases.points) {
        const got = evaluateReport(node, { x, y }).value;
        const want = cases.want(x, y);
        const scale = Math.max(1, Math.hypot(want.re, want.im));
        if (Math.abs(got.re - want.re) > 1e-9 * scale || Math.abs(got.im - want.im) > 1e-9 * scale) {
          ctx.fail(`FAIL key ${id} shorter word at x=${x.re}+${x.im}i y=${y.re}+${y.im}i: ${got.re}+${got.im}i, want ${want.re}+${want.im}i`);
        }
      }
    }
  },
};

export default checkModule;
