import { APP_SUB_WORD, APP_WORDS } from "./export";
import { dependsOnUnverified, exactDecimalOf, exactRationalOf, factsOf, isComplexZero, isUnverified, markComplexZero, provenInteger, subOperandsOf, sumOperandsOf } from "./facts";
import { evaluateReport, input, type Node } from "./node";

let privateZeroId = 0;

/**
 * Complex zeros whose imaginary sign is negative in Annex G (such as 0/i = +0−0i,
 * 0·(−i) = +0−0i, or 0−0·i = +0−0i). They must not be treated as +0+0i in loaded
 * words.
 */
const negImagComplexZeros = new WeakSet<Node>();

export function markNegImagComplexZero(node: Node): Node {
  negImagComplexZeros.add(node);
  return node;
}

export function isNegImagComplexZero(node: Node): boolean {
  return negImagComplexZeros.has(node);
}

/**
 * A loaded word is raw gates. Gates drop the sign of a real zero, and they have
 * no note for a complex zero (i·0). Exact mode used to refuse the whole word
 * whenever a field was that complex zero. It now refuses only where the result
 * would read the sign, or where the gates would certify +0 for a real −0.
 *
 * Whitelist-only state lattice:
 * - "clean": no zero-sign dependency.
 * - "plus0": a real +0 field (still +0 after positive real scaling).
 * - "dropped": a real −0 produced by negating or negatively scaling a real +0;
 *   raw gates drop the −0 sign to +0, so it must be refused at top level or in
 *   any sign-reading operation (only ZERO_VALUE / positive-base pow can consume it).
 * - "z0": a +0+0i complex zero (i·0, 0·i, (i·0)^1, (i·0)/1), still +0 after
 *   positive real scaling; safe to certify as 0 at top level.
 * - "z0_dropped": a complex-zero product whose real sign may be −0 (e.g. (i·0)·(i·0));
 *   must be refused at top level, and only ZERO_VALUE / positive-base pow can consume it.
 * - "z0_val": a positive real value with untracked ±0i imaginary sign (from exp, 2^x,
 *   cosh, cos, sigma of a z0/dropped zero, optionally scaled by a positive real);
 *   safe at top level, but NEVER allowed into negation, negative scaling, or any
 *   branch-cut / sign-reading operation.
 * - "read": sign-dependent or unwhitelisted operation; refused.
 */

type St = "clean" | "plus0" | "imag0" | "z0" | "z0_dropped" | "z0_val" | "dropped" | "read";

type Tok = { k: "1" } | { k: "x" } | { k: "y" } | { k: "E"; a: Tok; b: Tok };

type Template = { name: string; gates: number; tree: Tok };

const SCALE = new Set(["mulTwo", "twoMul", "divTwo"]);
/** Even at 0, or exp(0) = 1. The sign of the zero is not in the real part. */
const ZERO_VALUE = new Set(["exp", "expE", "cos", "cosh", "sigma"]);

function parseWord(word: string): Tok | null {
  const st: Tok[] = [];
  for (const c of word) {
    if (c === "1") st.push({ k: "1" });
    else if (c === "x" || c === "y") st.push({ k: c });
    else if (c === "E") {
      const b = st.pop();
      const a = st.pop();
      if (!a || !b) return null;
      st.push({ k: "E", a, b });
    } else return null;
  }
  return st.length === 1 ? (st[0] ?? null) : null;
}

let _templates: Template[] | null = null;
function getTemplates(): Template[] {
  if (_templates) return _templates;
  _templates = [...Object.entries(APP_WORDS), ["sub", { word: APP_SUB_WORD }] as const]
    .flatMap(([name, { word }]) => {
      const tree = parseWord(word);
      if (!tree) return [];
      return [{ name, gates: word.split("E").length - 1, tree }];
    })
    .sort((a, b) => b.gates - a.gates);
  return _templates;
}

function treeGates(root: Node): number {
  const memo = new Map<number, number>();
  const go = (node: Node): number => {
    const hit = memo.get(node.id);
    if (hit !== undefined) return hit;
    const n = node.type === "eml" ? 1 + go(node.a) + go(node.b) : 0;
    memo.set(node.id, n);
    return n;
  };
  return go(root);
}

function matchTemplate(node: Node, tree: Tok): { x: Node; y?: Node } | null {
  const bind: { x?: Node; y?: Node } = {};
  const go = (u: Tok, m: Node): boolean => {
    if (u.k === "1") return m.type === "one";
    if (u.k === "x" || u.k === "y") {
      const prev = bind[u.k];
      if (prev && prev !== m) return false;
      bind[u.k] = m;
      return true;
    }
    return m.type === "eml" && go(u.a, m.a) && go(u.b, m.b);
  };
  if (!go(tree, node) || !bind.x) return null;
  return { x: bind.x, y: bind.y };
}

/** A real whose sign is obvious: 1, a proven integer, or a float well clear of 0. */
function realSign(node: Node): -1 | 1 | null {
  if (node.type === "var") return null;
  if (node.type === "one") return 1;
  const n = provenInteger(node);
  if (n !== undefined && n !== BigInt(0)) return n > BigInt(0) ? 1 : -1;
  try {
    const report = evaluateReport(node);
    if (report.unverified) return null;
    const { re, im } = report.value;
    if (!(im === 0 || Object.is(im, -0)) || !Number.isFinite(re) || Math.abs(re) < 1e-6) return null;
    if (Object.is(re, -0) || re === 0) return null;
    return re > 0 ? 1 : -1;
  } catch {
    return null;
  }
}

function mulSt(a: St, b: St, an: Node, bn: Node): St {
  if (a === "read" || b === "read" || a === "z0_dropped" || b === "z0_dropped") return "read";
  if (a === "z0_val" || b === "z0_val") {
    if (a === "z0_val" && b === "clean" && realSign(bn) === 1) return "z0_val";
    if (b === "z0_val" && a === "clean" && realSign(an) === 1) return "z0_val";
    return "read";
  }
  if (a === "z0" || b === "z0") {
    // (i·0)·(i·0) = −0 in Annex G: cannot certify +0 at top level, only feed ZERO_VALUE / pow.
    if (a === "z0" && b === "z0") return "z0_dropped";
    if ((a === "z0" && b === "plus0") || (b === "z0" && a === "plus0")) return "z0";
    if (a === "z0" && b === "clean" && realSign(bn) === 1) return "z0";
    if (b === "z0" && a === "clean" && realSign(an) === 1) return "z0";
    return "read";
  }
  if (a === "imag0" || b === "imag0") {
    if (a === "imag0" && b === "clean" && realSign(bn) === 1) return "imag0";
    if (b === "imag0" && a === "clean" && realSign(an) === 1) return "imag0";
    return "read";
  }
  if (a === "dropped" || b === "dropped") {
    if (a === "dropped" && b === "clean" && realSign(bn) === 1) return "dropped";
    if (b === "dropped" && a === "clean" && realSign(an) === 1) return "dropped";
    return "read";
  }
  if (a === "plus0" || b === "plus0") {
    if (a === "plus0" && b === "plus0") return "plus0";
    const other = a === "plus0" ? bn : an;
    const sign = realSign(other);
    if (sign === 1) return "plus0";
    if (sign === -1) return "dropped";
    // Non-real factor beside real +0 (e.g. i·0, 2i·0): imaginary zero (W14 / check 246).
    return "imag0";
  }
  return "clean";
}

function divSt(num: St, den: St, numN: Node, denN: Node): St {
  if (num === "read" || den === "read") return "read";
  if (den === "z0" || den === "z0_dropped" || den === "z0_val" || den === "dropped") return "read";
  if (den === "imag0") {
    // Real / (pure-imag · 0): leave to ball-engine (check 246: 1/(x*y) at (2i, 0) = −∞i).
    return num === "clean" && realSign(numN) !== null ? "clean" : "read";
  }
  if (num === "z0_dropped") return "read";
  if (num === "z0_val") return den === "clean" && realSign(denN) === 1 ? "z0_val" : "read";
  if (num === "z0") return den === "clean" && realSign(denN) === 1 ? "z0" : "read";
  if (num === "imag0") return den === "clean" && realSign(denN) === 1 ? "imag0" : "read";
  if (num === "dropped") return den === "clean" && realSign(denN) === 1 ? "dropped" : "read";
  if (den === "plus0") return "clean";
  if (num === "plus0") {
    const sign = realSign(denN);
    if (sign === 1) return "plus0";
    if (sign === -1) return "dropped";
    // Non-real denominator beside real +0 (e.g. y/x at (i, 0)): imaginary zero (W14 / check 246).
    return "imag0";
  }
  return "clean";
}

function scaleSt(arg: St): St {
  if (arg === "read" || arg === "z0_dropped") return "read";
  return arg;
}

/** True when a clean node evaluates to exact real −1 (including raw EML gate trees for −1). */
function isMinusOne(node: Node): boolean {
  if (node.type === "var") return false;
  if (provenInteger(node) === BigInt(-1)) return true;
  try {
    const report = evaluateReport(node);
    if (report.unverified) return false;
    const { re, im } = report.value;
    return re === -1 && (im === 0 || Object.is(im, -0));
  } catch {
    return false;
  }
}

/** True when a clean node evaluates to exact real +0 (including raw EML gate trees for 0). */
function isRealZero(node: Node): boolean {
  if (realPlusZero(node)) return true;
  if (node.type === "var") return false;
  try {
    const report = evaluateReport(node);
    if (report.unverified) return false;
    const { re, im } = report.value;
    return Object.is(re, 0) && (im === 0 || Object.is(im, -0));
  } catch {
    return false;
  }
}

function powSt(base: St, expn: St, baseN: Node, expnN: Node): St {
  if (base === "read" || expn === "read") return "read";
  if (base === "z0" || base === "z0_dropped" || base === "z0_val" || base === "dropped") return "read";
  if (base === "imag0") {
    // (x*y)^(-1) and (y/x)^(-1) at (i, 0): leave to ball-engine (check 246).
    return expn === "clean" && isMinusOne(expnN) ? "clean" : "read";
  }
  if (expn === "z0" || expn === "z0_dropped" || expn === "dropped" || expn === "imag0") {
    return base === "clean" && realSign(baseN) === 1 ? "z0_val" : "read";
  }
  if (expn === "z0_val") return "read";
  // Real +0 as base or exponent is already handled accurately by the gates / ball engine.
  return "clean";
}

function holeSt(holes: St[]): St {
  if (holes.some((s) => s !== "clean" && s !== "plus0")) return "read";
  return "clean";
}

function apply(name: string, x: St, y: St | null, xn: Node, yn: Node | null): St {
  if (name === "add" || name === "sub") {
    if (y === null || !yn) return "read";
    if (name === "add") {
      if (x === "dropped" && (y === "plus0" || (y === "clean" && isRealZero(yn)))) return "plus0";
      if (y === "dropped" && (x === "plus0" || (x === "clean" && isRealZero(xn)))) return "plus0";
    }
    if (name === "sub" && y === "dropped" && (x === "plus0" || (x === "clean" && isRealZero(xn)))) {
      return "plus0";
    }
    if ((x !== "clean" && x !== "plus0") || (y !== "clean" && y !== "plus0")) return "read";
    if (name === "sub" && xn === yn) {
      return x === "plus0" || realSign(xn) !== null || isRealZero(xn) ? "plus0" : "z0";
    }
    if ((x === "plus0" || isRealZero(xn)) && (y === "plus0" || isRealZero(yn))) return "plus0";
    return "clean";
  }
  if (name === "mul") return y === null || !yn ? "read" : mulSt(x, y, xn, yn);
  if (name === "div") return y === null || !yn ? "read" : divSt(x, y, xn, yn);
  if (SCALE.has(name)) return scaleSt(x);
  if (name === "pow") return y === null || !yn ? "read" : powSt(x, y, xn, yn);
  if (name === "neg") {
    if (x === "plus0") return "dropped";
    if (x === "dropped") return "plus0";
    if (x === "clean") return "clean";
    return "read";
  }
  if (name === "inv") {
    if (x === "clean" || x === "plus0" || x === "imag0") return "clean";
    return "read";
  }
  if (ZERO_VALUE.has(name)) {
    if (x === "clean" || x === "plus0") return "clean";
    if (x === "z0" || x === "z0_dropped" || x === "dropped" || x === "imag0") return "z0_val";
    return "read";
  }
  return holeSt(y === null ? [x] : [x, y]);
}

function contains(root: Node, mark: ReadonlySet<Node>): boolean {
  const seen = new Set<number>();
  const stack: Node[] = [root];
  while (stack.length) {
    const node = stack.pop();
    if (!node || seen.has(node.id)) continue;
    seen.add(node.id);
    if (mark.has(node)) return true;
    if (node.type === "eml") stack.push(node.a, node.b);
  }
  return false;
}

/** True when a substituted word contains a self-subtraction `sub(a, a)` that can produce a zero. */
export function wordHasSelfSub(root: Node): boolean {
  const subTemplate = getTemplates().find((t) => t.name === "sub");
  if (!subTemplate) return false;
  const seen = new Set<number>();
  const stack: Node[] = [root];
  while (stack.length) {
    const node = stack.pop();
    if (!node || seen.has(node.id)) continue;
    seen.add(node.id);
    if (node.type !== "eml") continue;
    if (treeGates(node) >= subTemplate.gates) {
      const bound = matchTemplate(node, subTemplate.tree);
      if (bound && bound.y === bound.x) return true;
    }
    stack.push(node.a, node.b);
  }
  return false;
}

/**
 * True when this substituted word must not certify: it reads a complex zero's
 * sign, or the gates would print +0 where real arithmetic says −0.
 * A complex zero whose own sign is not +0+0i (e.g. 0/i, 0·(−i), −(i·0)) is
 * refused whole, same as before.
 */
export function wordReadsZeroSign(root: Node, z0: ReadonlySet<Node>, plus0: ReadonlySet<Node>): boolean {
  for (const node of z0) if (!complexZeroIsPlus(node)) return true;
  if (z0.size === 0 && plus0.size === 0 && !wordHasSelfSub(root)) return false;
  const st = classify(root, z0, plus0);
  // Real −0 ("dropped") is now printed accurately by ball-engine's signed pass (#216);
  // only sign-reading operations ("read") and complex-zero −0 ("z0_dropped") refuse.
  return st === "read" || st === "z0_dropped";
}

function classify(root: Node, z0: ReadonlySet<Node>, plus0: ReadonlySet<Node>): St {
  const memo = new Map<number, St>();
  const go = (node: Node): St => {
    const hit = memo.get(node.id);
    if (hit) return hit;
    let st: St;
    if (z0.has(node)) st = "z0";
    else if (plus0.has(node)) st = "plus0";
    else if (node.type !== "eml") st = "clean";
    else {
      const gates = treeGates(node);
      let matched: { name: string; x: Node; y?: Node } | null = null;
      for (const template of getTemplates()) {
        if (template.gates > gates) continue;
        const bound = matchTemplate(node, template.tree);
        if (bound) {
          matched = { name: template.name, x: bound.x, y: bound.y };
          break;
        }
      }
      if (!matched) {
        if (contains(node, z0)) st = "read";
        else {
          const sa = go(node.a);
          const sb = go(node.b);
          st = (sa === "clean" || sa === "plus0") && (sb === "clean" || sb === "plus0") ? "clean" : "read";
        }
      } else {
        const xs = go(matched.x);
        const ys = matched.y ? go(matched.y) : null;
        st = apply(matched.name, xs, ys, matched.x, matched.y ?? matched.x);
      }
    }
    memo.set(node.id, st);
    return st;
  };
  return go(root);
}

/**
 * A field on or next to an axis: finite and nonzero, with a part that is 0 (a real,
 * or a value whose real part is 0). Zero fields have their own analysis above.
 */
export function axisField(bound: Node): boolean {
  if (isUnverified(bound) || dependsOnUnverified(bound) || isComplexZero(bound)) return false;
  try {
    const report = evaluateReport(bound);
    if (report.unverified) return false;
    const { re, im } = report.value;
    if (!Number.isFinite(re) || !Number.isFinite(im)) {
      // A finite value whose float overflowed (10^400, exp(800)) says nothing about which part is 0, and a real
      // that large is on the axis: atanh(x) at x = 10^400 read 1 − x = −10^400 with the gates' +0 and printed −iπ/2.
      return provenInteger(bound) !== undefined || exactDecimalOf(bound) !== null || exactRationalOf(bound) !== null || factsOf(bound).infinity?.kind === "overflow";
    }
    const big = Math.max(Math.abs(re), Math.abs(im));
    // A float 0 that a cancellation left says nothing: i·((e^40 + 3) − (e^40 + ½)) is 2.5i.
    if (big === 0) return cancels(bound);
    // A part the float reads as 0, or as noise beside the other part, counts as on
    // the axis: refusing a value just off it is over-cautious, never wrong.
    return Math.min(Math.abs(re), Math.abs(im)) <= big * 1e-9;
  } catch {
    return false;
  }
}

/**
 * True when a sum or difference inside the field cancelled past what its float
 * holds, so neither the size nor the sign of that float can be read.
 */
export function cancels(field: Node): boolean {
  const sums = getTemplates().filter((t) => t.name === "add" || t.name === "sub");
  const size = (n: Node): number => {
    const { re, im } = evaluateReport(n).value;
    return Math.max(Math.abs(re), Math.abs(im));
  };
  const seen = new Set<number>();
  const stack: Node[] = [field];
  while (stack.length) {
    const n = stack.pop() as Node;
    if (seen.has(n.id)) continue;
    seen.add(n.id);
    // An exact rational has no cancellation to lose: 3 − 3 is the integer 0.
    if (n.type !== "eml" || exactRationalOf(n) !== null || provenInteger(n) !== undefined) continue;
    stack.push(n.a, n.b);
    let parts: [Node, Node] | null = null;
    const noted = subOperandsOf(n) ?? sumOperandsOf(n);
    if (noted) parts = [noted.left, noted.right];
    else {
      for (const template of sums) {
        const bound = matchTemplate(n, template.tree);
        if (!bound?.y) continue;
        parts = [bound.x, bound.y];
        break;
      }
    }
    if (!parts) continue;
    // The parts are not among the gates of every spelling.
    stack.push(parts[0], parts[1]);
    try {
      const big = Math.max(size(parts[0]), size(parts[1]));
      if (big > 0 && size(n) <= big * 1e-9) return true;
    } catch {
      return true;
    }
  }
  return false;
}

/** Fields typed on the imaginary axis with a −0 real part (x = −0 + 2·i). */
const negRealFields = new WeakSet<Node>();
export function markNegRealField(node: Node): void {
  negRealFields.add(node);
}
export function isNegRealField(node: Node): boolean {
  return negRealFields.has(node);
}

/** Words that read a branch cut of their operand: the principal ln inside each. */
const CUT_TEMPLATES = new Set(["sqrt", "ln", "pow", "artanh", "arcosh", "logBase"]);

/**
 * True when a loaded word reads a branch cut at a value it computed from a field
 * on an axis: a nonzero real, or a value whose real part is exactly 0. Such a
 * field has an exact zero part, and Annex G takes the bank of a later cut from
 * that zero's sign as each operation leaves it. Raw gates do not follow those
 * signs: asin(x) at x = 2 read 1.5708 − 1.3170i, where casin(2 + 0i) is
 * 1.5708 + 1.3170i, and asinh(x) at x = −5i read −2.2924 − 1.5708i for
 * 2.2924 − 1.5708i. A cut word reading the field itself is still the field's
 * own zero (sqrt(x) at x = −4 is 2i), so only a value computed from the field is
 * refused, and only where that value is on the cut (or too near it to tell). A
 * field in lowerBank (stamped Im −0) is refused on the cut even read directly. A raw
 * gate is exp(a) − ln(b), so its b counts as a cut too.
 */
export function wordReadsAxisCut(
  root: Node,
  axis: ReadonlySet<Node>,
  lowerBank: ReadonlySet<Node> = new Set(),
  blind: ReadonlySet<Node> = new Set(),
  hidden: { value: boolean } = { value: false },
): boolean {
  if (axis.size === 0) return false;
  const memo = new Map<number, boolean>();
  let reads = false;
  const cutRead = (arg: Node, dep: boolean, cut: (re: number) => boolean, direct = true): void => {
    // A field typed with Im −0 (x = −3 − 0i) is on the lower bank, which no gate takes.
    // artanh and arcosh read their own cut inside the formula (1 − x, x − 1), so
    // the field itself is not exempt there: atanh(x) at x = 3 took −iπ/2.
    if (!dep || (direct && axis.has(arg) && !lowerBank.has(arg)) || reads) return;
    // A value computed from a field whose float cancelled has no float to read.
    if (holds(arg, blind)) {
      reads = true;
      return;
    }
    try {
      const report = evaluateReport(arg);
      const { re, im } = report.value;
      // On the cut, or too close to it for the float to say which side: a zero
      // imaginary part there takes its sign from the gates.
      // A real ±∞ (an inner ln(0) or exp overflow) is read by its sign: ln(+∞) is off
      // every cut, ln(−∞) is on it. NaN, or an infinite imaginary part with a zero
      // real one, cannot say which side it is on.
      if (report.unverified || Number.isNaN(re) || Number.isNaN(im)) reads = true;
      else if (!Number.isFinite(im)) reads = !Number.isFinite(re) || re === 0;
      else if (Math.abs(im) <= Math.abs(re) * 1e-9 && cut(re)) reads = true;
    } catch {
      reads = true;
    }
  };
  const negative = (re: number): boolean => re < 0;
  /** On the imaginary axis at or past ±i, below the real axis or with a −0 real part: the gates take the other bank. */
  const imaginaryRead = (arg: Node): void => {
    if (reads || holds(arg, blind)) {
      reads = true;
      return;
    }
    try {
      const report = evaluateReport(arg);
      const { re, im } = report.value;
      if (report.unverified || Number.isNaN(re) || Number.isNaN(im)) reads = true;
      else if (Math.abs(re) <= Math.abs(im) * 1e-9) {
        // ±i is a pole (arctan(±i) = ±∞i), not the cut. The cut is strictly past ±i.
        // A −0 real part read on the field itself is the side the gates take.
        if (im < -1.000000001) reads = !negRealFields.has(arg);
        else if (im > 1.000000001) reads = [...axis].some((f) => negRealFields.has(f));
      }
    } catch {
      reads = true;
    }
  };
  // A matched word can bind its x to a constant equal to the field (atanh(x·1) at x = 2
  // binds 2), so artanh, arcosh and arctan ask whether the field is in the whole word.
  const held = new Map<ReadonlySet<Node>, Map<number, boolean>>();
  const holds = (node: Node, set: ReadonlySet<Node>): boolean => {
    if (set.size === 0) return false;
    let memoOf = held.get(set);
    if (!memoOf) held.set(set, (memoOf = new Map()));
    const known = memoOf.get(node.id);
    if (known !== undefined) return known;
    const found = set.has(node) || (node.type === "eml" && (holds(node.a, set) || holds(node.b, set)));
    memoOf.set(node.id, found);
    return found;
  };
  const holdsField = (node: Node): boolean => holds(node, axis);
  const reached = new Set<Node>();
  const go = (node: Node): boolean => {
    const hit = memo.get(node.id);
    if (hit !== undefined) return hit;
    let dep = false;
    if (axis.has(node)) {
      dep = true;
      reached.add(node);
    }
    else if (node.type === "eml") {
      const gates = treeGates(node);
      let matched: { name: string; x: Node; y?: Node } | null = null;
      for (const template of getTemplates()) {
        if (template.gates > gates) continue;
        const bound = matchTemplate(node, template.tree);
        if (bound) {
          matched = { name: template.name, x: bound.x, y: bound.y };
          break;
        }
      }
      if (!matched) {
        const da = go(node.a);
        const db = go(node.b);
        cutRead(node.b, db, negative);
        dep = da || db;
      } else {
        const dx = go(matched.x);
        const dy = matched.y ? go(matched.y) : false;
        // arctan and arsinh past ±i take their bank from the real zero, which gates drop.
        if (matched.name === "arctan" && holdsField(node)) imaginaryRead(matched.x);
        if (CUT_TEMPLATES.has(matched.name)) {
          const cut = matched.name === "artanh" ? (re: number) => Math.abs(re) >= 1 : matched.name === "arcosh" ? (re: number) => re < 1 : negative;
          const own = matched.name === "artanh" || matched.name === "arcosh";
          cutRead(matched.x, own ? holdsField(node) : dx, cut, !own);
          if (matched.name === "logBase" && matched.y) cutRead(matched.y, dy, negative);
        }
        dep = dx || dy;
      }
    }
    memo.set(node.id, dep);
    return dep;
  };
  go(root);
  // A field the word holds but the walk never met is a node inside a matched shape: the word
  // has a constant equal to the field (the 2 in asin(x*1) at x = 2), and which one a template
  // took as its operand is a matter of how the shape was split.
  for (const f of axis) if (!reached.has(f) && holds(root, new Set([f]))) hidden.value = true;
  return reads;
}

/**
 * True only for a +0+0i complex zero (i·0, 0·i, (i·0)^1, (i·0)/1).
 * 0/i (+0−0i), 0·(−i) (+0−0i), 0−0·i (+0−0i), and −(i·0) are NOT this.
 */
export function complexZeroIsPlus(node: Node): boolean {
  if (!isComplexZero(node) || isNegImagComplexZero(node) || isUnverified(node) || dependsOnUnverified(node)) return false;
  try {
    const report = evaluateReport(node);
    if (report.unverified) return false;
    return Object.is(report.value.re, 0) && Object.is(report.value.im, 0);
  } catch {
    return false;
  }
}

/** A certified real +0 field. −0 and i·0 are not this. */
export function realPlusZero(node: Node): boolean {
  if (isComplexZero(node) || isUnverified(node) || dependsOnUnverified(node)) return false;
  if (node.type === "input") return Object.is(node.value.re, 0) && Object.is(node.value.im, 0);
  return provenInteger(node) === BigInt(0);
}

/**
 * The integer 0 program is one shared node, and constants such as −1 and π use it
 * too. Splicing that same node in for a field makes the sign analysis treat those
 * constants as the field. A private +0 leaf is the same value and a different node.
 */
export function privateZero(bound: Node, cache: Map<Node, Node>): Node {
  const hit = cache.get(bound);
  if (hit) return hit;
  let leaf = bound;
  if (isComplexZero(bound)) {
    if (complexZeroIsPlus(bound)) {
      privateZeroId += 1;
      leaf = markComplexZero(input({ re: 0, im: 0 }, `z0#${privateZeroId}`));
    }
  } else if (realPlusZero(bound) && bound.type !== "input") {
    privateZeroId += 1;
    leaf = input({ re: 0, im: 0 }, `+0#${privateZeroId}`);
  }
  if (leaf !== bound) cache.set(bound, leaf);
  return leaf;
}

/**
 * A quotient word over an infinity other than +∞, with a finite numerator: the
 * quotient is a zero whose sign comes from the infinity's angle, and the word
 * prints +0 (exp(ln a − ln b) at ln(−∞) = ∞ ± iπ). Loaded 1/ln(x) at x = 0 read 0
 * where the value is −0; library tDivBuild refuses the same quotient when typed.
 */
/**
 * ln, sqrt, and the other cuts of −∞ − 0i take the lower bank. The field's
 * imaginary −0 is not a finite axis stamp, and the gates drop it, so a loaded
 * ln(x) at that field printed the upper bank. Refuse the word when a cut reads
 * a value built from such a field and that value sits on the cut.
 */
export function wordReadsInfiniteLowerBank(root: Node, fields: readonly Node[]): boolean {
  const banks = fields.filter((field) => {
    try {
      const report = evaluateReport(field);
      return !report.unverified && !Number.isFinite(report.value.re) && Object.is(report.value.im, -0);
    } catch {
      return false;
    }
  });
  if (banks.length === 0) return false;
  const holdsBank = (node: Node): boolean => {
    const seen = new Set<number>();
    const stack: Node[] = [node];
    while (stack.length) {
      const n = stack.pop() as Node;
      if (seen.has(n.id)) continue;
      seen.add(n.id);
      if (banks.includes(n)) return true;
      if (n.type === "eml") stack.push(n.a, n.b);
    }
    return false;
  };
  const onCut = (arg: Node, cut: (re: number) => boolean): boolean => {
    if (!holdsBank(arg)) return false;
    try {
      const report = evaluateReport(arg);
      const { re, im } = report.value;
      if (report.unverified || Number.isNaN(re) || Number.isNaN(im)) return true;
      if (!Number.isFinite(re) && (im === 0 || Object.is(im, -0))) return cut(re);
      return Number.isFinite(re) && Math.abs(im) <= Math.abs(re) * 1e-9 && cut(re);
    } catch {
      return true;
    }
  };
  const seen = new Set<number>();
  const stack: Node[] = [root];
  const templates = getTemplates().filter((t) => CUT_TEMPLATES.has(t.name));
  while (stack.length) {
    const n = stack.pop() as Node;
    if (seen.has(n.id)) continue;
    seen.add(n.id);
    if (n.type !== "eml") continue;
    for (const template of templates) {
      const bound = matchTemplate(n, template.tree);
      if (!bound) continue;
      const cut = template.name === "artanh" ? (re: number) => Math.abs(re) >= 1 : template.name === "arcosh" ? (re: number) => re < 1 : (re: number) => re < 0;
      if (onCut(bound.x, cut)) return true;
      if (template.name === "logBase" && bound.y && onCut(bound.y, (re) => re < 0)) return true;
    }
    stack.push(n.a, n.b);
  }
  return false;
}

export function wordDividesByInfinity(root: Node): boolean {
  const free = new Map<number, boolean>();
  const hasFree = (n: Node): boolean => {
    const hit = free.get(n.id);
    if (hit !== undefined) return hit;
    const v = n.type === "var" ? true : n.type === "eml" ? hasFree(n.a) || hasFree(n.b) : false;
    free.set(n.id, v);
    return v;
  };
  const seen = new Set<number>();
  const stack: Node[] = [root];
  const finite = (n: Node): boolean | null => {
    try {
      const { re, im } = evaluateReport(n).value;
      if (Number.isNaN(re) || Number.isNaN(im)) return null;
      return Number.isFinite(re) && Number.isFinite(im);
    } catch {
      return null;
    }
  };
  const templates = getTemplates().filter((t) => t.name === "div" || t.name === "inv");
  while (stack.length) {
    const n = stack.pop() as Node;
    if (seen.has(n.id)) continue;
    seen.add(n.id);
    if (n.type !== "eml") continue;
    for (const template of templates) {
      const bound = matchTemplate(n, template.tree);
      if (!bound) continue;
      const den = template.name === "div" ? bound.y : bound.x;
      const num = template.name === "div" ? bound.x : null;
      // A part that still holds a variable has no value to read.
      if (!den || hasFree(den) || (num && hasFree(num)) || finite(den) !== false || (num && finite(num) !== true)) continue;
      const { re, im } = evaluateReport(den).value;
      if (!(re === Number.POSITIVE_INFINITY && im === 0)) return true;
    }
    stack.push(n.a, n.b);
  }
  return false;
}
