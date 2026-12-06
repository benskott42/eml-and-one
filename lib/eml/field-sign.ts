import { APP_WORDS } from "./export";
import { dependsOnUnverified, isComplexZero, isUnverified, markComplexZero, provenInteger } from "./facts";
import { evaluateReport, input, type Node } from "./node";

let privateZeroId = 0;

/**
 * A loaded word is raw gates. Gates drop the sign of a real zero, and they have
 * no note for a complex zero (i·0). Exact mode used to refuse the whole word
 * whenever a field was that complex zero. It now refuses only where the result
 * would read the sign, or where the gates would certify +0 for a real −0.
 *
 * Annex G (n1570 G.5) is the value when a route certifies. A certified +0 where
 * that table says −0 is a wrong answer, so those words are refused. Building the
 * −0 leaf is the typed builders' job.
 */

type St = "clean" | "plus0" | "z0" | "value" | "dropped" | "read";

type Tok = { k: "1" } | { k: "x" } | { k: "y" } | { k: "E"; a: Tok; b: Tok };

type Template = { name: string; gates: number; tree: Tok };

const SCALE = new Set(["mulTwo", "twoMul", "divTwo"]);
/** Even at 0, or exp(0) = 1. The sign of the zero is not in the value. */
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

const templates: Template[] = Object.entries(APP_WORDS)
  .flatMap(([name, { word }]) => {
    const tree = parseWord(word);
    if (!tree) return [];
    return [{ name, gates: word.split("E").length - 1, tree }];
  })
  .sort((a, b) => b.gates - a.gates);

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
  if (a === "read" || b === "read" || a === "dropped" || b === "dropped") return "read";
  const one = (left: St, right: St, other: Node): St | null => {
    if (left === "z0") {
      if (right === "z0" || right === "plus0") return "z0";
      if ((right === "clean" || right === "value") && realSign(other) === 1) return "z0";
      return "read";
    }
    if (left === "plus0") {
      if (right === "z0") return "z0";
      if (right === "plus0") return "plus0";
      const sign = right === "clean" || right === "value" ? realSign(other) : null;
      if (sign === 1) return "plus0";
      if (sign === -1) return "dropped";
      // Not a real sign drop. 0/i is a different certificate (W14); the gates keep it.
      return "value";
    }
    return null;
  };
  return one(a, b, bn) ?? one(b, a, an) ?? (a === "value" || b === "value" ? "value" : "clean");
}

function divSt(num: St, den: St, numN: Node, denN: Node): St {
  if (num === "read" || den === "read" || num === "dropped" || den === "dropped") return "read";
  if (den === "z0") return "read";
  if (num === "z0") return (den === "clean" || den === "value") && realSign(denN) === 1 ? "z0" : "read";
  if (den === "plus0") {
    if (num === "plus0") return "read";
    return (num === "clean" || num === "value") && realSign(numN) !== null ? "value" : "read";
  }
  if (num === "plus0") {
    const sign = den === "clean" || den === "value" ? realSign(denN) : null;
    if (sign === 1) return "plus0";
    if (sign === -1) return "dropped";
    // A non-real denominator is not the real −0 case. Leave the gates.
    return "value";
  }
  if (num === "value" || den === "value") return "value";
  return "clean";
}

function scaleSt(arg: St): St {
  if (arg === "read") return "read";
  return arg;
}

function powSt(base: St, expn: St, baseN: Node): St {
  if (base === "read" || expn === "read" || base === "z0" || base === "dropped") return "read";
  if (expn === "z0" || expn === "plus0" || expn === "dropped") {
    if (base === "plus0") return "read";
    return (base === "clean" || base === "value") && realSign(baseN) === 1 ? "value" : "read";
  }
  // (+0)^y keeps a positive sign. (−0)^y is a −0 field, refused before this.
  if (base === "plus0") return "value";
  if (base === "value" || expn === "value") return "value";
  return "clean";
}

function holeSt(holes: St[]): St {
  if (holes.some((s) => s === "read" || s === "z0" || s === "dropped")) return "read";
  if (holes.some((s) => s === "value" || s === "plus0")) return "value";
  return "clean";
}

function apply(name: string, x: St, y: St | null, xn: Node, yn: Node | null): St {
  if (name === "mul") return y === null || !yn ? "read" : mulSt(x, y, xn, yn);
  if (name === "div") return y === null || !yn ? "read" : divSt(x, y, xn, yn);
  if (SCALE.has(name)) return scaleSt(x);
  if (name === "pow") return y === null || !yn ? "read" : powSt(x, y, xn);
  if (name === "neg") {
    if (x === "plus0") return "dropped";
    if (x === "z0" || x === "dropped" || x === "read") return "read";
    return x === "value" ? "value" : "clean";
  }
  if (name === "inv") {
    if (x === "plus0") return "value";
    if (x === "z0" || x === "dropped" || x === "read") return "read";
    return x === "value" ? "value" : "clean";
  }
  if (ZERO_VALUE.has(name)) {
    if (x === "read") return "read";
    if (x === "z0" || x === "plus0" || x === "dropped" || x === "value") return "value";
    return "clean";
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

/**
 * True when this substituted word must not certify: it reads a complex zero's
 * sign, or the gates would print +0 where real arithmetic says −0.
 * A complex zero whose own sign is not +0 is refused whole, same as before.
 */
export function wordReadsZeroSign(root: Node, z0: ReadonlySet<Node>, plus0: ReadonlySet<Node>): boolean {
  for (const node of z0) if (!complexZeroIsPlus(node)) return true;
  if (z0.size === 0 && plus0.size === 0) return false;
  const st = classify(root, z0, plus0);
  return st === "read" || st === "dropped";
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
      for (const template of templates) {
        if (template.gates > gates) continue;
        const bound = matchTemplate(node, template.tree);
        if (bound) {
          matched = { name: template.name, x: bound.x, y: bound.y };
          break;
        }
      }
      if (!matched) st = contains(node, z0) ? "read" : plus0.size > 0 && contains(node, plus0) ? "plus0" : "clean";
      else {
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

/** i·(+0) is the +0 leaf. −(i·0) is not: its float is −0, and products of it disagree by order. */
export function complexZeroIsPlus(node: Node): boolean {
  if (!isComplexZero(node) || isUnverified(node) || dependsOnUnverified(node)) return false;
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
