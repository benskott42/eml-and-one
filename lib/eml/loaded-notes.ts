import { APP_SUB_WORD, APP_WORDS } from "./export";
import { noteBuiltSub, noteBuiltSum, noteInvMeaning, type InvFn } from "./facts";
import { input, ONE, type Node } from "./node";

/**
 * A loaded program word is raw gates. After the field circuits are substituted,
 * this walk records the same sum, difference, and inverse-function notes a typed
 * builder would have left, but only where the gates are exactly a known program.
 * The ball engine then adds an infinite operand componentwise and reads an
 * inverse from its argument, instead of walking rotation gates that drop a
 * direction. A circuit that matches no known program gets no note.
 */

type Tok = { k: "1" } | { k: "x" } | { k: "y" } | { k: "E"; a: Tok; b: Tok };
type Template = { name: string; gates: number; tree: Tok };

let two: Node | null = null;
const twoNode = (): Node => (two ??= input({ re: 2, im: 0 }, "loaded-note:2"));

const INV_OF: Readonly<Record<string, InvFn>> = {
  arcsin: "asin",
  arccos: "acos",
  arctan: "atan",
  artanh: "atanh",
  arcosh: "acosh",
};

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

let templates: Template[] | null = null;
function getTemplates(): Template[] {
  if (templates) return templates;
  templates = [...Object.entries(APP_WORDS), ["sub", { word: APP_SUB_WORD }] as const]
    .flatMap(([name, { word }]) => {
      const tree = parseWord(word);
      if (!tree) return [];
      return [{ name, gates: word.split("E").length - 1, tree }];
    })
    .sort((a, b) => b.gates - a.gates);
  return templates;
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

const WORD_IPI = "111111E1EEEE11E1E1EEE";
const WORD_IPI_STRICT = "111111E1E1EEE1EE11E1EEE";
const WORD_DIV = "111yEE1EE1xE1EE1E";
const WORD_MUL = "1111xEE1EEyE1EE1E";
const WORD_NAIVE_SUB = "11xE1EEy1EE";

function wordEquals(n: Node, word: string): boolean {
  const tree = parseWord(word);
  if (!tree) return false;
  const go = (u: Tok, m: Node): boolean => {
    if (u.k === "1") return m.type === "one";
    if (u.k !== "E" || m.type !== "eml") return false;
    return go(u.a, m.a) && go(u.b, m.b);
  };
  return go(tree, n);
}

function isIpiNode(n: Node): boolean {
  return wordEquals(n, WORD_IPI) || wordEquals(n, WORD_IPI_STRICT);
}

const emlOf = (n: Node | undefined): { a: Node; b: Node } | null => (n && n.type === "eml" ? { a: n.a, b: n.b } : null);
const isOne = (n: Node | undefined): boolean => !!n && n.type === "one";
const expOf = (n: Node | undefined): Node | null => {
  const e = emlOf(n);
  return e && isOne(e.b) ? e.a : null;
};
const lnOf = (n: Node | undefined): Node | null => {
  const e = emlOf(n);
  if (!e || !isOne(e.a)) return null;
  const inner = emlOf(expOf(e.b) ?? undefined);
  return inner && isOne(inner.a) ? inner.b : null;
};
const divOf = (n: Node | undefined): [Node, Node] | null => {
  const g = emlOf(expOf(n) ?? undefined);
  if (!g) return null;
  const lb = emlOf(lnOf(g.a) ?? undefined);
  const ea = emlOf(expOf(g.b) ?? undefined);
  return lb && isOne(lb.a) && ea && isOne(ea.a) ? [ea.b, lb.b] : null;
};

function matchOpWord(n: Node, word: string): { x: Node; y?: Node } | null {
  const tree = parseWord(word);
  return tree ? matchTemplate(n, tree) : null;
}

/** Unscaled rotSub, a − b. Same shape the ball engine reads as a rotation. */
function plainSubOf(n: Node): { a: Node; b: Node } | null {
  const d = divOf(n);
  if (!d || !isIpiNode(d[1])) return null;
  const s = emlOf(d[0]);
  if (!s) return null;
  const body = emlOf(s.a);
  if (!body || !isOne(body.a)) return null;
  const inner = emlOf(expOf(body.b) ?? undefined);
  if (!inner) return null;
  const t1 = emlOf(inner.b);
  if (!t1) return null;
  const b = expOf(t1.b);
  if (!b || b === n || t1.a === n) return null;
  const x = lnOf(t1.a);
  if (x && x !== n) return { a: x, b };
  return { a: t1.a, b };
}

function rawSubOperands(n: Node): { a: Node; b: Node } | null {
  const naive = matchOpWord(n, WORD_NAIVE_SUB);
  if (naive?.y && naive.x !== n && naive.y !== n) return { a: naive.x, b: naive.y };
  const e = emlOf(n);
  if (!e) return null;
  const b = expOf(e.b);
  if (!b || b === n) return null;
  const peeled = emlOf(e.a);
  if (!peeled) return null;
  // exp(H) − v after subOfExp drops ln(exp(H)): the minuend is the exp node.
  const a = e.a;
  if (a === n) return null;
  return { a: isOne(e.b) ? a : (lnOf(e.a) ?? a), b };
}

/**
 * rotSub(a, b) = raw(c·raw(a, b), c·raw(b, b)) / c. Loaded x+1, x+π and x+i
 * are this circuit: each is x minus the negated constant.
 */
function ipiRotSubShape(n: Node): { a: Node; b: Node } | null {
  const m = matchOpWord(n, WORD_DIV);
  if (!m?.y || !isIpiNode(m.y) || m.x === n) return null;
  const outer = rawSubOperands(m.x);
  if (!outer || outer.a === n || outer.b === n) return null;
  const p1 = matchOpWord(outer.a, WORD_MUL);
  const p2 = matchOpWord(outer.b, WORD_MUL);
  if (!p1?.y || !p2?.y || p1.x !== m.y || p2.x !== m.y) return null;
  const left = rawSubOperands(p1.y);
  const right = rawSubOperands(p2.y);
  if (!left || !right || left.a === n || left.b === n) return null;
  if (left.b !== right.a || right.a !== right.b) return null;
  return { a: left.a, b: left.b };
}

/** k · rot(a/k, b/k), lowering's scaled subtraction. */
function scaledSubOf(n: Node): { a: Node; b: Node } | null {
  const scale = matchOpWord(n, WORD_MUL);
  if (!scale?.y) return null;
  const inner = plainSubOf(scale.y);
  if (!inner) return null;
  const a = matchOpWord(inner.a, WORD_DIV);
  const b = matchOpWord(inner.b, WORD_DIV);
  if (!a?.y || !b?.y || a.y !== scale.x || b.y !== scale.x) return null;
  if (a.x === n || b.x === n) return null;
  return { a: a.x, b: b.x };
}

function noteMatched(node: Node, name: string, bound: { x: Node; y?: Node }): boolean {
  if (name === "add" && bound.y && bound.x !== node && bound.y !== node) {
    noteBuiltSum(node, bound.x, bound.y);
    return true;
  }
  if (name === "addOne" && bound.x !== node) {
    noteBuiltSum(node, bound.x, ONE);
    return true;
  }
  if ((name === "sub" || name === "subOne") && bound.x !== node) {
    const right = name === "subOne" ? ONE : bound.y;
    if (right && right !== node) {
      noteBuiltSub(node, bound.x, right);
      return true;
    }
  }
  if (name === "subTwo" && bound.x !== node) {
    noteBuiltSub(node, bound.x, twoNode());
    return true;
  }
  const inv = INV_OF[name];
  if (inv && bound.x !== node) {
    noteInvMeaning(node, inv, bound.x);
    return true;
  }
  return false;
}

/** Record sound sum, difference, and inverse notes on a substituted loaded word. */
export function noteLoadedWordNotes(root: Node): void {
  const seen = new Set<number>();
  const stack: Node[] = [root];
  const list = getTemplates();
  while (stack.length) {
    const node = stack.pop();
    if (!node || seen.has(node.id)) continue;
    seen.add(node.id);
    if (node.type !== "eml") continue;
    stack.push(node.a, node.b);
    const gates = treeGates(node);
    let noted = false;
    for (const template of list) {
      if (template.gates > gates) continue;
      const bound = matchTemplate(node, template.tree);
      if (!bound) continue;
      noted = noteMatched(node, template.name, bound);
      break;
    }
    if (noted) continue;
    const rot = ipiRotSubShape(node) ?? plainSubOf(node) ?? scaledSubOf(node);
    if (rot && rot.a !== node && rot.b !== node) noteBuiltSub(node, rot.a, rot.b);
  }
}
