import { exactRationalOf, provenInteger } from "./facts";
import type { Node } from "./node";
import { SHORT_PROGRAMS } from "./programs";
import { cyrb53 } from "./hash";
import { showIntLabel } from "./int-label";

/**
 * A readable formula for a circuit: the words the compiler builds from (exp, ln, ×, /, √,
 * powers, the raw and rotated subtractions, the scaled rotation behind x − y and x + y) and
 * the stored constants, recognized by shape. The inspector shows it for any circuit, so one
 * of thousands of presses still reads as, for sin x, (exp(i × x) − exp(−1 × (i × x))) / (2 × i).
 * Each recognized word is one the Lean files prove (formal/lean/Eml/App*.lean).
 */

type Op = (n: Node) => string | null;

const NAMES: Record<string, string> = {
  "-1": "−1",
  "-2": "−2",
  "-3": "−3",
  ipi: "iπ",
  "ipi-strict": "iπ",
  "-ipi": "−iπ",
  "-ipi-strict": "−iπ",
  "2ipi": "2πi",
  "-2ipi": "−2πi",
  pi: "π",
  sqrt2: "√2",
  ln2: "ln 2",
  "-ln2": "−ln 2",
  "-inf": "−∞",
  "e^2": "e²",
  "1/e": "1/e",
  "1/e-strict": "1/e",
  "-e": "−e",
  "-e-strict": "−e",
};

function constantName(id: string): string {
  if (NAMES[id]) return NAMES[id];
  return id.replace(/-strict$|-alt$/, "").replace(/^-/, "−");
}

/** Structural hash of a circuit, shared nodes counted once. */
function hasher() {
  const memo = new Map<Node, string>();
  const hash = (n: Node): string => {
    const hit = memo.get(n);
    if (hit !== undefined) return hit;
    let out: string;
    if (n.type === "one") out = "1";
    else if (n.type === "var") out = `v:${(n as { name: string }).name}`;
    else if (n.type === "eml" && n.a && n.b) {
      const text = `(${hash(n.a)},${hash(n.b)})`;
      // Keep keys short: a 53-bit string hash once the text grows.
      out = text.length > 40 ? cyrb53(text) : text;
    } else out = `?${n.id}`;
    memo.set(n, out);
    return out;
  };
  return hash;
}

/** Hashes of the closed stored words, keyed to their display names. */
let storedByHash: Map<string, string> | null = null;
function storedWords(hash: (n: Node) => string, build: (word: string) => Node): Map<string, string> {
  if (storedByHash) return storedByHash;
  const table = new Map<string, string>();
  const ids = Object.keys(SHORT_PROGRAMS).sort((a, b) => (SHORT_PROGRAMS[a]?.length ?? 0) - (SHORT_PROGRAMS[b]?.length ?? 0));
  for (const id of ids) {
    const word = SHORT_PROGRAMS[id];
    if (!word || /[xyz]/.test(word)) continue;
    const key = hash(build(word));
    if (!table.has(key)) table.set(key, constantName(id));
  }
  storedByHash = table;
  return table;
}

const isOne = (n: Node | undefined): boolean => !!n && n.type === "one";
const eml = (n: Node | undefined): { a: Node; b: Node } | null => (n && n.type === "eml" && n.a && n.b ? { a: n.a, b: n.b } : null);
/** exp a = eml(a, 1). */
const expArg = (n: Node | undefined): Node | null => {
  const e = eml(n);
  return e && isOne(e.b) ? e.a : null;
};
/** ln u = eml(1, eml(eml(1, u), 1)). */
const lnArg = (n: Node | undefined): Node | null => {
  const e = eml(n);
  if (!e || !isOne(e.a)) return null;
  const inner = eml(expArg(e.b) ?? undefined);
  return inner && isOne(inner.a) ? inner.b : null;
};
/** a, b of mul(a, b) = exp(eml(1, exp(eml(ln(eml(1, a)), b)))). */
const mulArgs = (n: Node | undefined): [Node, Node] | null => {
  const g = eml(expArg(n) ?? undefined);
  if (!g || !isOne(g.a)) return null;
  const h = eml(expArg(g.b) ?? undefined);
  const la = h ? eml(lnArg(h.a) ?? undefined) : null;
  return h && la && isOne(la.a) ? [la.b, h.b] : null;
};
/** a, b of div(a, b) = exp(eml(ln(eml(1, b)), exp(eml(1, a)))). */
const divArgs = (n: Node | undefined): [Node, Node] | null => {
  const g = eml(expArg(n) ?? undefined);
  if (!g) return null;
  const lb = eml(lnArg(g.a) ?? undefined);
  const ea = eml(expArg(g.b) ?? undefined);
  return lb && isOne(lb.a) && ea && isOne(ea.a) ? [ea.b, lb.b] : null;
};
/** x, k of the divide body eml(ln(eml(1, k)), exp(eml(1, x))). */
const divBodyArgs = (n: Node | undefined): [Node, Node] | null => {
  const g = eml(n);
  if (!g) return null;
  const lb = eml(lnArg(g.a) ?? undefined);
  const ea = eml(expArg(g.b) ?? undefined);
  return lb && isOne(lb.a) && ea && isOne(ea.a) ? [ea.b, lb.b] : null;
};

export type StructureOptions = { maxLength?: number; build: (word: string) => Node };

/** A readable formula for `root`, or null if it is a bare leaf. */
export function describeStructure(root: Node, options: StructureOptions): string | null {
  if (root.type !== "eml") return null;
  const hash = hasher();
  const stored = storedWords(hash, options.build);
  const ipiHashes = new Set<string>();
  for (const id of ["ipi", "ipi-strict"]) {
    const word = SHORT_PROGRAMS[id];
    if (word) ipiHashes.add(hash(options.build(word)));
  }
  const isIpi = (n: Node) => ipiHashes.has(hash(n));
  const memo = new Map<Node, string>();
  const maxLength = options.maxLength ?? 2400;

  /** Whether the bracket opened at `open` closes at the last character. */
  const closesAtEnd = (text: string, open: number) => {
    let depth = 0;
    for (let i = open; i < text.length; i += 1) {
      if (text[i] === "(") depth += 1;
      else if (text[i] === ")") {
        depth -= 1;
        if (depth === 0) return i === text.length - 1;
      }
    }
    return false;
  };
  /** An atom, a bracketed group or one call needs no brackets as an operand. */
  const wrap = (text: string) => {
    if (!/\s/.test(text)) return text;
    const call = /^[\w√]*\(/.exec(text);
    return call && closesAtEnd(text, call[0].length - 1) ? text : `(${text})`;
  };

  /** The scaled rotation k · rotSub(x/k, yb/k): returns [x, yb]. */
  const scaledRotation: (n: Node) => [Node, Node] | null = (n) => {
    const outer = mulArgs(n);
    if (!outer) return null;
    const [k, rest] = outer;
    const d = divArgs(rest);
    if (!d || !isIpi(d[1])) return null;
    const s = eml(d[0]);
    if (!s) return null;
    const m2 = expArg(s.b);
    // s = eml(mulBody(c, T1), exp(mul(c, T2))); T1 = eml(divBody(x, k), exp(b1)); b1 = div(yb, k).
    const body = eml(s.a);
    if (!body || !isOne(body.a) || !m2) return null;
    const inner = eml(expArg(body.b) ?? undefined);
    if (!inner) return null;
    const t1 = eml(inner.b);
    if (!t1) return null;
    const x = divBodyArgs(t1.a);
    const b1 = divArgs(expArg(t1.b) ?? undefined);
    if (!x || !b1 || hash(x[1]) !== hash(k) || hash(b1[1]) !== hash(k)) return null;
    return [x[0], b1[0]];
  };

  /** The unscaled rotation (c·(x − b) − c·(b − b)) / c: returns [left, b] with left = x or exp H. */
  const plainRotation: (n: Node) => [string, Node] | null = (n) => {
    const d = divArgs(n);
    if (!d || !isIpi(d[1])) return null;
    const s = eml(d[0]);
    if (!s) return null;
    const body = eml(s.a);
    if (!body || !isOne(body.a)) return null;
    const inner = eml(expArg(body.b) ?? undefined);
    if (!inner) return null;
    const t1 = eml(inner.b);
    if (!t1) return null;
    const b = expArg(t1.b);
    if (!b) return null;
    const x = lnArg(t1.a);
    return [x ? show(x) : `exp(${show(t1.a)})`, b];
  };

  const recognizers: Op[] = [
    (n) => {
      const r = scaledRotation(n);
      if (!r) return null;
      const [x, yb] = r;
      const neg = mulArgs(yb);
      if (neg && stored.get(hash(neg[0])) === "−1") return `${wrap(show(x))} + ${wrap(show(neg[1]))}`;
      return `${wrap(show(x))} − ${wrap(show(yb))}`;
    },
    (n) => {
      const r = plainRotation(n);
      return r ? `${wrap(r[0])} − ${wrap(show(r[1]))}` : null;
    },
    (n) => {
      // √w = exp(w ↦ div(ln w, 2)); w^y = exp(mul(y, ln w)).
      const inner = expArg(n);
      if (!inner) return null;
      const d = divArgs(inner);
      if (d && stored.get(hash(d[1])) === "2") {
        const w = lnArg(d[0]);
        if (w) return `√${wrap(show(w))}`;
      }
      const m = mulArgs(inner);
      if (m) {
        const w = lnArg(m[1]);
        if (w) return `${wrap(show(w))}^${wrap(show(m[0]))}`;
      }
      return null;
    },
    (n) => {
      const m = mulArgs(n);
      return m ? `${wrap(show(m[0]))} × ${wrap(show(m[1]))}` : null;
    },
    (n) => {
      const d = divArgs(n);
      return d ? `${wrap(show(d[0]))} / ${wrap(show(d[1]))}` : null;
    },
    (n) => {
      const u = lnArg(n);
      return u ? `ln(${show(u)})` : null;
    },
    (n) => {
      const a = expArg(n);
      return a ? `exp(${show(a)})` : null;
    },
    (n) => {
      // eml(ln a, exp b) is the raw a − b; eml(H, exp b) is exp(H) − b.
      const e = eml(n);
      if (!e) return null;
      const b = expArg(e.b);
      if (!b) return null;
      const a = lnArg(e.a);
      if (a) return `${wrap(show(a))} ⊖ ${wrap(show(b))}`;
      // exp(−∞) − b is the compiler's −b (its −i is eml(−∞, exp i)).
      return stored.get(hash(e.a)) === "−∞" ? `−${wrap(show(b))}` : `exp(${show(e.a)}) − ${wrap(show(b))}`;
    },
  ];

  function show(n: Node): string {
    const hit = memo.get(n);
    if (hit !== undefined) return hit;
    let out: string | null = null;
    if (n.type === "one") out = "1";
    else if (n.type === "var") out = (n as { name: string }).name;
    else if (n.type === "input") out = showIntLabel(n.label) || "input";
    else {
      const name = stored.get(hash(n));
      if (name) out = name;
      if (!out) {
        const int = provenInteger(n);
        if (int !== undefined && (int < BigInt(0) ? -int : int) < BigInt(10) ** BigInt(15)) out = int < BigInt(0) ? `−${-int}` : String(int);
      }
      if (!out) {
        const q = exactRationalOf(n);
        if (q && q.d !== BigInt(1) && q.n.toString().length + q.d.toString().length < 24) out = `${q.n < BigInt(0) ? "−" : ""}${q.n < BigInt(0) ? -q.n : q.n}/${q.d}`;
      }
      for (const recognize of recognizers) {
        if (out) break;
        out = recognize(n);
      }
      if (!out) {
        const e = eml(n);
        out = e ? `eml(${show(e.a)}, ${show(e.b)})` : `⟨${n.type}⟩`;
      }
    }
    if (out.length > maxLength) out = `${out.slice(0, maxLength)}…`;
    memo.set(n, out);
    return out;
  }

  return show(root);
}
