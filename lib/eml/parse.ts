import {
  type C,
  c,
  cadd,
  ccos,
  cdiv,
  cexp,
  clogPrincipal,
  cmul,
  cneg,
  cpow,
  csin,
  cacos,
  cacosh,
  casin,
  casinh,
  catan,
  catanh,
  ccosh,
  csinh,
  cavg,
  csub,
  ctan,
  ctanh,
  chypot,
} from "./complex";
import {
  builtHugeAngle,
  tAvg,
  tAbsReal,
  tMaxReal,
  tMinReal,
  constantWord,
  tDiv,
  tE,
  tHypot,
  tI,
  tLn,
  tLogBase,
  tMul,
  productOf,
  isZeroExponent,
  markZeroExponent,
  nonRealFactor,
  positiveRealFactor,
  lowerImagFactor,
  realFactor,
  unitImagFactor,
  tPi,
  tPow,
  tSqrt,
  tZero,
  literalNode,
  integerNode,
  userAdd,
  userSub,
  isUnsignedZero,
  refuseUnsignedZero,
  userNeg,
  unaryBuilders,
  noteCutImag,
  noteLowerBank,
  readsBankBuilt,
  axisRealSign,
  mayBePastImaginaryUnit,
  isComplexAxis,
  readingOf,
  noteAxisReal,
  ownCopy,
  realInfinitySign,
  realInfinityImag,
  signedComplexZero,
  certifiedInfQuotient,
  isImagAxisZero,
  hasExplicitImagZero,
  noteParsedRealSign,
  hugeRealBounds,
  provenAboveOne,
  floatHuge,
  noteWordUnsafe,
  isSymbolicTanPoleReciprocal,
  offAxisInfLeaf,
  provenImagSign,
  refusedForSign,
  signStamped,
} from "./library";
import { certifiedZeroSign, knownValue, mayBeInfinite, naiveSub, negativeZero, rangeOf, rawDiv, rawMul } from "./lowering";
import { isWholeBoundText } from "./exact-parts";
import { formatC, isUsable } from "./format";
import { E, ONE, EmlError, freshE, freshInput, freshOne, input, isolateCircuit, precisionNoteOf, type Node } from "./node";
import { type Gaussian, cutImagOf, exactDecimalOf, exactRationalOf, factsOf, gaussianArith, gaussianPow, invMeaningsOf, isComplexZero, isExactUnsure, isNonfiniteNode, isUnverified, learn, markComplexZero, markExactUnsure, markProvenReal, markRecognized, markTerminalZero, markUnverified, meaningsOf, provenInteger, recordedDirection, terminalZeroSign, dependsOnUnverified } from "./facts";
import { isNegImagComplexZero, markNegImagComplexZero, markNegRealField } from "./field-sign";

/** Short names for the same unary program. log is unary ln, and binary log below. */
const UNARY_ALIAS: Record<string, string> = {
  sq: "sqr",
  asin: "arcsin",
  acos: "arccos",
  atan: "arctan",
  asinh: "arsinh",
  acosh: "arcosh",
  atanh: "artanh",
  sigmoid: "sigma",
};

const UNARY: Record<string, (t: Node) => Node> = { ...unaryBuilders, log: tLn, abs: tAbsReal };
for (const [alias, canon] of Object.entries(UNARY_ALIAS)) {
  const build = unaryBuilders[canon];
  if (build) UNARY[alias] = build;
}

const binaryCalls = {
  hypot: { node: tHypot, ref: chypot },
  avg: { node: tAvg, ref: cavg },
  pow: { node: tPow, ref: cpow },
  min: { node: tMinReal, ref: (a: C, b: C) => (a.im === 0 && b.im === 0 ? c(Math.min(a.re, b.re)) : c(NaN)) },
  max: { node: tMaxReal, ref: (a: C, b: C) => (a.im === 0 && b.im === 0 ? c(Math.max(a.re, b.re)) : c(NaN)) },
  log: {
    node: tLogBase,
    ref: (base: C, value: C) => cdiv(clogPrincipal(value), clogPrincipal(base)),
  },
};

const BINARY_CALL: Record<string, (a: Node, b: Node) => Node> = Object.fromEntries(
  Object.entries(binaryCalls).map(([name, pair]) => [name, pair.node]),
);

/** π is its own token: πi is pi i, and 2πi says to put * after 2, as 2 pi i does. */
function preprocess(source: string): string {
  return source
    .replace(/\u200b/g, "")
    .replace(/π/g, " pi ")
    .replace(/×/g, "*")
    .replace(/÷/g, "/")
    .replace(/−/g, "-");
}

type Tok =
  | { k: "num"; text: string }
  | { k: "id"; text: string }
  | { k: "op"; text: string };

function tokenize(source: string): Tok[] {
  const s = preprocess(source);
  const tokens: Tok[] = [];
  let i = 0;
  while (i < s.length) {
    const ch = s[i];
    if (ch === " " || ch === "\t" || ch === "\n" || ch === "\r") {
      i += 1;
      continue;
    }
    if (/[0-9.]/.test(ch)) {
      const start = i;
      if (ch === "." && !/[0-9]/.test(s[i + 1] ?? "")) {
        throw new EmlError("A decimal point needs digits.");
      }
      i += 1;
      while (i < s.length && /[0-9.]/.test(s[i])) i += 1;
      if ((s[i] === "e" || s[i] === "E") && !/[A-Za-z]/.test(s[i + 1] ?? "")) {
        i += 1;
        if (s[i] === "+" || s[i] === "-") i += 1;
        const expStart = i;
        while (i < s.length && /[0-9]/.test(s[i])) i += 1;
        if (i === expStart) throw new EmlError("The exponent needs digits.");
      }
      tokens.push({ k: "num", text: s.slice(start, i) });
      continue;
    }
    if (/[A-Za-z]/.test(ch)) {
      const start = i;
      i += 1;
      while (i < s.length && /[A-Za-z0-9]/.test(s[i])) i += 1;
      tokens.push({ k: "id", text: s.slice(start, i) });
      continue;
    }
    if ("+-*/^(),√".includes(ch)) {
      if (ch === "*" && s[i + 1] === "*") {
        tokens.push({ k: "op", text: "^" });
        i += 2;
        continue;
      }
      tokens.push({ k: "op", text: ch });
      i += 1;
      continue;
    }
    throw new EmlError(`Cannot read “${ch}” in the expression.`);
  }
  return tokens;
}

type Out =
  | { k: "num"; text: string }
  | { k: "const"; name: "pi" | "e" | "i" }
  | { k: "var"; name: string }
  | { k: "op"; name: "+" | "-" | "*" | "/" | "^" | "neg" | "sqrt" }
  | { k: "call"; name: string; argc: number };

type Mark =
  | { k: "bin"; name: "+" | "-" | "*" | "/" | "^"; prec: number; right: boolean }
  | { k: "pre"; name: "neg" | "sqrt"; prec: number }
  | { k: "lp"; argc: number; call: string | null };

const PREC: Record<string, number> = { "+": 1, "-": 1, "*": 2, "/": 2, neg: 3, "^": 4, sqrt: 5 };

function knownCall(name: string): boolean {
  return Object.hasOwn(UNARY, name) || Object.hasOwn(BINARY_CALL, name);
}

function popUntil(ops: Mark[], out: Out[], untilLowerThan: number, right: boolean): void {
  while (ops.length) {
    const top = ops[ops.length - 1];
    if (!top || top.k === "lp") break;
    const prec = top.prec;
    if (prec < untilLowerThan || (right && prec === untilLowerThan)) break;
    ops.pop();
    if (top.k === "pre") out.push({ k: "op", name: top.name });
    else out.push({ k: "op", name: top.name });
  }
}

/**
 * Iterative Pratt/shunting-yard. Nested parentheses and long sums do not use
 * the JavaScript stack, so 10,000 parentheses and 20,000 additions parse.
 *
 * Unary minus binds looser than power, so −2^2 is −(2^2) and 2^−2 is 2^(−2).
 * √ binds to the next atom, so √2^2 is (√2)^2.
 */
/** Two values side by side, such as 2pi or 2(3). Multiplication is written with *. */
function missingTimes(tokens: Tok[], i: number): EmlError {
  const prev = tokens[i - 1]?.text;
  const next = tokens[i]?.text;
  if (!prev || !next) return new EmlError("The expression has an extra symbol.");
  return new EmlError(`Put * between “${prev}” and “${next}”.`);
}

/** An operator where a value belongs, as the second ^ in 2^^3. */
function missingValue(tokens: Tok[], i: number): EmlError {
  const op = tokens[i]?.text;
  return new EmlError(op ? `A value is missing before “${op}”.` : "The expression ended early.");
}

function toRpn(tokens: Tok[]): Out[] {
  if (tokens.length === 0) throw new EmlError("Enter an expression.");
  const out: Out[] = [];
  const ops: Mark[] = [];
  let wantValue = true;
  for (let i = 0; i < tokens.length; i += 1) {
    const tok = tokens[i];
    if (!tok) break;
    if (tok.k === "num") {
      if (!wantValue) throw missingTimes(tokens, i);
      out.push({ k: "num", text: tok.text });
      wantValue = false;
      continue;
    }
    if (tok.k === "id") {
      const name = tok.text.toLowerCase();
      if (!wantValue && name === "i") {
        popUntil(ops, out, PREC["*"] ?? 2, false);
        ops.push({ k: "bin", name: "*", prec: PREC["*"] ?? 2, right: false });
        out.push({ k: "const", name: "i" });
        wantValue = false;
        continue;
      }
      if (!wantValue) throw missingTimes(tokens, i);
      const next = tokens[i + 1];
      if (next?.k === "op" && next.text === "(") {
        i += 1;
        ops.push({ k: "lp", argc: 0, call: name });
        wantValue = true;
        continue;
      }
      if (name === "inf" || name === "infinity") {
        if (!wantValue) throw new EmlError("The expression has an extra symbol.");
        out.push({ k: "num", text: "inf" });
        wantValue = false;
        continue;
      }
      if (name === "pi" || name === "e" || name === "i") out.push({ k: "const", name });
      else if (name === "x" || name === "y" || name === "z") out.push({ k: "var", name });
      else if (knownCall(name)) throw new EmlError(`Write ${name} with parentheses, as ${name}(1).`);
      else throw new EmlError(`Unknown name “${tok.text}”. Use x, y, z, pi, e, i, or inf.`);
      wantValue = false;
      continue;
    }
    const text = tok.text;
    if (text === "(") {
      if (!wantValue) throw missingTimes(tokens, i);
      ops.push({ k: "lp", argc: 0, call: null });
      wantValue = true;
      continue;
    }
    if (text === ")") {
      let found = false;
      while (ops.length) {
        const top = ops.pop();
        if (!top) break;
        if (top.k === "lp") {
          if (wantValue && top.argc === 0 && out.length === 0) throw new EmlError("The expression ended early.");
          if (wantValue && top.call && top.argc === 0) {
            out.push({ k: "call", name: top.call, argc: 0 });
          } else if (top.call) {
            if (wantValue) throw new EmlError(`Missing ) after ${top.call}.`);
            out.push({ k: "call", name: top.call, argc: top.argc + 1 });
          } else if (wantValue) {
            throw new EmlError("The expression ended early.");
          }
          found = true;
          wantValue = false;
          break;
        }
        out.push({ k: "op", name: top.k === "pre" ? top.name : top.name });
      }
      if (!found) throw new EmlError("Missing ).");
      continue;
    }
    if (text === ",") {
      let found = false;
      while (ops.length) {
        const top = ops[ops.length - 1];
        if (!top) break;
        if (top.k === "lp") {
          if (!top.call) throw new EmlError("The expression has an unexpected symbol.");
          if (wantValue) throw new EmlError("The expression ended early.");
          top.argc += 1;
          found = true;
          wantValue = true;
          break;
        }
        ops.pop();
        out.push({ k: "op", name: top.k === "pre" ? top.name : top.name });
      }
      if (!found) throw new EmlError("The expression has an unexpected symbol.");
      continue;
    }
    if (text === "√" || ((text === "-" || text === "+") && wantValue)) {
      if (text === "+") continue;
      const name = text === "√" ? "sqrt" : "neg";
      ops.push({ k: "pre", name, prec: PREC[name] ?? 4 });
      wantValue = true;
      continue;
    }
    if (text === "+" || text === "-" || text === "*" || text === "/" || text === "^") {
      if (wantValue) throw missingValue(tokens, i);
      const right = text === "^";
      popUntil(ops, out, PREC[text] ?? 1, right);
      ops.push({ k: "bin", name: text, prec: PREC[text] ?? 1, right });
      wantValue = true;
      continue;
    }
    throw new EmlError("The expression has an unexpected symbol.");
  }
  if (wantValue) throw new EmlError("The expression ended early.");
  while (ops.length) {
    const top = ops.pop();
    if (!top || top.k === "lp") throw new EmlError("Missing ).");
    out.push({ k: "op", name: top.k === "pre" ? top.name : top.name });
  }
  return out;
}

function assertCall(name: string, count: number): void {
  if (!knownCall(name)) throw new EmlError(`Unknown function “${name}”.`);
  const ok = (count === 1 && Object.hasOwn(UNARY, name)) || (count === 2 && Object.hasOwn(BINARY_CALL, name));
  if (!ok) throw new EmlError(`${name} does not take ${count} argument${count === 1 ? "" : "s"}.`);
}

function applyNode(name: string, args: Node[]): Node {
  assertCall(name, args.length);
  const first = args[0];
  const second = args[1];
  const unary = UNARY[name];
  if (args.length === 1 && unary && first) return unary(first);
  const binary = BINARY_CALL[name];
  if (binary && first && second) return binary(first, second);
  throw new EmlError(`${name} does not take ${args.length} argument${args.length === 1 ? "" : "s"}.`);
}

type Ast =
  | { k: "n"; node: Node }
  | { k: "+"; args: Ast[] }
  | { k: "*"; args: Ast[] }
  | { k: "bin"; name: "-" | "/" | "^"; args: [Ast, Ast] }
  | { k: "pre"; name: "neg" | "sqrt"; arg: Ast }
  | { k: "call"; name: string; args: Ast[] };

/**
 * Leaves the user wrote as a number, pi, or e, with their float value. A variable
 * and i are not in it. Only these leaves start a realness proof.
 */
const realLeaf = new WeakMap<Ast, number>();
/** Exact PartSign of a finite numeric literal (before float64 underflow/overflow). */
const literalSignLeaf = new WeakMap<Ast, PartSign>();
/** The constant i as the user wrote it: imaginary-typed (Annex G), real part +0 when promoted. */
const imagUnitLeaf = new WeakSet<Ast>();
/** Non-finite numeric literals (e.g. inf), which must never be typed as ±0. */
const nonFiniteLeaf = new WeakSet<Ast>();
/** Literals written as a whole number. 2.0000000000000000001 rounds to the float 2 and is not one. */
const integerLeaf = new WeakSet<Ast>();

function integerLiteral(ast: Ast): boolean {
  if (ast.k === "pre" && ast.name === "neg") return integerLiteral(ast.arg);
  return integerLeaf.has(ast);
}

/** Real for every real argument. tan at a pole is ∞, not a complex value. */
const REAL_ON_REALS = new Set(["exp", "sin", "cos", "tan", "sinh", "cosh", "tanh", "arctan", "arsinh", "sqr", "inv", "half", "minus", "sigma"]);

/** The float value of a literal, possibly negated. Null for anything else. */
function literalValue(ast: Ast): number | null {
  if (ast.k === "n") return realLeaf.get(ast) ?? null;
  if (ast.k === "pre" && ast.name === "neg") {
    const inner = literalValue(ast.arg);
    return inner === null ? null : -inner;
  }
  return null;
}

type AstReal = { real: boolean; tan: boolean };
const astReal = new WeakMap<Ast, AstReal>();

function astChildren(ast: Ast): Ast[] {
  if (ast.k === "n") return [];
  if (ast.k === "+" || ast.k === "*" || ast.k === "call") return ast.args;
  if (ast.k === "bin") return [ast.args[0], ast.args[1]];
  return [ast.arg];
}

/**
 * Whether the expression is a real number for certain, and whether it holds a tan.
 * Real literals, π and e, + − × ÷, powers by a whole-number literal, and functions
 * that keep the reals. ln, sqrt, arccos, arcsin, arcosh and artanh count only on a
 * literal well inside their real domain, with a margin far wider than the literal's
 * float rounding. Anything else is not proven, which is not a claim that it is
 * complex. Bottom-up and iterative: a sum of many terms is a deep spine.
 */
function realAst(root: Ast): AstReal {
  const stack: { ast: Ast; seen: boolean }[] = [{ ast: root, seen: false }];
  while (stack.length) {
    const frame = stack.pop();
    if (!frame) break;
    const { ast } = frame;
    if (astReal.has(ast)) continue;
    const kids = astChildren(ast);
    if (!frame.seen) {
      stack.push({ ast, seen: true });
      for (const kid of kids) if (!astReal.has(kid)) stack.push({ ast: kid, seen: false });
      continue;
    }
    const of = (kid: Ast | undefined): AstReal => (kid ? (astReal.get(kid) ?? { real: false, tan: false }) : { real: false, tan: false });
    const tan = kids.some((kid) => of(kid).tan) || (ast.k === "call" && (UNARY_ALIAS[ast.name] ?? ast.name) === "tan");
    astReal.set(ast, { real: realHere(ast, kids, (kid) => of(kid).real), tan });
  }
  return astReal.get(root) ?? { real: false, tan: false };
}

function realHere(ast: Ast, kids: Ast[], real: (kid: Ast) => boolean): boolean {
  if (ast.k === "n") return realLeaf.has(ast);
  if (ast.k === "+" || ast.k === "*") return kids.every(real);
  if (ast.k === "bin") {
    if (ast.name === "^") return real(ast.args[0]) && integerLiteral(ast.args[1]);
    return real(ast.args[0]) && real(ast.args[1]);
  }
  if (ast.k === "pre") {
    if (ast.name === "neg") return real(ast.arg);
    const x = literalValue(ast.arg);
    return x !== null && x > 1e-300;
  }
  const arg = ast.args[0];
  if (ast.args.length !== 1 || !arg) return false;
  const name = UNARY_ALIAS[ast.name] ?? ast.name;
  if (REAL_ON_REALS.has(name)) return real(arg);
  const x = literalValue(arg);
  if (x === null || !Number.isFinite(x)) return false;
  if (name === "ln" || name === "log" || name === "sqrt") return x > 1e-300;
  if (name === "arccos" || name === "arcsin" || name === "artanh") return Math.abs(x) < 0.999;
  if (name === "arcosh") return x > 1.001;
  return false;
}

/**
 * A real whose float overflowed has no range, so the library cannot place it. The parser can: a real
 * the AST proves (sqrt(10^800), 10^400/3) is Im +0 (Annex G), for an inverse function's argument and
 * for a whole field that one will read. Nothing off the real axis is touched.
 */
function noteHugeReal(ast: Ast, node: Node): void {
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node) || rangeOf(node).im || !floatHuge(node)) return;
  const exact = gaussianOfAst(ast);
  if (exact?.im.n === BigInt(0)) learn(node, { gaussian: exact });
  if (exact ? exact.im.n === BigInt(0) : realAst(ast).real || realRoot(ast, node)) markProvenReal(node);
}

/** sqrt of a real whose root reads positive and real (sqrt(10^200)): realAst counts only a literal's root. */
function realRoot(ast: Ast, node: Node): boolean {
  const inner = ast.k === "pre" && ast.name !== "neg" ? ast.arg : ast.k === "call" && ast.name === "sqrt" && ast.args.length === 1 ? ast.args[0] : null;
  if (!inner || !realAst(inner).real) return false;
  const v = readingOf(node);
  return !!v && v.im === 0 && v.re > 0;
}

function balanced(op: "+" | "*", nodes: Node[]): Node {
  if (nodes.length === 1) {
    const only = nodes[0];
    if (!only) throw new EmlError("The expression ended early.");
    return only;
  }
  const mid = Math.floor(nodes.length / 2);
  const left = balanced(op, nodes.slice(0, mid));
  const right = balanced(op, nodes.slice(mid));
  return op === "+" ? userAdd(left, right) : tMul(left, right);
}

/** True when a sum contains the negation of another sum or difference. Iterative: a sum of many terms is a deep spine. */
function holdsNegatedGroup(root: Ast): boolean {
  const stack: Ast[] = [root];
  const seen = new Set<Ast>();
  while (stack.length) {
    const ast = stack.pop();
    if (!ast || seen.has(ast)) continue;
    seen.add(ast);
    if (ast.k === "pre" && ast.name === "neg") {
      if (ast.arg.k === "+" || (ast.arg.k === "bin" && ast.arg.name === "-")) return true;
      continue;
    }
    if (ast.k === "+") for (const child of ast.args) stack.push(child);
  }
  return false;
}

let taintCount = 0;

/**
 * A refused operand refuses every result built on it. The library's folds read a
 * refused leaf as its placeholder 0: 1 + (10^400 + π) is refused, and minus 2 it
 * folded to a certified −2. A circuit still built on the operand is exact-unsure,
 * so float mode keeps its own reading. A fold that dropped the operand becomes a
 * fresh refused leaf, so a shared node such as 0 is not marked.
 */
function refuseFrom(args: Node[], out: Node): Node {
  // An infinite operand is the library's own refusal path: (1 + ∞) − ∞ stays ∞ − ∞.
  const unverifiedArgs = args.filter((arg) => isUnverified(arg) && !mayBeInfinite(arg));
  const exactUnsureArgs = args.filter((arg) => isExactUnsure(arg) && !mayBeInfinite(arg));
  const refused = [...unverifiedArgs, ...exactUnsureArgs];
  if (!refused.length || isUnverified(out) || isExactUnsure(out)) return out;
  if (refused.some((arg) => builtOn(out, arg))) return markExactUnsure(out);
  if (unverifiedArgs.length > 0) {
    taintCount += 1;
    return markUnverified(input({ re: Number.NaN, im: Number.NaN }, `unverified-from:${taintCount}`));
  }
  // Only exactUnsure operands were folded away: keep float's value, refuse exact mode
  // without mutating shared constant nodes like ONE or tZero().
  const fresh = out.type === "one" ? E(naiveSub(ONE, ONE), ONE) : out === tZero() ? naiveSub(ONE, ONE) : out;
  return markExactUnsure(fresh);
}

function builtOn(root: Node, part: Node): boolean {
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  while (stack.length) {
    const node = stack.pop();
    if (!node || seen.has(node)) continue;
    if (node === part) return true;
    seen.add(node);
    if (node.type === "eml") stack.push(node.a, node.b);
  }
  return false;
}

/**
 * Each subexpression the user wrote takes the shortest stored word for an exactly
 * recorded value (library.ts constantWord): pi*i is the K 21 word, 2*pi*i K 31.
 */
function foldAst(ast: Ast): Node {
  const node = guardTypedLossy(ast, constantWord(foldAstBuild(ast)));
  // tan of a real is real, and so is any real expression built on it. Exact mode
  // reads that off the node: the exp form near a pole leaves a stray imaginary
  // part whose sign picks a branch (atanh(tan(π/2 + 10^(−30))) took −π/2·i).
  // A sum rebuilds the tan's gates, so tan(…) + 1 carries its own mark.
  const guarded = guardComplexZero(ast, node);
  const known = realAst(ast);
  const carried = typedZeroOf.get(guarded);
  if (known.real && known.tan && !carried) markProvenReal(guarded);
  // The tan-real shortcut keeps the type real and does not run typedHere. A reciprocal
  // of tan(kπ) still has to refuse: 1/tan(π) is a complex infinity, not +∞.
  if (known.real && known.tan) noteTanTrigReciprocal(ast);
  const computed = known.real && known.tan ? refineTyped({ t: "R", re: "?" }, guarded) : typedHere(ast, guarded);
  // A typed zero is an unverified terminal, so typedHere would drop its lattice type.
  typedOf.set(ast, carried ?? computed);
  return guarded;
}

/*
 * The guards below only refuse, or keep a word from being offered. Each names a value the
 * circuit printed wrong and reads the print back where the true sign is known.
 */

/*
 * A quotient by an off-axis infinity (−∞ + i), and exp of one, is a zero whose two signs the gates do
 * not keep, and what reads it (q + 2, sin q, 4 − q on the keys) takes a bank from them. No such zero
 * is made: the expression or key press that would make one is refused, as the whole answer too.
 */
/** Rows refused for making one, so that whatever goes on from them is refused. */
const offAxisRefused = new WeakSet<Node>();
/** The places in the expression being folded that would make one. */
let offAxisZeros: Ast[] = [];
/** Directed-infinity zeros recovered as a whole answer; a reader of one is refused. */
let directedRecoveries: { ast: Ast; fn: string; args: Node[] }[] = [];
/** Set when the last compile recovered such a zero, so a field that reads it refuses. */
let lastDirectedRecovery = false;
/** Key rows whose recovered zero a later press must not reread. */
const recoveredZeros = new WeakSet<Node>();
/** √ of an infinity (+0 + ∞i): a quotient by one stays refused, as it was before the blunt rule. */
const sqrtBuiltInfinity = new WeakSet<Node>();
/** A sum that holds an imaginary infinity (0 − inf·i), and what is built on it: a quotient stays refused. */
const sumBuiltInfinity = new WeakSet<Node>();

function refusedOffAxis(): Node {
  const node = refusedForSign(refusedLeaf());
  offAxisRefused.add(node);
  return node;
}

/** ln of the real −0 is −∞ + πi, and what is built on it: as an exponent it has no defined power. */
const lnNegZero = new WeakSet<Node>();

/** An infinity with one finite nonzero part: the leaf −∞ + i, or what is built on it, like −(∞ + i). */
function offAxisDivisor(node: Node): boolean {
  if (offAxisInfLeaf(node) !== null) return true;
  if (!mayBeInfinite(node)) return false;
  const v = readingOf(node);
  // 2 + i/0 reads as nothing: built from i and maybe infinite, it is taken as off the axis.
  if (!v || Number.isNaN(v.re) || Number.isNaN(v.im)) return builtOn(node, tI());
  return (!Number.isFinite(v.re) && Number.isFinite(v.im) && v.im !== 0) || (!Number.isFinite(v.im) && Number.isFinite(v.re) && v.re !== 0);
}

/**
 * Arithmetic on an off-axis infinity: −(∞ + i) and (∞ + i)·2 are off the axis too, but their float
 * reading drops the finite part and no mark says so.
 */
const offAxisBuilt = new WeakSet<Node>();
const CARRIES_OFF_AXIS = new Set(["add", "sub", "mul", "minus", "neg", "sqr", "pow", "avg", "half", "double"]);

const isOffAxis = (node: Node): boolean => offAxisBuilt.has(node) || offAxisDivisor(node);

/** Rows an infinity goes into: an overflowed float alone (10^400 + i) is not one. */
const fromInfinity = new WeakSet<Node>();

/** Its float reads nothing finite: an infinity, or a sum with one the float cannot read. */
function unbounded(n: Node): boolean {
  const v = readingOf(n);
  return !v || !Number.isFinite(v.re) || !Number.isFinite(v.im);
}

// A finite row is never marked: zero and one are shared by every expression.
// The marks are asked first: unbounded evaluates the whole row, and asked of every step a long chain is quadratic.
const holdsInfinity = (n: Node): boolean => (fromInfinity.has(n) || mayBeInfinite(n) || realInfinitySign(n) !== null || !!infiniteLeaf(n)) && unbounded(n);

/** An infinity that reads off the axes: ∞ + πi (ln(−∞ + i)), ∞ + ∞i (√(∞i)). */
function readsOffAxis(node: Node): boolean {
  const v = readingOf(node);
  if (!v || Number.isNaN(v.re) || Number.isNaN(v.im)) return false;
  return (!Number.isFinite(v.re) && v.im !== 0) || (!Number.isFinite(v.im) && v.re !== 0);
}

function noteOffAxis(fn: string, args: Node[], out: Node): void {
  const carried = fn === "div" ? args.slice(0, 1) : CARRIES_OFF_AXIS.has(fn) ? args : [];
  const infinite = args.some(holdsInfinity) && unbounded(out);
  if (infinite) fromInfinity.add(out);
  if (carried.some(isOffAxis)) offAxisBuilt.add(out);
  // ln, √ and the rest leave the axes too, and ln(∞ + πi) = ∞ keeps the angle it came by.
  if (infinite && (readsOffAxis(out) || args.some((arg) => offAxisBuilt.has(arg)))) offAxisBuilt.add(out);
  // The reading does not show it for an infinity off the positive real axis: ln(∞i) = ∞ + π/2·i, √(∞i) = ∞ + ∞i.
  const root = fn === "pow" ? provenInteger(args[1]!) === undefined : fn === "sqrt" || fn === "ln" || fn === "log";
  const onAxis = (arg: Node) => realInfinitySign(arg) === 1 || (fn === "sqrt" && realInfinitySign(arg) === -1);
  if (root && unbounded(out) && args.some((arg) => holdsInfinity(arg) && !onAxis(arg))) offAxisBuilt.add(out);
  noteRoots(fn, args, out);
}

/** a / b, 1/b or a negative power of an off-axis infinity, and exp, e^ or a power to one. */
function zeroFromOffAxis(fn: string, args: Node[]): boolean {
  const [a, b] = args as [Node, Node | undefined];
  if (fn === "div") return !!b && isOffAxis(b);
  if (fn === "inv" || fn === "exp") return isOffAxis(a);
  if (fn !== "pow" || !b) return false;
  if (isOffAxis(b)) return true;
  if (!isOffAxis(a)) return false;
  const v = readingOf(b);
  return !v || v.re < 0;
}

/*
 * A division by (or a negative power of, or a log to the base of) anything non-finite that is not a
 * plain real infinity is refused, as the whole answer too. Its zero has signs the gates do not keep:
 * ln((−i)/(i·∞)) printed −∞ − πi, −1/((−i)·e^∞) −0, (1/(0·i))^(−2) 0.
 */
function plainRealInf(node: Node, t: Typed["t"] | undefined): boolean {
  if (node === tI() || withI.has(node) || t === "C" || t === "I") return false;
  const v = readingOf(node);
  return !!v && Math.abs(v.re) === Infinity && Object.is(v.im, 0);
}

function symbolicTanPoleReciprocal(fn: string, args: Node[], typeOf: (k: number) => Typed["t"] | undefined): boolean {
  if (fn !== "div" && fn !== "inv") return false;
  const num = fn === "div" ? args[0] : ONE;
  const den = fn === "div" ? args[1] : args[0];
  if (!num || !den) return false;
  const tDen = typeOf(fn === "div" ? 1 : 0);
  if (den === tI() || withI.has(den) || tDen === "C" || tDen === "I") return false;
  if (fn === "div") {
    const tNum = typeOf(0);
    if (num === tI() || withI.has(num) || tNum === "C" || tNum === "I") return false;
  }
  return isSymbolicTanPoleReciprocal(num, den);
}

function dividesByInfinity(fn: string, args: Node[], typeOf: (k: number) => Typed["t"] | undefined): boolean {
  if (symbolicTanPoleReciprocal(fn, args, typeOf)) return false;
  const k =
    fn === "div" ? 1
    : fn === "inv" ? 0
    : fn === "log" && args.length === 2 ? 1
    : fn === "pow" && (readingOf(args[1] as Node)?.re ?? -1) < 0 ? 0
    : -1;
  const over = args[k];
  return !!over && holdsInfinity(over) && !plainRealInf(over, typeOf(k));
}

/** A finite numerator whose float is surely not zero; cancellation dust counts as zero. */
function finiteNonzeroRead(n: Node): boolean {
  const v = readingOf(n);
  return !!v && Number.isFinite(v.re) && Number.isFinite(v.im) && Math.hypot(v.re, v.im) > 1e-6;
}

/** An imaginary pole such as i/0: real part 0, imaginary part infinite, no recorded direction. */
function imagPole(node: Node): boolean {
  if (recordedDirection(node) !== null || realInfinitySign(node) !== null) return false;
  const v = readingOf(node);
  return !!v && (v.re === 0 || Object.is(v.re, -0)) && !Number.isFinite(v.im) && !Number.isNaN(v.im);
}

/** Annex G box of a finite numerator over an infinity: which zero parts are −0, or null. */
function annexQuotientSigns(num: Node, den: Node): { reNeg: boolean; imNeg: boolean } | null {
  const a = readingOf(num);
  const b = readingOf(den);
  if (!a || !b) return null;
  if (!Number.isFinite(a.re) || !Number.isFinite(a.im)) return null;
  if (Number.isNaN(b.re) || Number.isNaN(b.im)) return null;
  const cInf = !Number.isFinite(b.re);
  const dInf = !Number.isFinite(b.im);
  if (!cInf && !dInf) return null;
  const cPrime = cInf ? Math.sign(b.re) : 0;
  const dPrime = dInf ? Math.sign(b.im) : 0;
  const reComb = a.re * cPrime + a.im * dPrime;
  const imComb = a.im * cPrime - a.re * dPrime;
  if (!Number.isFinite(reComb) || !Number.isFinite(imComb)) return null;
  if ((reComb !== 0 && Math.abs(reComb) < 1e-6) || (imComb !== 0 && Math.abs(imComb) < 1e-6)) return null;
  const neg = (x: number) => x < 0 || Object.is(x, -0);
  return { reNeg: neg(reComb), imNeg: neg(imComb) };
}

/**
 * A quotient, reciprocal, or negative integer power of a recorded directed infinity, or of an
 * imaginary pole whose Annex G zero is +0 + 0i, with a finite nonzero numerator. The library
 * already prints the Annex G zero; the blunt refusal hid it. A log base stays refused.
 */
function recoverableDirectedOp(fn: string, args: Node[], typeOf: (k: number) => Typed["t"] | undefined): boolean {
  if (fn === "log") return false;
  if (!dividesByInfinity(fn, args, typeOf)) return false;
  const over = fn === "div" ? args[1] : args[0];
  const num = fn === "div" ? args[0] : ONE;
  if (!over || !num || !finiteNonzeroRead(num)) return false;
  if (sqrtBuiltInfinity.has(over) || sumBuiltInfinity.has(over)) return false;
  // A real numerator over atan(±i) (1/atan(i)) stays refused: check 310.
  if (sqrtOfInfinity.has(over)) {
    const nv = readingOf(num);
    if (!nv || nv.re === 0 || nv.im === 0) return false;
  }
  const directed = recordedDirection(over) !== null;
  const pole = imagPole(over);
  if (!directed && !pole) return false;
  if (fn === "pow") {
    if (!directed) return false;
    const exp = provenInteger(args[1] as Node);
    if (exp === undefined || exp >= BigInt(0)) return false;
  }
  const signs = annexQuotientSigns(fn === "pow" ? ONE : num, over);
  if (!signs) return false;
  // i/0 keeps a whole-answer zero only when both parts are +0 (2i/(i/0)); 1/(i/0) is +0 − 0i and stays refused.
  if (pole && (signs.reNeg || signs.imNeg)) return false;
  return true;
}

/** The recovered zero's printed parts agree with Annex G, or with the directed-power quarter rule. */
function recoveredZeroSound(fn: string, args: Node[], out: Node): boolean {
  if (isUnverified(out) || isExactUnsure(out) || dependsOnUnverified(out)) return false;
  const v = readingOf(out);
  if (!v || v.re !== 0 || v.im !== 0) return false;
  if (fn === "pow") {
    const dir = recordedDirection(args[0] as Node);
    const exp = provenInteger(args[1] as Node);
    if (!dir || exp === undefined || exp >= BigInt(0)) return false;
    const turn = Number((exp % BigInt(4) + BigInt(4)) % BigInt(4));
    const q = ((((dir.quarter % 4) + 4) % 4) * turn) % 4;
    if (q === 2) return Object.is(v.re, -0);
    return !Object.is(v.re, -0);
  }
  const num = fn === "div" ? (args[0] as Node) : ONE;
  const den = fn === "div" ? (args[1] as Node) : (args[0] as Node);
  const signs = annexQuotientSigns(num, den);
  if (!signs) return false;
  if (isUnsignedZero(out)) return !signs.reNeg && !signs.imNeg;
  if (signs.reNeg !== Object.is(v.re, -0)) return false;
  if (signs.imNeg !== Object.is(v.im, -0)) return false;
  return true;
}

/** A shared 0, −0 or unsigned 0 cannot carry a recovered-zero mark: copy it. */
function markRecoveredZero(row: Node): Node {
  const kept = sharedRow(row) || isUnsignedZero(row) || row === negativeZero() ? ownCopy(row) : row;
  recoveredZeros.add(kept);
  return kept;
}

/** Zero and one are shared by every expression. */
const sharedRow = (row: Node) => row === tZero() || row === ONE || row === negativeZero() || row.type === "one";

function guardLossy(name: string, args: Node[], types: Typed[], out: Node): Node {
  const fn = UNARY_ALIAS[name] ?? name;
  const [a, b] = args as [Node, Node | undefined];
  const refuse = () => refusedForSign(refusedLeaf());
  const arithmetic = fn === "add" || fn === "sub" || fn === "mul" || fn === "minus" || fn === "neg" || (fn === "div" && lnNegZero.has(a));

  // ln(−0.0) as an exponent: 0.5^(−∞ + πi) printed −∞ − ∞i, and e^ of it −0.
  if ((fn === "pow" && b && lnNegZero.has(b)) || (fn === "exp" && lnNegZero.has(a))) return refuse();
  const first = types[0];
  if (args.length === 1 && (fn === "ln" || fn === "log") && first?.t === "R" && first.re === "-0") lnNegZero.add(out);
  if (arithmetic && args.some((arg) => lnNegZero.has(arg))) lnNegZero.add(out);

  // asin(i)/∞ printed −0 for 0: the −0 real part of an odd function of i is the float's, not the value's.
  if (fn === "div" && b && realInfinitySign(b) !== null && imagOddImage(a)) return refuse();

  // A fractional power reads √'s cut: (−((e^800 + i) − i))^0.5 printed +i for −i.
  if (fn === "pow" && b && provenInteger(b) === undefined && (unresolvedImagBank("sqrt", types[0], a) || keyCutUnread("sqrt", [a]))) return refuse();

  // atanh(−((1 + i)·(1 − i)·10^67)): the types put it on the lower bank, and the gates alone hold
  // cancellation dust where the imaginary zero is, so a word copied from them reads the upper one.
  if (args.length === 1 && (fn === "artanh" || fn === "arcosh") && first?.t === "C" && (first.im === "-0" || first.im === "x" || first.im === "?")) {
    const v = readingOf(a);
    if (v && Math.abs(v.im) <= Math.abs(v.re) * 1e-9 && (fn === "arcosh" ? v.re < 1 : Math.abs(v.re) > 1)) wordSuspect.add(out);
  }
  noteSuspect(args, out);
  return out;
}

/**
 * sin, tan, asin, atan, asinh or atanh of an imaginary number, on the imaginary axis, whose float real
 * part reads −0 (asin is −i·ln(…)) where the value's zero is not.
 */
function imagOddImage(node: Node): boolean {
  if (!Object.is(readingOf(node)?.re, -0)) return false;
  return meaningsOf(node).some((m) => {
    if (m.arg === node || !IMAG_ODD.has(m.fn)) return false;
    const x = readingOf(m.arg);
    if (!x || x.re !== 0 || x.im === 0 || !Number.isFinite(x.im)) return false;
    return (m.fn !== "atan" && m.fn !== "asinh") || Math.abs(x.im) < 1;
  });
}
const IMAG_ODD = new Set<string>(["sin", "tan", "asin", "atan", "asinh", "atanh"]);

/** Rows whose copied word would take the other bank, and what is built on them: no word is offered. */
const wordSuspect = new WeakSet<Node>();

function noteSuspect(args: Node[], out: Node): void {
  if (!wordSuspect.has(out) && !args.some((arg) => wordSuspect.has(arg))) return;
  wordSuspect.add(out);
  noteWordUnsafe(out);
}

/** Subexpressions written with an i: a stored word for −i·π/2 holds no i node. */
const writtenI = new WeakSet<Ast>();
const isWrittenI = (a: Ast): boolean => writtenI.has(a) || (a.k === "n" && (a.node === tI() || withI.has(a.node)));

function guardTypedLossy(ast: Ast, node: Node): Node {
  if (ast.k === "n") return node;
  // A sum or product is folded flat, so its leaves are the folded operands.
  const kids = ast.k === "pre" ? [ast.arg] : ast.k === "bin" ? [ast.args[0], ast.args[1]] : ast.k === "+" || ast.k === "*" ? flattenAssoc(ast, ast.k) : ast.args;
  if ((kids as Ast[]).some(isWrittenI)) writtenI.add(ast);
  // A sum or product of many terms is folded at once: read it two at a time only when it has two.
  if ((ast.k === "+" || ast.k === "*") && kids.length !== 2) {
    const terms = (kids as Ast[]).map((kid) => foldedNodes.get(kid) as Node);
    noteSuspect(terms, node);
    noteOffAxis(ast.k === "+" ? "add" : "mul", terms, node);
    if (terms.some((term) => lnNegZero.has(term))) lnNegZero.add(node);
    if (ast.k === "+" && terms.some((term) => holdsInfinity(term) || sumBuiltInfinity.has(term))) sumBuiltInfinity.add(node);
    if (terms.some((term) => sumBuiltInfinity.has(term))) sumBuiltInfinity.add(node);
    if (terms.some((term) => sqrtBuiltInfinity.has(term))) sqrtBuiltInfinity.add(node);
    if (nonRealInfinityBuilt(ast.k === "*" ? "mul" : "add", terms, (k) => typedOf.get((kids as Ast[])[k] as Ast)?.t)) offAxisZeros.push(ast);
    return node;
  }
  const name =
    ast.k === "+" ? "add" : ast.k === "*" ? "mul" : ast.k === "pre" ? ast.name
    : ast.k === "call" ? ast.name
    : ast.name === "-" ? "sub" : ast.name === "/" ? "div" : ast.name === "^" ? "pow" : ast.name;
  const args = (kids as Ast[]).map((kid) => foldedNodes.get(kid));
  if (args.some((arg) => !arg)) return node;
  if (zeroFromOffAxis(UNARY_ALIAS[name] ?? name, args as Node[])) offAxisZeros.push(ast);
  const fn = UNARY_ALIAS[name] ?? name;
  noteOffAxis(UNARY_ALIAS[name] ?? name, args as Node[], node);
  if ((fn === "sqrt" && args.some((arg) => holdsInfinity(arg as Node))) || (args as Node[]).some((arg) => sqrtBuiltInfinity.has(arg))) sqrtBuiltInfinity.add(node);
  if (((fn === "add" || fn === "sub") && (args as Node[]).some((arg) => holdsInfinity(arg as Node))) || (args as Node[]).some((arg) => sumBuiltInfinity.has(arg))) sumBuiltInfinity.add(node);
  if (dividesByInfinity(fn, args as Node[], (k) => typedOf.get((kids as Ast[])[k] as Ast)?.t)) {
    if (recoverableDirectedOp(fn, args as Node[], (k) => typedOf.get((kids as Ast[])[k] as Ast)?.t)) directedRecoveries.push({ ast, fn, args: args as Node[] });
    else offAxisZeros.push(ast);
  }
  if (nonRealInfinityBuilt(fn, args as Node[], (k) => typedOf.get((kids as Ast[])[k] as Ast)?.t)) offAxisZeros.push(ast);
  if ((fn === "ln" || fn === "log") && (args as Node[]).some((arg, k) => lnZeroUnproved(typedOf.get((kids as Ast[])[k] as Ast), arg, node, isWrittenI((kids as Ast[])[k] as Ast)))) return refusedForSign(refusedLeaf());
  return guardLossy(name, args as Node[], (kids as Ast[]).map((kid) => typedOf.get(kid) ?? FREE), node);
}

/**
 * ln of a zero reads −∞, −∞ − 0i or −∞ ± πi by the zero's two signs. Where a zero with an i in it
 * does not have both proved, or the typed sign is not one the zero's node holds, it is refused:
 * ln(exp(−i·π/2)·0) printed −∞ with no −0i, and so did ln(0/i).
 */
function lnZeroUnproved(t: Typed | undefined, node: Node, row: Node, written = false): boolean {
  if (isUnverified(node)) return false;
  const sign = certifiedZeroSign(node);
  // A complex zero whose real sign is not followed, or is −0 beside an unfollowed imaginary one, on a
  // −0 node: ln prints ±πi from signs nothing proved (ln((0/√−1) + (−0)) printed −∞ − πi on the keys).
  if (keyGuardDepth > 0 && sign === -1 && t?.t === "C" && (t.re === "?" || (t.re === "-0" && t.im === "?"))) return true;
  if (sign === null) {
    // A zero built from a complex one holds no sign at all. A followed −0i is read from the type, and
    // where its ln prints ±πi both signs have to be followed.
    if (t?.t !== "C") return false;
    const v = readingOf(node);
    if (!v || v.re !== 0 || v.im !== 0) return false;
    if (t.im === "-0") return !isNegImagComplexZero(node) && cutImagOf(node) !== -1;
    return (readingOf(row)?.im ?? 0) !== 0 && (t.re === "?" || t.im === "?");
  }
  // A followed −0i beside an unfollowed real sign: ln is −∞ − 0i or −∞ − πi, and the node prints −∞ or
  // −∞ + πi (ln((−ln(−1))·0), ln((ln(−1) − ln(−1))·(−0))).
  if (t?.t === "C" && t.re === "?" && t.im === "-0") return true;
  const signed = (p: PartSign) => p === "+0" || p === "-0";
  const proved = !!t && (t.t === "R" ? signed(t.re) : t.t === "I" ? signed(t.im) : t.t === "C" && signed(t.re) && signed(t.im));
  if (!proved) return written || withI.has(node) || node === tI();
  const t2 = t as Exclude<Typed, { t: "free" }>;
  if (t2.t !== "R" && t2.im === "-0" && !isNegImagComplexZero(node) && cutImagOf(node) !== -1 && !(node.type === "input" && Object.is(node.value.im, -0))) return true;
  return t2.t === "C" && t2.re === "-0" && certifiedZeroSign(node) === 1;
}

/** Rows built from i on the keys: past float range their imaginary zero may be untyped. */
const keyImag = new WeakSet<Node>();

function noteKeyImag(args: Node[], out: Node): void {
  if (args.some((arg) => arg === tI() || keyImag.has(arg) || ["I", "C"].includes(nodeTyped(arg).t))) {
    keyImag.add(out);
    const twin = keyTwin(out);
    if (twin) keyImag.add(twin);
  }
}

/**
 * −((e^800 + i) − i) has no type and no range on the keys, so nothing says which bank a cut
 * reads: √ of it printed +i·√(e^800) for −i. A positive one reads right.
 */
function keyCutUnread(name: string, args: Node[]): boolean {
  const fn = UNARY_ALIAS[name] ?? name;
  const [node] = args as [Node];
  if (args.length !== 1 || !CUT_FNS.has(fn) || !keyImag.has(node) || nodeTyped(node).t !== "free") return false;
  if (mayBeInfinite(node) || realInfinitySign(node) !== null || infiniteLeaf(node)) return false;
  const v = readingOf(node);
  return !!v && !rangeOf(node).im && overflowedFloat(node) && !(v.re > 0);
}

/**
 * arcsin, on the keys, of a real whose float overflowed: alone it reads Im +0, and so does one step of
 * arithmetic on it, but a sum over a product folded its gates on the other bank (2·asin(10^400/3) + 1).
 * A second step on such a row is refused.
 */
const keyAsin = new WeakMap<Node, "asin" | "used">();

function guardKeyAsin(name: string, args: Node[], types: Typed[], out: Node): Node {
  const fn = UNARY_ALIAS[name] ?? name;
  const [a] = args as [Node];
  if (fn === "arcsin" && args.length === 1 && types[0]?.t !== "I" && floatHuge(a) && !rangeOf(a).im && provenImagSign(a) === null) {
    keyAsin.set(out, "asin");
    return out;
  }
  const marks = args.map((arg) => keyAsin.get(arg)).filter((mark) => mark !== undefined);
  if (!marks.length) return out;
  if (marks.includes("used")) return refusedForSign(refusedLeaf());
  keyAsin.set(out, "used");
  return out;
}

/**
 * The sign of an imaginary zero whose every factor the Annex G types followed: a pure
 * imaginary (no real part to promote) with a signed-zero imaginary part. Null otherwise.
 * A zero that is real or complex keeps refusing: those depend on the algorithm.
 */
function followedImagZero(t: Typed, outZero: boolean): "+0" | "-0" | null {
  return outZero && t.t === "I" && (t.im === "+0" || t.im === "-0") ? t.im : null;
}

/**
 * The followed imaginary zero is certified as the root answer only: a refused leaf that
 * records the +0 its real part prints (the terminal zero of library.ts). Anything built on
 * it stays refused, since the marks the parser keeps do not follow the imaginary sign
 * through every later call or power ((i·0)^2 is −0, 1/(i·0) points the other way).
 */
function markFollowedImagZero(sign: "+0" | "-0"): Node {
  const node = markZeroExponent(refusedForSign(markTerminalZero(refusedLeaf(), 1)));
  return sign === "-0" ? learn(node, { cutImag: -1 }) : node;
}

/**
 * Annex G sign of a zero that the circuit's IEEE value does not hold (INV-T).
 * Certified only as a refused terminal: real ±0 on the terminal mark, imaginary
 * ±0 on cutImag. Never a live leaf. Consumers read `typedZeroOf` or refuse.
 */
const typedZeroOf = new WeakMap<Node, Typed>();

function markTypedZero(t: Typed): Node | null {
  if (t.t === "I" && (t.im === "+0" || t.im === "-0")) {
    const node = markFollowedImagZero(t.im);
    typedZeroOf.set(node, { t: "I", im: t.im });
    return node;
  }
  if (t.t === "R" && (t.re === "+0" || t.re === "-0")) {
    const sign = t.re === "-0" ? -1 : 1;
    const node = markZeroExponent(refusedForSign(markTerminalZero(refusedLeaf(), sign)));
    typedZeroOf.set(node, { t: "R", re: t.re });
    return node;
  }
  return null;
}

/** Set while guardKey runs, so a key certifies a typed zero only from a press-written type (INV-K). */
let keyGuardDepth = 0;

function finiteOperand(node: Node): boolean {
  if (mayBeInfinite(node) || realInfinitySign(node) !== null || recordedDirection(node) !== null) return false;
  if (typedZeroOf.has(node)) return true;
  return !isUnverified(node) && !isExactUnsure(node) && !dependsOnUnverified(node);
}

/** The lattice type of an operand: a typed zero keeps its type beside the refused leaf. */
function operandTyped(ast: Ast | undefined, node: Node | undefined): Typed | null {
  if (node) {
    const kept = typedZeroOf.get(node);
    if (kept) return kept;
  }
  if (!ast) return null;
  return typedOf.get(ast) ?? null;
}

/**
 * On a key, a typed-zero certificate may read only a type the press that made
 * the row wrote. A conflict, a free type, a folded complex, or a nodeTyped
 * fallback is not that type.
 */
function keyPressedType(node: Node): Typed | null {
  const pressed = keyTypes.get(node);
  if (!pressed || pressed === "conflict" || pressed.t === "free" || pressed.t === "C") return null;
  return pressed;
}

function looksWholeExponent(expAst: Ast, expNode: Node): boolean {
  if (provenInteger(expNode) !== undefined || integerLiteral(expAst)) return true;
  if (expAst.k === "pre" && expAst.name === "neg") return looksWholeExponent(expAst.arg, foldedNodes.get(expAst.arg) ?? expNode);
  if (expAst.k === "bin" && expAst.name === "/" && integerLiteral(expAst.args[0]) && integerLiteral(expAst.args[1])) return true;
  const known = expNode.type === "input" ? expNode.value : knownValue(expNode);
  if (known && known.im === 0 && Number.isFinite(known.re) && Number.isInteger(known.re)) return true;
  const rational = exactRationalOf(expNode);
  if (rational && rational.d !== BigInt(0) && rational.n % rational.d === BigInt(0)) return true;
  const read = readingOf(expNode);
  return !!read && read.im === 0 && Number.isFinite(read.re) && Number.isInteger(read.re);
}

/** I(s)^n for an integer n, Annex G §0. n = 0 is the real 1, not a zero. */
function imagPowerTyped(sign: "+0" | "-0", n: bigint): Typed {
  const m = Number((n % BigInt(4) + BigInt(4)) % BigInt(4));
  if (m === 1) return { t: "I", im: sign };
  if (m === 2) return { t: "R", re: "-0" };
  if (m === 3) return { t: "I", im: sign === "+0" ? "-0" : "+0" };
  return { t: "R", re: "+0" };
}

const axisPart = (s: PartSign): boolean => s === "+0" || s === "-0";

/** True when `ast` is a sum/difference cancellation (e.g. `i - i`), not a typed-zero product. */
function touchesCancellation(ast: Ast | undefined): boolean {
  if (!ast) return false;
  if (ast.k === "pre" && ast.name === "neg") return touchesCancellation(ast.arg);
  if (ast.k === "+" || (ast.k === "bin" && ast.name === "-")) return true;
  return false;
}

/** True when an exponent operand is a non-real zero (I(±0) or C(±0, ±0) or complex zero). */
function isNonRealZeroOperand(ast: Ast | undefined, node: Node | undefined): boolean {
  const tz = node ? typedZeroOf.get(node) : undefined;
  if (tz && tz.t === "I" && axisPart(tz.im)) return true;
  if (tz && tz.t === "C" && axisPart(tz.re) && axisPart(tz.im)) return true;
  const t = keyGuardDepth > 0 ? (node ? keyTypes.get(node) : undefined) : operandTyped(ast, node);
  if (t && t !== "conflict") {
    if (t.t === "I" && axisPart(t.im)) return true;
    if (t.t === "C" && axisPart(t.re) && axisPart(t.im)) return true;
  }
  if (node && (isComplexZero(node) || isNegImagComplexZero(node))) return true;
  if (ast && complexZeros.has(ast)) return true;
  return false;
}

/** True when a power base is a zero (any axis) or non-finite/unverified. */
function isZeroOrBadBase(ast: Ast | undefined, node: Node | undefined): boolean {
  if (!node) return true;
  if (typedZeroOf.has(node) || certifiedZeroSign(node) !== null || isComplexZero(node) || isNegImagComplexZero(node)) return true;
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node) || mayBeInfinite(node) || realInfinitySign(node) !== null || recordedDirection(node) !== null) return true;
  const t = keyGuardDepth > 0 ? keyPressedType(node) : operandTyped(ast, node);
  if (t && ((t.t === "R" && axisPart(t.re)) || (t.t === "I" && axisPart(t.im)) || (t.t === "C" && axisPart(t.re) && axisPart(t.im)))) return true;
  const v = readingOf(node);
  return !!v && v.re === 0 && v.im === 0;
}

/**
 * Replace a power, negation, sum/difference, unary call, product, or quotient of
 * a typed zero with the Annex G lattice result. Null leaves the IEEE node to the
 * rest of the guard.
 */
function settleTypedAxis(ast: Ast, args: Ast[], parts: Node[], out: Node): Node | null {
  if (ast.k === "bin" && ast.name === "^") return settleImagPower(ast, args, parts, out);
  if (ast.k === "pre" && ast.name === "neg") return settleAxisNeg(ast, args, parts);
  if (ast.k === "+" || (ast.k === "bin" && ast.name === "-")) return settleTypedAddSub(ast, args, parts);
  if ((ast.k === "call" && args.length === 1) || (ast.k === "pre" && ast.name === "sqrt")) return settleTypedUnary(ast, args, parts);
  if (ast.k === "*" && keyGuardDepth === 0) return settleTypedProduct(args, parts);
  if (ast.k === "bin" && ast.name === "/" && parts[1]) {
    const den = parts[1];
    const denT = keyGuardDepth > 0 ? keyPressedType(den) : operandTyped(args[1], den);
    if (typedZeroOf.has(den) || (denT && denT.t === "I" && axisPart(denT.im) && !touchesCancellation(args[1]))) {
      return settleDivByTypedZero(args, parts);
    }
  }
  return null;
}

function settleImagPower(ast: Ast, args: Ast[], parts: Node[], out: Node): Node | null {
  const baseAst = args[0];
  const expAst = args[1];
  const baseNode = parts[0];
  const expNode = parts[1];
  if (!baseAst || !expAst || !baseNode || !expNode) return null;
  // C99 Annex G: cpow(0, ±0i) and cpow(±0i, ±0i) are NaN, never 1.
  if (isNonRealZeroOperand(expAst, expNode) && isZeroOrBadBase(baseAst, baseNode)) return refusedForSign(refusedLeaf());
  const baseType = keyGuardDepth > 0 ? keyPressedType(baseNode) : operandTyped(baseAst, baseNode);
  const bothZero = !!baseType && baseType.t === "C" && axisPart(baseType.re) && axisPart(baseType.im);
  const imagZero = !!baseType && baseType.t === "I" && axisPart(baseType.im);
  if (!imagZero && !bothZero) return null;
  if (!finiteOperand(baseNode) || !finiteOperand(expNode)) return refusedForSign(refusedLeaf());
  const n = provenInteger(expNode);
  if (n === undefined) return looksWholeExponent(expAst, expNode) ? refusedForSign(refusedLeaf()) : null;
  // A complex zero to a power past the square disagrees across groupings.
  if (bothZero && (n >= BigInt(3) || n < BigInt(0))) return refusedForSign(refusedLeaf());
  if (!imagZero || !baseType || baseType.t !== "I") return null;
  const im = baseType.im;
  if (im !== "+0" && im !== "-0") return null;
  if (n < BigInt(0) || n > BigInt(64)) return n < BigInt(0) ? refusedForSign(refusedLeaf()) : null;
  if (n === BigInt(0)) return isUnverified(out) || isExactUnsure(out) ? markRecognized(freshOne()) : null;
  const powered = imagPowerTyped(im, n);
  // I(+0) and R(+0) already print as the live +0. Replacing that leaf with a
  // refused terminal drops the word (2^x at x = (i·0)^1 is 1).
  if (livePlusZero(powered, out)) return null;
  return markTypedZero(powered);
}

/** The live node already prints the +0 this lattice result is. */
function livePlusZero(t: Typed, out: Node): boolean {
  const plus = (t.t === "I" && t.im === "+0") || (t.t === "R" && t.re === "+0");
  return plus && !isUnverified(out) && !isExactUnsure(out) && certifiedZeroSign(out) === 1 && cutImagOf(out) !== -1;
}

function settleAxisNeg(ast: Ast, args: Ast[], parts: Node[]): Node | null {
  if (ast.k !== "pre" || ast.name !== "neg") return null;
  const argAst = args[0];
  const argNode = parts[0];
  if (!argAst || !argNode || !finiteOperand(argNode)) return null;
  // On a key the type is the one the press wrote. A typedZero stamp from a
  // nodeTyped fallback is not that type (INV-K), and negating it prints the other sign.
  const argType = keyGuardDepth > 0 ? keyPressedType(argNode) : operandTyped(argAst, argNode);
  if (!argType) return null;
  // A live key row keeps the press path. Only a terminal whose sign is not in
  // the IEEE value is negated from the lattice, and only from the press type.
  const imagZero = argType.t === "I" && axisPart(argType.im) && (keyGuardDepth === 0 || typedZeroOf.has(argNode));
  const typedReal = typedZeroOf.has(argNode) && argType.t === "R" && axisPart(argType.re);
  if (!imagZero && !typedReal) return null;
  const negated = negTyped(argType);
  return markTypedZero(negated);
}

/**
 * A finite real added to or subtracted from a typed imaginary zero I(±0).
 * Annex G: R(x) + I(s) = C(x, s), R(x) - I(s) = C(x, -s), I(s) - R(x) = C(-x, s).
 */
function settleTypedAddSub(ast: Ast, args: Ast[], parts: Node[]): Node | null {
  if (args.length !== 2 || parts.length !== 2) return null;
  const sub = ast.k === "bin" && ast.name === "-";
  const a = parts[0] as Node;
  const b = parts[1] as Node;
  const ta = keyGuardDepth > 0 ? keyPressedType(a) : operandTyped(args[0], a);
  const tb = keyGuardDepth > 0 ? keyPressedType(b) : operandTyped(args[1], b);
  const aImag = !!ta && ta.t === "I" && axisPart(ta.im) && (typedZeroOf.has(a) || (keyGuardDepth === 0 && !isUnverified(a)));
  const bImag = !!tb && tb.t === "I" && axisPart(tb.im) && (typedZeroOf.has(b) || (keyGuardDepth === 0 && !isUnverified(b)));
  if (aImag === bImag) return null;
  const imagNode = aImag ? a : b;
  const otherNode = aImag ? b : a;
  const imagType = (aImag ? ta : tb) as { t: "I"; im: "+0" | "-0" };
  const otherAst = (aImag ? args[1] : args[0]) as Ast;
  // Intercept only when a typedZero terminal is present so live `1 - i*0` keeps its word.
  if (!typedZeroOf.has(imagNode)) return null;
  if (!finiteOperand(otherNode) || typedZeroOf.has(otherNode)) return null;
  if (keyGuardDepth > 0 && (isComplexZero(otherNode) || isNegImagComplexZero(otherNode) || keyTypes.get(otherNode) === "conflict")) return null;
  const otherType = keyGuardDepth > 0 ? (keyPressedType(otherNode) ?? nodeTyped(otherNode)) : operandTyped(otherAst, otherNode);
  if (!otherType || otherType.t !== "R") return null;
  const imNeg = sub && bImag ? imagType.im === "+0" : imagType.im === "-0";
  if (otherType.re === "+0" || otherType.re === "-0") {
    const realNeg = otherType.re === "-0";
    return signedComplexZero(sub && aImag ? !realNeg : realNeg, imNeg);
  }
  if (otherType.re !== "pos" && otherType.re !== "neg") return null;
  const realVal = sub && aImag ? userNeg(otherNode) : otherNode;
  if (isUnverified(realVal) || isExactUnsure(realVal)) return null;
  return noteCutImag(realVal, imNeg ? -1 : 1);
}

/** ln, exp, and sqrt of a typed imaginary zero I(±0), Annex G G.6.3 / G.6.4. */
function settleTypedUnary(ast: Ast, args: Ast[], parts: Node[]): Node | null {
  const fn = ast.k === "pre" ? "sqrt" : ast.k === "call" ? (UNARY_ALIAS[ast.name] ?? ast.name) : "";
  if (fn !== "ln" && fn !== "exp" && fn !== "sqrt") return null;
  const argNode = parts[0];
  if (!argNode || !typedZeroOf.has(argNode)) return null;
  const argType = keyGuardDepth > 0 ? keyPressedType(argNode) : operandTyped(args[0], argNode);
  if (!argType || argType.t !== "I" || !axisPart(argType.im)) return null;
  const imNeg = argType.im === "-0";
  if (fn === "ln") {
    const res = realInfinityImag(tLn(tZero()), imNeg);
    lnOfComplexZeroRows.add(res);
    return res;
  }
  if (fn === "exp") return noteCutImag(freshOne(), imNeg ? -1 : 1);
  return signedComplexZero(false, imNeg);
}

/** A typed real or imaginary zero times a signed real, from the lattice alone. */
function settleTypedProduct(args: Ast[], parts: Node[]): Node | null {
  if (args.length !== 2 || parts.length !== 2) return null;
  const leftZero = typedZeroOf.has(parts[0] as Node);
  const rightZero = typedZeroOf.has(parts[1] as Node);
  if (leftZero === rightZero) return null;
  const zeroNode = (leftZero ? parts[0] : parts[1]) as Node;
  const otherNode = (leftZero ? parts[1] : parts[0]) as Node;
  const zeroAst = (leftZero ? args[0] : args[1]) as Ast;
  const otherAst = (leftZero ? args[1] : args[0]) as Ast;
  const zeroType = operandTyped(zeroAst, zeroNode);
  const otherType = operandTyped(otherAst, otherNode);
  if (!zeroType || !otherType || !finiteOperand(otherNode)) return null;
  if (otherType.t !== "R" || !(axisPart(otherType.re) || otherType.re === "pos" || otherType.re === "neg")) return null;
  const product = leftZero ? mulTyped(zeroType, otherType) : mulTyped(otherType, zeroType);
  return markTypedZero(product);
}

/**
 * A quotient by a typed zero. Pure real or pure imaginary nonzero over I(±0) is
 * an exact axis infinity (Annex G G.5.1); complex numerators and 0/0 stay refused.
 */
function settleDivByTypedZero(args: Ast[], parts: Node[]): Node | null {
  const numNode = parts[0];
  const denNode = parts[1];
  if (!numNode || !denNode || !finiteOperand(numNode)) return refusedForSign(refusedLeaf());
  const denType = keyGuardDepth > 0 ? keyPressedType(denNode) : operandTyped(args[1], denNode);
  const numType =
    keyGuardDepth > 0
      ? (keyPressedType(numNode) ?? (isComplexZero(numNode) || isNegImagComplexZero(numNode) || keyTypes.get(numNode) === "conflict" ? null : nodeTyped(numNode)))
      : operandTyped(args[0], numNode);
  if (!numType || !denType) return refusedForSign(refusedLeaf());
  if (numType.t === "free" || denType.t === "free") return refusedForSign(refusedLeaf());
  if (denType.t === "I" && axisPart(denType.im)) {
    const denNeg = denType.im === "-0";
    if (numType.t === "R" && (numType.re === "pos" || numType.re === "neg")) {
      const posInf = (numType.re === "pos") === denNeg;
      return posInf ? tDiv(tI(), tZero()) : tDiv(tI(), negativeZero());
    }
    if (numType.t === "I" && (numType.im === "pos" || numType.im === "neg")) {
      const posInf = (numType.im === "pos") !== denNeg;
      return posInf ? tDiv(ONE, tZero()) : tDiv(ONE, negativeZero());
    }
  }
  const quotient = divTyped(numType, denType);
  const axis =
    (quotient.t === "I" && axisPart(quotient.im)) || (quotient.t === "R" && axisPart(quotient.re));
  if (!axis) return refusedForSign(refusedLeaf());
  const partsKnown = (t: Typed): boolean => {
    if (t.t === "R") return axisPart(t.re) || t.re === "pos" || t.re === "neg";
    if (t.t === "I") return axisPart(t.im) || t.im === "pos" || t.im === "neg";
    return false;
  };
  if (!partsKnown(numType) || !partsKnown(denType)) return refusedForSign(refusedLeaf());
  return markTypedZero(quotient);
}

/**
 * A zero the user built from a non-real factor, such as i·0, (i·0)/1 or (i·0)^1.
 * Its imaginary part is a signed zero the circuit does not track, and IEEE
 * complex arithmetic moves that sign into the real part: c·(0 ± 0i) is −0 or +0
 * for c < 0. The library sees only the shared 0 leaf, so the parser keeps the mark.
 */
const complexZeros = new WeakSet<Ast>();

/** Subset of complexZeros whose Annex G imaginary part is −0 (0/i, 0·(−i), 0−0·i). */
const negImagZeros = new WeakSet<Ast>();

/** Calls whose value at ±0 ± 0i does not depend on the imaginary zero's sign, beyond the zero itself. */
const ZERO_SAFE_CALLS = new Set(["sin", "cos", "tan", "sinh", "cosh", "tanh", "exp", "arcsin", "arccos", "arctan", "arsinh", "artanh", "sigma"]);

function literalZeroAst(ast: Ast): boolean {
  if (ast.k !== "n" || imagUnitLeaf.has(ast) || nonFiniteLeaf.has(ast)) return false;
  const v = realLeaf.get(ast);
  return v === 0;
}

function imagUnitAst(ast: Ast): boolean {
  return ast.k === "n" && imagUnitLeaf.has(ast);
}

/**
 * A sum, difference, or 0·i made only of signed zeros. Flattening one into a
 * longer sum turns C(−0, +0) into the shared +0 leaf, and ln then refuses.
 */
function signedZeroGroup(ast: Ast, depth = 0): boolean {
  // A long sum of ones is thousands of nested adds. Walking it would overflow the
  // stack the parser otherwise avoids. The signed-zero groups are a few nodes deep.
  if (depth > 6) return false;
  if (literalZeroAst(ast)) return true;
  if (ast.k === "pre" && ast.name === "neg") return signedZeroGroup(ast.arg, depth + 1);
  if (ast.k === "+" || (ast.k === "bin" && ast.name === "-")) return ast.args.length === 2 && ast.args.every((a) => signedZeroGroup(a, depth + 1));
  if (ast.k === "*") {
    return ast.args.length === 2 && ast.args.every((a) => signedZeroGroup(a, depth + 1) || imagUnitAst(a)) && ast.args.some((a) => imagUnitAst(a));
  }
  return false;
}

/** Associative + or ·, with a parenthesized signed-zero sum kept as one term. */
function flattenAssoc(ast: Ast, kind: "+" | "*"): Ast[] {
  const flat: Ast[] = [];
  const pending: Ast[] = [ast];
  while (pending.length) {
    const item = pending.pop();
    if (!item) break;
    if (item.k === kind && !(kind === "+" && item !== ast && signedZeroGroup(item))) {
      for (let i = item.args.length - 1; i >= 0; i -= 1) {
        const child = item.args[i];
        if (child) pending.push(child);
      }
    } else flat.push(item);
  }
  return flat;
}

/** The operands foldAstBuild folded for this node, flattened the same way. */
function operandsOf(ast: Ast): Ast[] {
  if (ast.k === "n") return [];
  if (ast.k === "pre") return [ast.arg];
  if (ast.k === "+" && holdsNegatedGroup(ast)) return ast.args;
  if (ast.k === "+" || ast.k === "*") return flattenAssoc(ast, ast.k);
  return ast.args;
}

/**
 * Refuse a signed zero whose sign would depend on an untracked imaginary zero,
 * and mark the zeros that carry one. Exact mode must not certify a sign that
 * another grouping or another complex algorithm gives the other way:
 * ((cos(2)·i)+0)·0, cos(2)·((i·0)/1) and (0·cos(2))/i are refused.
 */
function guardComplexZero(ast: Ast, out: Node): Node {
  foldedNodes.set(ast, out);
  if (ast.k === "n") {
    if (isComplexZero(out)) complexZeros.add(ast);
    if (isNegImagComplexZero(out)) negImagZeros.add(ast);
    return out;
  }
  const args = operandsOf(ast);
  const parts = args.map((arg) => foldedNodes.get(arg)).filter((node): node is Node => node !== undefined);
  if (parts.length !== args.length) return out;
  // Lattice result of a typed zero, before an exact-unsure IEEE node is reused (INV-T).
  const settled = settleTypedAxis(ast, args, parts, out);
  if (settled) {
    foldedNodes.set(ast, settled);
    return settled;
  }
  if (isExactUnsure(out)) return out;
  const tainted = args.map((arg) => complexZeros.has(arg));
  const anyTainted = tainted.some(Boolean);
  if (isUnverified(out)) {
    // The library refuses a zero times a factor whose sign it does not follow. When every factor is
    // a verified finite the Annex G types follow, the product is the imaginary zero those types give.
    if (
      ast.k === "*" &&
      parts.every((part) => !isUnverified(part) && !isExactUnsure(part) && !dependsOnUnverified(part) && !mayBeInfinite(part) && realInfinitySign(part) === null && recordedDirection(part) === null) &&
      parts.some((part) => certifiedZeroSign(part) !== null)
    ) {
      const followed = followedImagZero(chainTyped(ast, "*"), true);
      if (followed !== null) {
        const marked = markTypedZero({ t: "I", im: followed }) ?? markFollowedImagZero(followed);
        foldedNodes.set(ast, marked);
        return marked;
      }
    }
    // A terminalZero product built from a complex zero (e.g. (-10^309)*(0*i)) is not
    // a real ±0: drop the terminalZero mark by returning a fresh unverified node.
    if (terminalZeroSign(out) !== null && (anyTainted || parts.some((part) => nonRealFactor(part)))) {
      taintCount += 1;
      return markUnverified(input({ re: Number.NaN, im: Number.NaN }, `unverified-from:${taintCount}`));
    }
    return out;
  }
  const zero = (node: Node) => certifiedZeroSign(node);
  const outZero = zero(out) !== null;
  if (isImagAxisZero(out)) return out;
  // The raw word can hand back a leaf shared by value, or an operand a stack row
  // still holds. The refusal goes on a copy, so it stays with this result.
  const refuse = (node: Node) => {
    // The zero's sign is refused, so no word is offered: the gates read it as a real and print an infinity or 0.
    if (node.type === "input") return refusedForSign(markUnverified(freshInput(node.value, node.label)));
    if (!parts.includes(node)) return refusedForSign(markUnverified(node));
    taintCount += 1;
    return refusedForSign(markUnverified(input({ re: Number.NaN, im: Number.NaN }, `unverified-from:${taintCount}`)));
  };
  // i − i is the imaginary 0i on a leaf that reads as a real 0.
  const imagZeroAt = (k: number): boolean => zero(parts[k] as Node) !== null && typedOf.get(args[k] as Ast)?.t === "I";
  if (ast.k === "*") {
    const touched = anyTainted || parts.some((part, k) => nonRealFactor(part) || imagZeroAt(k));
    // The product word can print a zero that is not a certified leaf, so any certified zero factor counts.
    const hasZero = outZero || parts.some((part) => zero(part) !== null);
    if (!hasZero || !touched || parts.some((part) => mayBeInfinite(part))) return out;
    // An imaginary zero the Annex G types follow end to end ((−1)·(i·0) is the imaginary −0i) is no
    // algorithm's or grouping's to move: a real times an imaginary is imaginary, with no promotion.
    const followedOrRefuse = (): Node => {
      const followed = followedImagZero(chainTyped(ast, "*"), outZero);
      if (followed !== null) {
        const marked = markTypedZero({ t: "I", im: followed }) ?? markFollowedImagZero(followed);
        foldedNodes.set(ast, marked);
        return marked;
      }
      return refuse(parts.slice(1).reduce((acc, part) => rawMul(acc, part), parts[0] as Node));
    };
    // (+0+0i)·i is −0+(+0)i (Annex G G.5.1), and (±0i)·(±0i) is −0. A real +0·i is +0i.
    // All fold to the shared +0 leaf, so a complex zero times ±i or another complex zero
    // must not certify that leaf.
    const taintedZeros = parts.filter((part, k) => tainted[k] === true && zero(part) !== null).length;
    if (
      (taintedZeros >= 1 && parts.some((part) => unitImagFactor(part) !== 0 || lowerImagFactor(part))) ||
      taintedZeros >= 2
    ) {
      return followedOrRefuse();
    }
    // +0 times positive reals and at most one ±i is +0 in every grouping and algorithm.
    // A marked zero times −i is not: −i is −0 − i, and −0 − (±0) is either zero.
    let units = 0;
    const plain = parts.every((part, k) => {
      const z = zero(part);
      if (z !== null) return z === 1;
      const unit = unitImagFactor(part);
      if (unit !== 0) {
        units += 1;
        return units <= 1 && (unit === 1 || !tainted.some((t, j) => t && j !== k));
      }
      // A pure imaginary below the axis, such as 1/i or cos(2)·i, beside an unmarked +0.
      if (lowerImagFactor(part)) {
        units += 1;
        return units <= 1 && !anyTainted;
      }
      return positiveRealFactor(part);
    });
    if (!plain) {
      // Only i − i brought us here: the product can be a shared node, so a fresh leaf is refused.
      if (!anyTainted && !parts.some((part) => nonRealFactor(part))) return refusedLeaf();
      return followedOrRefuse();
    }
    complexZeros.add(ast);
    if (parts.some((part) => unitImagFactor(part) === -1 || lowerImagFactor(part)) || args.some((arg) => negImagZeros.has(arg))) {
      negImagZeros.add(ast);
    }
    return out;
  }
  if (ast.k === "bin" && ast.name === "/") {
    const [a, b] = parts as [Node, Node];
    // Dividing by a zero that carries an imaginary sign: the infinity's direction is not tracked.
    if (tainted[1]) return refuse(rawDiv(a, b));
    if (zero(a) === null || mayBeInfinite(b)) return out;
    // A denominator not certified real can carry a signed zero part: 0/(−i) is −0 or +0 by algorithm.
    if (!tainted[0] && (b.type === "var" || realFactor(b))) return out;
    // +0 over i is +0−0i (Annex G), and a marked +0 over a positive real keeps its mark. Anything else
    // depends on the imaginary zero or on the division algorithm: (−0)/i and 0/(−i).
    // The quotient word printed 0/i as −0, so the +0 leaf is returned here, tagged as −0i.
    const overI = zero(a) === 1 && !tainted[0] && unitImagFactor(b) === 1;
    if (!overI && !(zero(a) === 1 && positiveRealFactor(b))) {
      const [num, den] = args.map((arg) => (typedOf.get(arg) ?? FREE)) as [Typed, Typed];
      const followed = followedImagZero(divTyped(num, den), outZero);
      if (followed !== null) {
        const marked = markTypedZero({ t: "I", im: followed }) ?? markFollowedImagZero(followed);
        foldedNodes.set(ast, marked);
        return marked;
      }
      return refuse(rawDiv(a, b));
    }
    complexZeros.add(ast);
    if (overI || negImagZeros.has(args[0] as Ast)) negImagZeros.add(ast);
    return overI ? tZero() : out;
  }
  const negReal = (a: Ast | undefined): boolean => {
    const t = a ? typedOf.get(a) : undefined;
    return !!t && t.t !== "free" && reOf(t) === "-0";
  };
  // A call on a zero whose leaf reads the wrong real sign: −(i·0) is the imaginary
  // −0i on a −0 leaf, and i·0 − 0 is −0 + 0i on a +0 leaf. ln of the first gave
  // +πi, and asin of the second printed 0 for −0.
  if (ast.k === "call" && parts.length === 1 && (outZero || ast.name === "ln" || ast.name === "log")) {
    const z = zero(parts[0] as Node);
    // A fresh leaf: the result is often a shared program node, such as the 0 itself.
    if ((z === -1 && imagZeroAt(0)) || (z === 1 && negReal(args[0]))) return refusedLeaf();
  }
  // A call on an imaginary or complex zero that folded to the shared 0 leaf (acos(1 − 0·i) is +0 + 0i, atan(i − i)) is a complex
  // zero all the same: marked like atan(0·i)'s, so a later product, ln or power does not read the real 0.
  if (!anyTainted && outZero && ast.k === "call" && parts.length === 1 && ZERO_SAFE_CALLS.has(UNARY_ALIAS[ast.name] ?? ast.name)) {
    const argType = typedOf.get(args[0] as Ast);
    if (argType && (argType.t === "I" || argType.t === "C") && (zeroSign(imOf(argType)) || zeroSign(reOf(argType)))) {
      complexZeros.add(ast);
      return out;
    }
  }
  if (!anyTainted) return out;
  if (ast.k === "bin" && ast.name === "^") {
    // An unsigned zero raised to a complex zero (e.g. (1/(inf*i))^(i*0)) is NaN, not 1.
    if (tainted[1] && isUnsignedZero(parts[0] as Node)) return refuseUnsignedZero(parts[1] as Node);
    // A marked zero to a power that is still a zero keeps the mark; 1/z or a branch of z does not.
    if (outZero) {
      complexZeros.add(ast);
      if (negImagZeros.has(args[0] as Ast)) negImagZeros.add(ast);
    } else if (!tainted[0]) return out;
    else if (!isZeroExponent(parts[1] as Node) && zero(parts[1] as Node) === null) return refuse(rawMul(ONE, out));
    return out;
  }
  // ln(+0 ± 0i) is −∞ ± 0i either way; ln(−0 ± 0i) is −∞ ± πi.
  const lnOfPlusZero = (ast.k === "call" && (ast.name === "ln" || ast.name === "log") && parts.length === 1 && zero(parts[0] as Node) === 1);
  // ln(−0 − 0i) is −∞ − πi. The argument is a signed input, not an untracked zero.
  const arg0 = parts[0];
  const signedLn =
    ast.k === "call" &&
    (ast.name === "ln" || ast.name === "log") &&
    arg0?.type === "input" &&
    (arg0.value.re === 0 || Object.is(arg0.value.re, -0)) &&
    (arg0.value.im === 0 || Object.is(arg0.value.im, -0));
  const alias = ast.k === "call" ? (UNARY_ALIAS[ast.name] ?? ast.name) : "";
  if (ast.k === "call" && !ZERO_SAFE_CALLS.has(ast.name) && !(alias === "arccos" && !outZero) && !lnOfPlusZero && !signedLn) return refuse(rawMul(ONE, out));
  if (outZero) {
    complexZeros.add(ast);
    // A signed complex input already stores Im ±0. The subtraction heuristic
    // would mark every C − R as Im −0 and flip ln(C(+0, +0) − (−0)).
    const explicitImag =
      out.type === "input" &&
      (out.value.im === 0 || Object.is(out.value.im, -0)) &&
      (isComplexZero(out) || isNegImagComplexZero(out));
    if (explicitImag) {
      if (isNegImagComplexZero(out) || Object.is(out.value.im, -0)) negImagZeros.add(ast);
    } else if (
      (ast.k === "bin" && ast.name === "-" && (tainted[1] || negImagZeros.has(args[0] as Ast))) ||
      args.some((arg) => negImagZeros.has(arg))
    ) {
      negImagZeros.add(ast);
    }
  }
  return out;
}

/**
 * The node carries the complex-zero mark out of its expression. Shared zero nodes
 * (−0 input or the integer 0 program) are copied first so the mark never poisons
 * later literals in the same circuit.
 */
function keepComplexZero(ast: Ast, node: Node): Node {
  if (!complexZeros.has(ast) || certifiedZeroSign(node) === null) return node;
  let copy: Node;
  if (node.type === "input") {
    copy = freshInput(node.value, node.label);
  } else if (node.type === "eml") {
    copy = freshE(node.a, node.b);
    learn(copy, factsOf(node));
  } else {
    copy = node;
  }
  markComplexZero(copy);
  if (negImagZeros.has(ast)) markNegImagComplexZero(copy);
  return copy;
}

/** Rows built on a sqrt of an infinity: their real zero can be −0 where the type says I (−sqrt(−∞) is −0 − ∞i). */
const sqrtOfInfinity = new WeakSet<Node>();

/**
 * A finite number over an infinity is a zero whose parts take signs from Annex G's quotient
 * (−0 + 0i for π / (−sqrt(ln 0))). Where the type does not follow both signs, the zero prints
 * the same either way, so it is refused rather than shown as 0.
 */
function unfollowedZero(t: Typed, node: Node, denominator?: Typed, sqrtRead = false): boolean {
  if (certifiedInfQuotient(node) || isImagAxisZero(node)) return false;
  if (t.t === "free") return false;
  // A denominator whose real part is a signed infinity: the zero's parts follow it, as the typed 1/ln(0 · i) does.
  if (denominator?.t === "C" && (denominator.re === "neg" || denominator.re === "pos") && t.t === "C") return false;
  const part = (p: string): boolean => p === "+0" || p === "-0";
  const followed = t.t === "R" ? part(t.re) : t.t === "I" ? !(denominator !== undefined && (denominator.t === "C" || sqrtRead)) : part(t.re) && part(t.im);
  if (followed) return false;
  const v = readingOf(node);
  return !!v && v.re === 0 && v.im === 0 && !isUnverified(node);
}

/**
 * A zero that came from a finite non-real number over an infinity, whose parts' signs the types
 * did not follow ((1+i)/(−∞) is −0 − 0i, i·∞ over it moves them again): it prints one sign for
 * both, so it is refused. A nonzero value built on such a zero has no sign to read, and stays.
 */
function refusedUnfollowedZero(t: Typed, node: Node): Node | null {
  if (certifiedInfQuotient(node) || isImagAxisZero(node)) return null;
  if (!unfollowedInfinityQuotient || isUnverified(node) || isExactUnsure(node)) return null;
  if (t.t === "C" && !unfollowedPart(t.re) && !unfollowedPart(t.im)) return null;
  if (t.t !== "C" && t.t !== "free") return null;
  const v = readingOf(node);
  return v && v.re === 0 && v.im === 0 ? refusedLeaf() : null;
}

/**
 * A certified zero whose Annex G type has a −0 real part with a zero imaginary part
 * ((−i)·0 + (−0) is −0 − 0i, (i·0) − 0 is −0 + 0i): the circuit's zero leaf reads +0, so
 * the value is moved onto a fresh −0 leaf, with the marks the zero already had.
 */
function withNegRealZero(t: Typed, node: Node): Node {
  if (t.t !== "C" || t.re !== "-0" || (t.im !== "+0" && t.im !== "-0")) return node;
  if (isUnverified(node) || isExactUnsure(node) || dependsOnUnverified(node) || certifiedZeroSign(node) !== 1) return node;
  const copy = freshInput({ re: -0, im: t.im === "-0" ? -0 : 0 }, "-0");
  if (isComplexZero(node)) markComplexZero(copy);
  if (isNegImagComplexZero(node)) markNegImagComplexZero(copy);
  return copy;
}

/** Rows with an i in them. */
const withI = new WeakSet<Node>();

/**
 * A power of a non-real infinity, or a product of infinities with anything non-real among its
 * factors, is refused: ((−i)/0)^0.5 printed ∞ for ∞ − ∞i, and (0 + ∞i)² −∞ for −∞ + NaN·i.
 */
function nonRealInfinityBuilt(fn: string, args: Node[], typeOf: (k: number) => Typed["t"] | undefined): boolean {
  if (fn === "pow" || fn === "sqr") {
    const base = args[0] as Node;
    if (!holdsInfinity(base) || plainRealInf(base, typeOf(0))) return false;
    // A negative integer power of a recorded directed infinity is a proved Annex G zero as the whole answer.
    return !(fn === "pow" && recoverableDirectedOp("pow", args, typeOf));
  }
  if (fn !== "mul" || args.filter(holdsInfinity).length < 2) return false;
  return args.some((a, k) => {
    const t = typeOf(k);
    if (a === tI() || withI.has(a) || t === "C" || t === "I") return true;
    return readingOf(a)?.im !== 0;
  });
}

/** A float reading that is surely not zero; cancellation dust counts as zero. */
const nonzeroRead = (n: Node): boolean => {
  const v = readingOf(n);
  return !!v && Math.hypot(v.re, v.im) > 1e-6;
};

function noteRoots(fn: string, args: Node[], out: Node): void {
  if (sharedRow(out)) return;
  if (args.some((arg) => arg === tI() || withI.has(arg))) withI.add(out);
  const [a, b] = args as [Node, Node | undefined];
  // 0/(−i) + 0 as a word read ln of it as −∞ + πi/2: a zero quotient by something with an i offers no word.
  const over = fn === "div" ? b : fn === "inv" ? a : undefined;
  if (over && (over === tI() || withI.has(over)) && !nonzeroRead(fn === "div" ? a : ONE)) wordSuspect.add(out);
}

/**
 * The parser's two operand guards, for a stack key: a refused operand refuses the
 * result, and a zero with untracked signed parts keeps its mark or refuses.
 * Without them i, 0, ×, cos(2), × certified what the typed product refuses.
 */
export function guardKey(name: string, args: Node[], out: Node): Node {
  keyGuardDepth += 1;
  try {
    const fn = UNARY_ALIAS[name] ?? name;
    if (args.some((arg) => offAxisRefused.has(arg) || recoveredZeros.has(arg)) || zeroFromOffAxis(fn, args)) return refusedOffAxis();
    if (keyCutUnread(name, args)) return refusedForSign(refusedLeaf());
    const built = guardKeyNow(name, args, out);
    noteKeyImag(args, built);
    const types = args.map((arg) => nodeTyped(arg));
    const row = guardLossy(name, args, types, guardKeyAsin(name, args, types, built));
    noteOffAxis(fn, args, row);
    noteSuspect(args, row);
    if (keySumZeroUnproved(fn, args, row)) return refusedForSign(refusedLeaf());
    if (nonRealInfinityBuilt(fn, args, (k) => nodeTyped(args[k] as Node).t)) return refusedOffAxis();
    if (dividesByInfinity(fn, args, (k) => nodeTyped(args[k] as Node).t)) {
      if (!recoverableDirectedOp(fn, args, (k) => nodeTyped(args[k] as Node).t)) return refusedOffAxis();
      // guardKeyNow may replace a live I(−0) leaf with a refused typed-zero terminal (0/i). The library
      // quotient already holds the Annex G signs, so the whole-answer row keeps that leaf.
      const kept = recoveredZeroSound(fn, args, row) ? row : recoveredZeroSound(fn, args, out) ? out : null;
      if (!kept) return refusedOffAxis();
      return markRecoveredZero(kept);
    }
    if ((fn === "ln" || fn === "log") && args.some((arg) => {
      const t = nodeTyped(arg);
      // cos(i)·0 is C(+0, ?): the real zero is proved and the imag sign is not. A quotient such as 0/√(−1)+0 is C(?, ?), and ln of it stays −∞.
      const imagUnproved = t.t === "C" && t.re === "+0" && t.im !== "+0" && t.im !== "-0";
      return unprovedLnZeros.has(arg) || lnZeroUnproved(t, arg, row, withI.has(arg) || (keyImag.has(arg) && imagUnproved));
    })) return refusedForSign(refusedLeaf());
    return row;
  } finally {
    keyGuardDepth -= 1;
  }
}

/** (−0) + (0/√−1) printed −0 on the keys: a −0 sum of a complex zero whose real sign is not followed. */
function keySumZeroUnproved(fn: string, args: Node[], row: Node): boolean {
  if ((fn !== "add" && fn !== "sub") || row.type !== "input" || !Object.is(row.value.re, -0) || row.value.im !== 0) return false;
  return args.some((arg) => {
    if (!isComplexZero(arg)) return false;
    const t = nodeTyped(arg);
    return t.t === "C" && t.re === "?";
  });
}

function guardKeyNow(name: string, args: Node[], out: Node): Node {
  const leaves: Ast[] = args.map((node) => ({ k: "n", node }));
  const [first, second] = leaves as [Ast, Ast];
  let ast: Ast =
    name === "add" ? { k: "+", args: leaves }
    : name === "mul" ? { k: "*", args: leaves }
    : name === "sub" ? { k: "bin", name: "-", args: [first, second] }
    : name === "div" ? { k: "bin", name: "/", args: [first, second] }
    : name === "pow" ? { k: "bin", name: "^", args: [first, second] }
    : name === "minus" ? { k: "pre", name: "neg", arg: first }
    : { k: "call", name, args: leaves };
  for (let k = 0; k < args.length; k += 1) {
    guardComplexZero(leaves[k] as Ast, args[k] as Node);
    if (zeroPartInfinityRows.has(args[k] as Node)) zeroPartInfinity.add(leaves[k] as Ast);
    typedOf.set(leaves[k] as Ast, nodeTyped(args[k] as Node));
    // A row that is a real infinity enters the typed sums as ∞ (infiniteTyped).
    const inf = infiniteLeaf(args[k] as Node);
    if (inf) {
      infParts.set(leaves[k] as Ast, inf.parts);
      // A root of an infinity is +0 + ∞i, not a pure imaginary: its real part is a zero of a sign no row follows.
      typedOf.set(leaves[k] as Ast, sqrtOfInfinity.has(args[k] as Node) && inf.typed.t === "I" ? { t: "C", re: "?", im: inf.typed.im } : inf.typed);
    }
    // −∞ + 0i from the ln of a complex zero, and what is built on it, is a complex infinity: not the real one its sign suggests.
    if (complexInfiniteRows.has(args[k] as Node)) typedOf.set(leaves[k] as Ast, UNKNOWN_C);
  }
  // x² and 1/x are arithmetic, followed as the typed x^2 and 1/x are: as calls their
  // rows lost the zero sign, and sqrt of 1/(−4 + 0·i) read 0.5i for −0.5i.
  if (name === "sqr" || name === "inv") {
    const node = name === "sqr" ? integerNode(2) : ONE;
    const constant: Ast = { k: "n", node };
    guardComplexZero(constant, node);
    typedOf.set(constant, { t: "R", re: "pos" });
    ast = name === "sqr" ? { k: "bin", name: "^", args: [first, constant] } : { k: "bin", name: "/", args: [constant, first] };
  }
  // The typed guards for a cut read past an overflowed float, and for a power of a complex infinity (foldAstBuild).
  if (args.length === 1 && CUT_FNS.has(UNARY_ALIAS[name] ?? name) && unresolvedImagBank(UNARY_ALIAS[name] ?? name, typedOf.get(first), args[0] as Node)) return refusedForSign(refusedLeaf());
  if (name === "pow" && args.length === 2 && complexInfiniteExponent(args[0] as Node, second, args[1] as Node)) return refusedForSign(refusedLeaf());
  // x^0 is 1 even when the exponent's sign was refused (foldAstBuild).
  const taken = name === "pow" && isZeroExponent(args[1] as Node) ? out : refuseFrom(args, out);
  const guarded = guardComplexZero(ast, taken);
  // A finite number over ln of an imaginary zero is a zero whose imaginary part takes its sign from the
  // infinity's direction (1/(−∞ − 0i) is −0 + 0i), which a row does not carry: it is marked, so a later
  // sum or root that reads that sign refuses, as the typed 1/ln(i·0) does.
  if ((name === "div" || name === "inv") && !isUnverified(guarded) && certifiedZeroSign(guarded) !== null && lnOfComplexZeroRows.has(args[args.length - 1] as Node)) {
    complexZeros.add(ast);
  }
  // A call on an imaginary or complex zero that folded to the shared 0 leaf (atan(i − i)) is a complex zero all the same: its
  // own copy carries the mark, as atan(0·i)'s does, so a later ln or power does not read it as the real 0.
  if (ast.k === "call" && args.length === 1 && ZERO_SAFE_CALLS.has(UNARY_ALIAS[ast.name] ?? ast.name) && !isUnverified(guarded) && !isExactUnsure(guarded) && certifiedZeroSign(guarded) !== null) {
    const argType = typedOf.get(first);
    if (argType && (argType.t === "I" || argType.t === "C") && (zeroSign(imOf(argType)) || zeroSign(reOf(argType)))) complexZeros.add(ast);
  }
  // i − i is the imaginary 0i on the shared 0 leaf: its own copy carries the mark, as the typed i − i does through imagZeroAt.
  if ((name === "add" || name === "sub") && !isUnverified(guarded) && !isExactUnsure(guarded) && certifiedZeroSign(guarded) !== null) {
    const l = typedOf.get(first);
    const r = typedOf.get(second);
    if (l && r && l.t === "I" && r.t === "I") {
      const sum = cancelledZeros(addTyped(l, name === "sub" ? negTyped(r) : r), ast, [l, r]);
      if (sum.t === "I" && (sum.im === "+0" || sum.im === "-0")) complexZeros.add(ast);
    }
  }
  const kept = keepComplexZero(ast, guarded);
  // An arithmetic key on a complex row keeps the imaginary zero's sign on the
  // row it pushes, the way a typed expression's parts do (stampLeaving).
  unfollowedInfinityQuotient = false;
  infiniteTimesZeroPart = false;
  const typed = typedHere(ast, kept);
  const directedRecovery = recoverableDirectedOp(UNARY_ALIAS[name] ?? name, args, (k) => nodeTyped(args[k] as Node).t);
  // The zero over ln of an imaginary zero has parts whose signs are not followed: its row keeps no real type.
  const noted = complexZeros.has(ast) && lnOfComplexZeroRows.has(args[args.length - 1] as Node) && (name === "div" || name === "inv") && certifiedZeroSign(kept) !== null ? UNKNOWN_C : typed;
  // A sum or difference with that zero keeps an imaginary part whose sign nothing follows: the row would read as a real.
  if ((name === "add" || name === "sub") && args.some((arg) => lnOfZeroQuotients.has(arg) && !isUnverified(arg)) && !isUnverified(kept)) return refusedForSign(refusedLeaf());
  // A negated imaginary zero is an imaginary −0i with real part +0, not the −0 leaf's; a row's type can come from a folded complex operand ((i − i)·(2 − 0i)), so the press is refused.
  // Only a negation: a quotient by a row can be complex (x − 0·i folds to x's node), a complex zero whose parts the type does not follow.
  // A quotient's divisor can be complex, so its imaginary zero is not followed: the −0 leaf would print the wrong real part, and the row is refused.
  if ((name === "div" || name === "inv" || (name === "minus" && quotientRows.has(args[0] as Node))) && typed.t === "I" && (typed.im === "+0" || typed.im === "-0") && imaginaryZeroOnNegativeLeaf(kept)) return refusedForSign(refusedLeaf());
  if (name === "minus" && typed.t === "I" && (typed.im === "+0" || typed.im === "-0") && imaginaryZeroOnNegativeLeaf(kept)) return refusedForSign(refusedLeaf());
  // The type says the real part is +0 where the node prints −0 ((−0) − (−0 + 0i)): not followed, refused.
  if (printsNegativeForPositiveZero(typed, kept)) return refusedForSign(refusedLeaf());
  // A product of an infinity (or of a finite value built on one, atan(∞) = π/2) with a complex zero, or a quotient of one by it: the row
  // keeps no mark for the zero's parts, so a later negation, square or difference would read a real zero, and the infinity's direction
  // is not followed. The typed expression refuses these (an infinity beside a zero part).
  const zeroPartRow = (x: Node): boolean => {
    const t = nodeTyped(x);
    return isComplexZero(x) || (t.t === "I" && zeroSign(t.im)) || (t.t === "C" && (zeroSign(t.re) || zeroSign(t.im)));
  };
  const builtOnInfinity = (x: Node): boolean => !isUnverified(x) && (mayBeInfinite(x) || infiniteRows.has(x) || infiniteOrigin.has(x) || infiniteLeaf(x) !== null);
  if (!isUnverified(out) && args.length === 2 && ((name === "mul" && (builtOnInfinity(args[0] as Node) && zeroPartRow(args[1] as Node) || builtOnInfinity(args[1] as Node) && zeroPartRow(args[0] as Node))) || (name === "div" && builtOnInfinity(args[0] as Node) && zeroPartRow(args[1] as Node)))) return refusedForSign(refusedLeaf());
  // A quotient by the ln of a complex zero (−∞ ± 0i or −∞ ± πi): a finite number over it is a zero whose parts take their signs from
  // Annex G's complex quotient (0/ln(i − i) is +0 − 0i), which the typed expression refuses and a row does not carry.
  const denominatorRow = name === "div" ? (args[1] as Node) : name === "inv" ? (args[0] as Node) : undefined;
  if (denominatorRow && !isUnverified(denominatorRow) && (lnOfComplexZeroRows.has(denominatorRow) || complexInfiniteRows.has(denominatorRow))) return refusedForSign(refusedLeaf());
  // The same infinity over a zero: (ln(0·i)/(−0))·(−1) printed −∞, which the typed expression refuses.
  if (name === "div" && !isUnverified(args[0] as Node) && lnOfComplexZeroRows.has(args[0] as Node) && certifiedZeroSign(args[1] as Node) !== null) return refusedForSign(refusedLeaf());
  // C99 Annex G: cpow(0, ±0i) is NaN. A complex zero exponent whose signs are not followed is one too:
  // exp((−0/√−4)^(exp(−3i)·0) + ln 0) printed 0.
  // The exponent may be a zero whose own signs were refused: it is not known to be real.
  const exponentZero = (x: Node): boolean => {
    if (isUnverified(x)) return isZeroExponent(x) && typedZeroOf.get(x)?.t !== "R";
    const t = nodeTyped(x);
    const v = readingOf(x);
    return t.t === "C" && !!v && v.re === 0 && v.im === 0;
  };
  if (name === "pow" && args.length === 2 && exponentZero(args[1] as Node) && isZeroOrBadBase(undefined, args[0])) return refusedForSign(refusedLeaf());
  // A quotient by a row built on an infinity that is not itself a real or directed infinity (atan(−∞) = −π/2, tan(i∞) = +0 + i): the
  // numerator's zero imaginary part or real sign meets a zero part the row does not carry (ln((2 + 0i)/atan(−∞)) has im −π), so the
  // quotient's signed parts are not followed. A real finite denominator (atan(±∞) = ±π/2) with a numerator whose parts are both nonzero
  // ((1+i)/atan(±∞)), or a positive real denominator with a C(pos, +0) numerator ((1+0*i)/atan(10^400)), has no unfollowed sign flip.
  if ((name === "div" || name === "inv") && !isUnverified(out) && (args[args.length - 1] as Node) && !isUnverified(args[args.length - 1] as Node) && infiniteOrigin.has(args[args.length - 1] as Node) && realInfinitySign(args[args.length - 1] as Node) === null && infiniteLeaf(args[args.length - 1] as Node) === null && !mayBeInfinite(args[args.length - 1] as Node)) {
    const denRow = args[args.length - 1] as Node;
    const denType = nodeTyped(denRow);
    const numType = name === "div" ? nodeTyped(args[0] as Node) : undefined;
    const denVal = readingOf(denRow);
    const denRb = realBounds(denRow);
    const atanArgPos = meaningsOf(denRow).some((m) => m.fn === "atan" && (() => { const at = nodeTyped(m.arg); return at.t === "R" && at.re === "pos"; })());
    const denPos = (denType.t === "R" && denType.re === "pos") || atanArgPos || (!!denVal && Number.isFinite(denVal.re) && denVal.im === 0 && denVal.re > 1) || (!!denRb && denRb.lo > 1 && imaginaryPartZero(denRow));
    const denNeg = (denType.t === "R" && denType.re === "neg") || (!!denVal && Number.isFinite(denVal.re) && denVal.im === 0 && denVal.re < -1) || (!!denRb && denRb.hi < -1 && imaginaryPartZero(denRow));
    const denReal = denType.t === "R" || (cutImagOf(denRow) === null && (denPos || denNeg) && numType?.t === "C" && finiteSigned(numType.re) && finiteSigned(numType.im));
    const safeRealDen =
      denReal &&
      (name === "inv" ||
        numType?.t === "R" ||
        (numType?.t === "C" && finiteSigned(numType.re) && finiteSigned(numType.im)) ||
        (numType?.t === "C" && numType.re === "pos" && numType.im === "+0" && denPos));
    if (!safeRealDen) return refusedForSign(refusedLeaf());
  }
  // A call on an infinity over a non-real number, and ln or sqrt of a negative value built on sin, cos or cosh beside an imaginary
  // zero (sin(−2 + 0i) is −0.91 − 0i): the row does not carry the direction or the zero's sign. The typed expression refuses these.
  if (args.length === 1 && ast.k === "call" && directedQuotientRows.has(args[0] as Node)) return refusedForSign(refusedLeaf());
  if ((name === "ln" || name === "log" || name === "sqrt") && args.length === 1 && unfollowedImagRows.has(args[0] as Node) && !isUnverified(args[0] as Node)) {
    const v = readingOf(args[0] as Node);
    if (v && v.re < 0 && v.im === 0) return refusedForSign(refusedLeaf());
  }
  // exp of the ln of a −0 or a complex zero (−∞ + πi) is a zero with signed parts the row does not carry (exp(−∞ + πi) = −0 + 0i).
  if ((UNARY_ALIAS[name] ?? name) === "exp" && args.length === 1 && negativeLnRows.has(args[0] as Node)) return refusedForSign(refusedLeaf());
  // A reciprocal or quotient of a trig zero (1/sin(π)): its sign is not followed (holdsTrigZero).
  const exponent = name === "pow" ? provenInteger(args[1] as Node) : undefined;
  if ((name === "div" && trigZeroRows.has(args[1] as Node)) || (name === "inv" && trigZeroRows.has(args[0] as Node)) || (name === "pow" && trigZeroRows.has(args[0] as Node) && exponent !== undefined && exponent < BigInt(0))) return refusedForSign(refusedLeaf());
  // A reciprocal of a real zero built from i (1/(exp(iπ)+1)): the cancelled parts are a complex zero, not the real 0 of 1−1.
  const cancelledDen = name === "div" ? (args[1] as Node) : name === "inv" ? (args[0] as Node) : name === "pow" && exponent !== undefined && exponent < BigInt(0) ? (args[0] as Node) : undefined;
  if (cancelledDen && !isUnverified(cancelledDen) && certifiedZeroSign(cancelledDen) !== null && (cancelledComplexZeroRows.has(cancelledDen) || (keyImag.has(cancelledDen) && nodeTyped(cancelledDen).t !== "I"))) return refusedForSign(refusedLeaf());
  if (infiniteTimesZeroPart) return refusedForSign(refusedLeaf());
  const carriesZero = zeroPartInfinity.has(ast);
  // A product of such a row with an infinity: the zero part times ∞ is NaN.
  const alias = UNARY_ALIAS[name] ?? name;
  const marked = args.some((x) => zeroPartRows.has(x));
  if (name === "mul" && args.length === 2) {
    const [x, y] = args as [Node, Node];
    const infinite = (n: Node): boolean => mayBeInfinite(n) || sqrtOfInfinity.has(n) || infiniteLeaf(n) !== null;
    if ((zeroPartRows.has(x) && infinite(y)) || (zeroPartRows.has(y) && infinite(x))) return refusedLeaf();
    // A root of an infinity is a zero part beside an infinite one: times another infinity it is NaN in Annex G.
    // (Two roots of infinities are two imaginary types: their product is the real −∞, as the check on sqrt(−inf)·sqrt(−inf) has it.)
    // The ln of a complex zero (−∞ + 0i) is the same shape as a root of an infinity.
    // (Two roots are refused before this, in rootTimesInfinity.)
    if ((sqrtOfInfinity.has(x) && !sqrtOfInfinity.has(y) && infinite(y)) || (sqrtOfInfinity.has(y) && !sqrtOfInfinity.has(x) && infinite(x)) || (lnOfComplexZeroRows.has(x) && infinite(y)) || (lnOfComplexZeroRows.has(y) && infinite(x))) return refusedLeaf();
  }
  // A zero over a root of an infinity (2/(0 + ∞i) is +0 − 0i): both parts are signed, and no row follows them.
  if ((name === "div" || name === "inv") && sqrtOfInfinity.has(args[args.length - 1] as Node) && !directedRecovery && !isUnverified(kept) && !isExactUnsure(kept)) return refusedForSign(refusedLeaf());
  const refusedZero = refusedUnfollowedZero(typed, kept);
  if (refusedZero) return refusedForSign(refusedZero);
  // A zero sign the guard refused is not one a copied word can read.
  if (isUnverified(kept) && !isUnverified(taken)) refusedForSign(kept);
  // An infinite row with a −0 imaginary part (ln(0) − 0·i) has no node of its own to hold that type: refused.
  if (infParts.has(ast) && typed.t === "C" && typed.im === "-0" && typed.re !== "pos" && mayBeInfinite(kept) && !isUnverified(kept) && realInfinitySign(kept) === null) return refusedLeaf();
  if ((name === "div" || name === "inv") && !directedRecovery && args.some((x) => mayBeInfinite(x) || infiniteRows.has(x)) && unfollowedZero(typed, kept, name === "div" ? typedOf.get(second) : undefined, sqrtOfInfinity.has(args[1] as Node))) return refusedLeaf();
  // A row's type is read from its operands' rows, which keep less than the parser's own: a −0 real
  // zero is not moved onto a leaf here (it was wrong for (i − i) + i·0), the press is refused.
  if (withNegRealZero(typed, kept) !== kept) return refusedForSign(refusedLeaf());
  // A zero from an infinity operand whose type no rule followed: its signs print as 0 by chance.
  if (!directedRecovery && (typed.t === "free" || (typed.t === "C" && (unfollowedPart(typed.re) || unfollowedPart(typed.im)))) && ast.k !== "call" && args.some((x) => mayBeInfinite(x) || sqrtOfInfinity.has(x)) && !args.every((x) => (!mayBeInfinite(x) && !sqrtOfInfinity.has(x)) || realInfinitySign(x) !== null) && !isUnverified(kept)) {
    const v = readingOf(kept);
    if (v && v.re === 0 && v.im === 0) return refusedForSign(refusedLeaf());
  }
  if (!directedRecovery && typed.t === "R" && typed.re === "-0" && !isUnverified(kept) && !isExactUnsure(kept)) {
    const v = readingOf(kept);
    if (v && Object.is(v.re, 0) && v.im === 0) return refusedForSign(refusedLeaf());
  }
  // A zero with a −0 part that no leaf can hold prints 0 ((exp(−800)/(i·∞))·(−1 − i) is −0 + 0i).
  if (!directedRecovery && typed.t === "C" && (typed.re === "-0" || typed.im === "-0") && (typed.re === "+0" || typed.re === "-0") && (typed.im === "+0" || typed.im === "-0") && !isUnverified(kept)) {
    const v = readingOf(kept);
    if (v && v.re === 0 && v.im === 0) return refusedForSign(refusedLeaf());
  }
  const pushed = ast.k === "call" ? kept : ownRow(typed, stampLeaving(typed, kept), args);
  if ((name === "ln" || name === "log") && args.length === 1) {
    const zeroArg = args[0] as Node;
    if (isComplexZero(zeroArg) || (certifiedZeroSign(zeroArg) !== null && (terminalZeroSign(zeroArg) !== null || isUnverified(zeroArg)))) lnOfComplexZeroRows.add(pushed);
    // A zero typed imaginary or complex (i − i, atan(0·i)): its ln is −∞ with an imaginary part, not the real −∞ of ln(0).
    if (!isUnverified(zeroArg) && !isExactUnsure(zeroArg) && certifiedZeroSign(zeroArg) !== null && nodeTyped(zeroArg).t !== "R") lnOfComplexZeroRows.add(pushed);
  }
  if (((name === "ln" || name === "log") && lnOfComplexZeroRows.has(pushed) && !isUnverified(pushed) && certifiedZeroSign(pushed) === null && (mayBeInfinite(pushed) || infiniteRows.has(pushed))) || (["add", "sub", "mul", "minus", "div"].includes(name) && args.some((x) => complexInfiniteRows.has(x)) && !isUnverified(pushed) && certifiedZeroSign(pushed) === null && (mayBeInfinite(pushed) || infiniteRows.has(pushed)))) complexInfiniteRows.add(pushed);
  // A call on a complex number with a zero part that lands on an infinity (atanh(1 − 0i) is ∞ − 0i) is a complex infinity: its
  // row's real-infinity type would drop that zero part, which a power or product meets as NaN.
  if (ast.k === "call" && args.length === 1 && !isUnverified(pushed) && !isExactUnsure(pushed) && (mayBeInfinite(pushed) || realInfinitySign(pushed) !== null || recordedDirection(pushed) !== null)) {
    const argType = typedOf.get(first);
    if (argType && argType.t === "C" && (zeroSign(argType.re) || zeroSign(argType.im))) complexInfiniteRows.add(pushed);
  }
  if ((name === "minus" && trigZeroRows.has(args[0] as Node)) || (ast.k === "call" && args.length === 1 && ["sin", "cos", "tan"].includes(alias) && !isUnverified(pushed) && !isExactUnsure(pushed) && certifiedZeroSign(pushed) !== null && certifiedZeroSign(args[0] as Node) === null)) {
    if (!args.includes(pushed) && pushed.type === "eml") trigZeroRows.add(pushed);
    else if (pushed.type !== "eml") return refusedForSign(refusedLeaf());
  }
  // Never on a node a caller shares (a leaf the library hands back as it was), so the mark cannot reach a later row.
  if (!args.includes(pushed) && pushed.type === "eml") {
    // A square root or product of a trig zero (sqrt(exp(−800)·sin π)) is a zero of a sign no row follows too.
    if ((name === "sqrt" || name === "mul") && args.some((x) => trigZeroRows.has(x)) && !isUnverified(pushed) && certifiedZeroSign(pushed) !== null) trigZeroRows.add(pushed);
    const argType = typedOf.get(first);
    if ((ast.k === "call" && args.length === 1 && ["sin", "cos", "cosh"].includes(alias) && argType?.t === "C" && zeroSign(argType.im) && !(typed.t === "C" && zeroSign(typed.im))) || (["minus", "add", "sub", "mul", "div"].includes(name) && args.some((x) => unfollowedImagRows.has(x)))) unfollowedImagRows.add(pushed);
    if (name === "div" && infiniteLeaf(args[0] as Node) !== null && infiniteLeaf(args[1] as Node) === null && ["C", "I"].includes(typedOf.get(second)?.t ?? "") && !(typedOf.get(second)?.t === "I" && recordedDirection(pushed) !== null)) directedQuotientRows.add(pushed);
  }
  if (!args.includes(pushed) && pushed.type === "eml" && args.some((x) => !isUnverified(x) && (mayBeInfinite(x) || infiniteRows.has(x) || infiniteOrigin.has(x) || infiniteLeaf(x) !== null))) infiniteOrigin.add(pushed);
  // atan of a finite number whose float overflowed is ±π/2 with a signed zero part, as atan(±∞) is: it is treated as built on one.
  if (!args.includes(pushed) && pushed.type === "eml" && alias === "arctan" && args.length === 1 && overflowedFinite(args[0] as Node)) infiniteOrigin.add(pushed);
  if (!args.includes(pushed) && pushed.type === "eml" && (((name === "ln" || name === "log") && args.length === 1 && !isUnverified(args[0] as Node) && (certifiedZeroSign(args[0] as Node) === -1 || isComplexZero(args[0] as Node))) || (["mul", "add", "sub", "minus", "div"].includes(name) && args.some((x) => negativeLnRows.has(x))))) negativeLnRows.add(pushed);
  if (carriesZero) zeroPartInfinityRows.add(pushed);
  if (marked || (alias === "arctan" && !args.some((x) => mayBeInfinite(x))) || (["sin", "tan", "sinh", "tanh", "arcsin", "artanh"].includes(alias) && args.some((x) => { const t = nodeTyped(x); return t.t === "I" || (t.t === "C" && (t.re === "+0" || t.re === "-0")); }))) zeroPartRows.add(pushed);
  if (["add", "sub", "mul", "minus", "div", "ln", "log", "exp"].includes(name) && args.some((x) => mayBeInfinite(x) || infiniteRows.has(x) || infiniteLeaf(x) !== null)) infiniteRows.add(pushed);
  // The ln of a zero is −∞ (a complex one for a complex zero).
  if ((name === "ln" || name === "log") && !isUnverified(args[0] as Node) && certifiedZeroSign(args[0] as Node) !== null) infiniteRows.add(pushed);
  if ((UNARY_ALIAS[name] ?? name) === "arctan" && !isUnverified(pushed) && !isExactUnsure(pushed) && (mayBeInfinite(pushed) || recordedDirection(pushed) !== null)) sqrtOfInfinity.add(pushed);
  if (args.some((x) => sqrtOfInfinity.has(x)) || (name === "sqrt" && args.some((x) => mayBeInfinite(x) || infiniteLeaf(x) !== null || infiniteRows.has(x)))) sqrtOfInfinity.add(pushed);
  if ((name === "sqrt" && args.some((x) => mayBeInfinite(x) || infiniteLeaf(x) !== null || infiniteRows.has(x) || holdsInfinity(x))) || args.some((x) => sqrtBuiltInfinity.has(x))) sqrtBuiltInfinity.add(pushed);
  if (((name === "add" || name === "sub") && args.some((x) => mayBeInfinite(x) || infiniteRows.has(x) || infiniteLeaf(x) !== null || holdsInfinity(x))) || args.some((x) => sumBuiltInfinity.has(x))) sumBuiltInfinity.add(pushed);
  if (imaginaryOddCall(ast) || (name === "minus" && oddImaginaryRows.has(args[0] as Node))) oddImaginaryRows.add(pushed);
  if (noted !== typed) lnOfZeroQuotients.add(pushed);
  if (name === "div" || name === "inv" || (name === "minus" && quotientRows.has(args[0] as Node))) quotientRows.add(pushed);
  // A key power of an imaginary zero prints the IEEE real 0. Certify it only from the
  // press-written type (settleTypedAxis); otherwise refuse rather than show the wrong sign.
  if ((name === "pow" || name === "sqr") && !typedZeroOf.has(pushed)) {
    const base = args[0];
    const expNode = name === "sqr" ? integerNode(2) : args[1];
    const n = expNode ? provenInteger(expNode) : undefined;
    const imagZero = !!base && (isComplexZero(base) || isNegImagComplexZero(base));
    if (imagZero && n !== undefined && ((n >= BigInt(2) && n <= BigInt(64)) || n < BigInt(0))) return refusedForSign(refusedLeaf());
  }
  noteKeyType(pushed, noted);
  // A call on an infinity has no type here, and a value that lands on the imaginary axis (tan(−i·∞) = −i) reads as a pure imaginary
  // from its node. It is a complex number whose real part is a zero of unknown sign: typed so.
  if (noted.t === "free" && ast.k === "call" && !isUnverified(pushed) && !isExactUnsure(pushed) && args.some((x) => mayBeInfinite(x) || infiniteRows.has(x) || sqrtOfInfinity.has(x) || infiniteLeaf(x) !== null)) noteKeyType(pushed, UNKNOWN_C);
  // A key can drop the operand it refused: −3 + (−1)·(i·0) is the −3 word, whose
  // square root loads as the certified upper bank. Its word is not offered either.
  if ((isUnverified(pushed) || dependsOnUnverified(pushed) || isExactUnsure(pushed)) && args.some((arg) => isComplexZero(arg) || signStamped(arg))) refusedForSign(pushed);
  const exact = gaussianOfAst(ast);
  if (exact) nodeGaussian.set(pushed, exact);
  // The typed root's cancelled imaginary −0 (compileParsed), pressed with keys.
  if (noted.t === "I" && noted.im === "-0" && certifiedZeroSign(pushed) === null && !isUnverified(pushed) && !isExactUnsure(pushed) && !dependsOnUnverified(pushed) && hasCancellationDust(pushed)) {
    const marked = markTypedZero(noted);
    if (marked) {
      noteKeyType(marked, noted);
      return marked;
    }
  }
  // 0/i is I(−0). The live +0 leaf prints 0 with parts 0/0; the press type is the imag sign.
  if (
    noted.t === "I" &&
    noted.im === "-0" &&
    !typedZeroOf.has(pushed) &&
    certifiedZeroSign(pushed) === 1 &&
    !isUnverified(pushed) &&
    cutImagOf(pushed) !== -1
  ) {
    const marked = markTypedZero(noted);
    if (marked) {
      // A fresh terminal is not the shared +0 leaf, so the press type stays with this row.
      markComplexZero(marked);
      noteKeyType(marked, noted);
      return marked;
    }
  }
  // A complex zero folded onto a shared zero (exp(−i·π)·0 on the −0 leaf) would read as the real
  // zero on the next key, and sqrt of that −4 printed 2i for −2i. The row keeps reading as it did,
  // and a twin with the complex type is pressed beside it (keyTwin), only to refuse.
  if (noted.t === "C" && sharedRow(pushed) && !isUnverified(pushed) && !isExactUnsure(pushed) && certifiedZeroSign(pushed) !== null) {
    const typedTwin = ownCopy(pushed);
    noteKeyType(typedTwin, noted);
    return twinnedRow(pushed, typedTwin);
  }
  return pushed;
}

/** Rows whose complex type did not fit their node: the node the key really gave, and the one that carries the type. */
const keyTwins = new WeakMap<Node, Node>();
const keyBases = new WeakMap<Node, Node>();

/** The node to press beside a row, when the row has lost its complex type. */
export function keyTwin(row: Node): Node | undefined {
  return keyTwins.get(row);
}

/**
 * A key row certifies a typed zero from the base node's type, and the twin of an operand says that
 * type was lost: on ×, ((exp(−i·π) − exp(−i·π))·(exp(−i·π)·0))·i printed 0 − 0i. Unless the twins certify
 * the same zero, the row is not believed.
 */
export function keyZeroUnconfirmed(row: Node, twin: Node): boolean {
  const zero = typedZeroOf.get(row);
  if (!zero) return false;
  const other = typedZeroOf.get(twin);
  return !other || !sameTyped(zero, other);
}

/** The node a key reads for a row: the one it would hold without its twin. */
export function keyBase(row: Node): Node {
  return keyBases.get(row) ?? row;
}

/** The row on a node of its own, reading as before, with its twin beside it. */
export function twinnedRow(row: Node, twin: Node): Node {
  const base = keyBase(row);
  const shared = base.type === "input" || sharedRow(base);
  const own = shared ? ownCopy(base) : base;
  if (shared) {
    if (own === base) return base;
    const pressed = keyTypes.get(base);
    if (pressed) keyTypes.set(own, pressed);
    keyBases.set(own, base);
  }
  keyTwins.set(own, keyTwins.get(twin) ?? twin);
  return own;
}

/**
 * A row whose zero sign differs from what its node already says needs its own
 * node. x − 0·i folds to x's node, and where no range holds a stamp (stampLeaving)
 * the two types met on it, were not read, and asin((π + 10^(−30))/π − 0·i) took
 * the real x's bank. The same fold hid −(x + 0·i) = −x − 0i.
 */
function ownRow(t: Typed, node: Node, args: Node[]): Node {
  if (t.t !== "C" || isUnverified(node) || isExactUnsure(node) || isComplexZero(node) || mayBeInfinite(node)) return node;
  const prev = keyTypes.get(node);
  const shared = prev !== undefined ? prev === "conflict" || !sameTyped(prev, t) : args.includes(node);
  if (!shared) return node;
  const known = knownValue(node);
  if (known && (!Number.isFinite(known.re) || !Number.isFinite(known.im))) return node;
  // −0 + 2·i is the node of 2·i: the same for a real zero beside a nonzero imaginary part.
  const nonzeroIm = t.im === "pos" || t.im === "neg" || t.im === "nz";
  if (nonzeroIm && (t.re === "+0" || t.re === "-0")) return axisRealSign(node) === undefined ? ownCopy(node) : node;
  if ((t.im !== "+0" && t.im !== "-0") || cutImagOf(node) !== null || known?.re === 0) return node;
  return noteCutImag(node, t.im === "+0" ? 1 : -1);
}

/**
 * Annex G types (n1570 G.5, no promotion), for the sign of an imaginary zero.
 * A value is real, imaginary or complex. A real has no imaginary part: arcsin
 * promotes it with +0. A complex value keeps the signed zero its operations
 * left: 2 − 0·i is 2 − 0i, −((−2) + 0·i) is 2 − 0i, and (2 − 0·i)·1 is still
 * 2 − 0i. The circuit cannot tell those apart from the real 2 (they fold to the
 * same node), so the parser follows the parts here. Each part is a sign: pos
 * or neg for a nonzero, +0 or −0, nz for a nonzero of unknown sign, x for a
 * sum of nonzeros that may cancel (its value decides), and ? for unknown.
 * `free` is an expression on a variable: its value is not known yet.
 */
type PartSign = "pos" | "neg" | "+0" | "-0" | "nz" | "x" | "?";
type Typed = { t: "free" } | { t: "R"; re: PartSign } | { t: "I"; im: PartSign } | { t: "C"; re: PartSign; im: PartSign };

const typedOf = new WeakMap<Ast, Typed>();
const FREE: Typed = { t: "free" };
const UNKNOWN_C: Typed = { t: "C", re: "?", im: "?" };

const zeroSign = (s: PartSign): boolean => s === "+0" || s === "-0";
const negSign = (s: PartSign): PartSign => (s === "pos" ? "neg" : s === "neg" ? "pos" : s === "+0" ? "-0" : s === "-0" ? "+0" : s);

function mulSign(a: PartSign, b: PartSign): PartSign {
  if (a === "?" || b === "?") return "?";
  if (zeroSign(a) || zeroSign(b)) {
    if (a === "nz" || b === "nz" || a === "x" || b === "x") return "?";
    const negative = (s: PartSign) => s === "neg" || s === "-0";
    return negative(a) !== negative(b) ? "-0" : "+0";
  }
  if (a === "x" || b === "x") return "x";
  if (a === "nz" || b === "nz") return "nz";
  return (a === "neg") !== (b === "neg") ? "neg" : "pos";
}

/** IEEE sum of two parts: (+0) + (−0) is +0, and only −0 + −0 is −0. */
function addSign(a: PartSign, b: PartSign): PartSign {
  if (a === "?" || b === "?") return "?";
  if (zeroSign(a) && zeroSign(b)) return a === "-0" && b === "-0" ? "-0" : "+0";
  if (zeroSign(a)) return b;
  if (zeroSign(b)) return a;
  if (a === b && (a === "pos" || a === "neg")) return a;
  return "x";
}

/** A divisor's sign acts as a factor's; a zero divisor is not followed. */
function divSign(a: PartSign, b: PartSign): PartSign {
  return zeroSign(b) || b === "?" || b === "x" ? "?" : mulSign(a, b);
}

/** The sign of one part of a node's exact value. A zero is not a sign here. */
function valueSign(node: Node, part: "re" | "im"): PartSign {
  const known = knownValue(node);
  if (known) return known[part] > 0 ? "pos" : known[part] < 0 ? "neg" : "?";
  const iv = rangeOf(node)[part];
  if (iv && iv.lo > 0) return "pos";
  if (iv && iv.hi < 0) return "neg";
  return "?";
}

/** Read the sign of a nonzero from the value, and x from whether the value is 0. */
function refineSign(s: PartSign, node: Node, part: "re" | "im"): PartSign {
  if (s !== "?" && s !== "nz" && s !== "x") return s;
  const known = knownValue(node);
  if (s === "x" && known && known[part] === 0) return "+0";
  // The same for a part the exact Gaussian record has as 0: 1 − 1 in (1 − i)·(1 − i).
  if (s === "x" && factsOf(node).gaussian?.[part].n === BigInt(0)) return "+0";
  const v = valueSign(node, part);
  return v === "?" ? s : v;
}

function refineTyped(t: Typed, node: Node): Typed {
  if (t.t === "free") return t;
  if (t.t === "R") return { t: "R", re: refineSign(t.re, node, "re") };
  if (t.t === "I") return { t: "I", im: refineSign(t.im, node, "im") };
  return { t: "C", re: refineSign(t.re, node, "re"), im: refineSign(t.im, node, "im") };
}

const negTyped = (a: Typed): Typed =>
  a.t === "free" ? a : a.t === "R" ? { t: "R", re: negSign(a.re) } : a.t === "I" ? { t: "I", im: negSign(a.im) } : { t: "C", re: negSign(a.re), im: negSign(a.im) };

const reOf = (a: Typed): PartSign => (a.t === "R" || a.t === "C" ? a.re : "+0");
const imOf = (a: Typed): PartSign => (a.t === "I" || a.t === "C" ? a.im : "+0");

function addTyped(a: Typed, b: Typed): Typed {
  if (a.t === "free" || b.t === "free") return FREE;
  if (a.t === "R" && b.t === "R") return { t: "R", re: addSign(a.re, b.re) };
  if (a.t === "I" && b.t === "I") return { t: "I", im: addSign(a.im, b.im) };
  // A real meets only the real part, and an imaginary only the imaginary part.
  const re = a.t === "I" ? reOf(b) : b.t === "I" ? reOf(a) : addSign(reOf(a), reOf(b));
  const im = a.t === "R" ? imOf(b) : b.t === "R" ? imOf(a) : addSign(imOf(a), imOf(b));
  return { t: "C", re, im };
}

function mulTyped(a: Typed, b: Typed): Typed {
  if (a.t === "free" || b.t === "free") return FREE;
  if (a.t === "R" && b.t === "R") return { t: "R", re: mulSign(a.re, b.re) };
  if (a.t === "R" && b.t === "I") return { t: "I", im: mulSign(a.re, b.im) };
  if (a.t === "I" && b.t === "R") return { t: "I", im: mulSign(a.im, b.re) };
  if (a.t === "I" && b.t === "I") return { t: "R", re: negSign(mulSign(a.im, b.im)) };
  if (a.t === "R" && b.t === "C") return { t: "C", re: mulSign(a.re, b.re), im: mulSign(a.re, b.im) };
  if (a.t === "C" && b.t === "R") return { t: "C", re: mulSign(a.re, b.re), im: mulSign(a.im, b.re) };
  if (a.t === "I" && b.t === "C") return { t: "C", re: negSign(mulSign(a.im, b.im)), im: mulSign(a.im, b.re) };
  if (a.t === "C" && b.t === "I") return { t: "C", re: negSign(mulSign(a.im, b.im)), im: mulSign(a.re, b.im) };
  if (a.t === "C" && b.t === "C") {
    return {
      t: "C",
      re: addSign(mulSign(a.re, b.re), negSign(mulSign(a.im, b.im))),
      im: addSign(mulSign(a.re, b.im), mulSign(a.im, b.re)),
    };
  }
  return UNKNOWN_C;
}

function divTyped(a: Typed, b: Typed): Typed {
  if (a.t === "free" || b.t === "free") return FREE;
  if (b.t === "R") {
    if (a.t === "R") return { t: "R", re: divSign(a.re, b.re) };
    if (a.t === "I") return { t: "I", im: divSign(a.im, b.re) };
    return { t: "C", re: divSign(a.re, b.re), im: divSign(a.im, b.re) };
  }
  if (b.t === "I") {
    if (a.t === "R") return { t: "I", im: negSign(divSign(a.re, b.im)) };
    if (a.t === "I") return { t: "R", re: divSign(a.im, b.im) };
    return { t: "C", re: divSign(a.im, b.im), im: negSign(divSign(a.re, b.im)) };
  }
  // Over c ± 0i with c nonzero, the quotient is z·conj(w) over the positive c²:
  // 1/(−¼ + 0i) is −4 − 0i, and its square root is −2i.
  if (zeroSign(b.im) && (b.re === "pos" || b.re === "neg")) {
    const re = addSign(mulSign(reOf(a), b.re), mulSign(imOf(a), b.im));
    const im = addSign(mulSign(imOf(a), b.re), negSign(mulSign(reOf(a), b.im)));
    return { t: "C", re, im };
  }
  return UNKNOWN_C;
}

function complexInfiniteExponent(base: Node, ast: Ast | undefined, exponent: Node): boolean {
  if (base === tE() || isUnverified(exponent)) return false;
  // A real base past 1 has a defined power: 2^(−∞ + 0i) is 0.
  const b = readingOf(base);
  if (b && b.im === 0 && b.re > 1) return false;
  if (lnOfComplexZeroRows.has(exponent) || complexInfiniteRows.has(exponent)) return true;
  // ln(2·i − 2·i): its argument is the shared 0 leaf, typed imaginary.
  if (!ast || ast.k !== "call" || ast.args.length !== 1 || (ast.name !== "ln" && ast.name !== "log")) return false;
  const arg = ast.args[0] as Ast;
  const t = typedOf.get(arg);
  const node = foldedNodes.get(arg);
  return !!t && (t.t === "I" || t.t === "C") && !!node && (certifiedZeroSign(node) !== null || (t.t === "I" && zeroSign(t.im)));
}

/** The functions with a cut along the real axis. */
const CUT_FNS = new Set(["ln", "sqrt", "arcsin", "arccos", "arcosh", "artanh"]);

/**
 * (sqrt(10^800) − i) + i is 1×10^400 + 0i, but its imaginary part is a sum of nonzeros the types do not
 * follow, and a float that overflowed cannot show that it cancelled. On a cut that zero picks the bank:
 * sqrt of the negation is −1×10^200i and printed +1×10^200i. A finite value's zero is read from the value.
 */
function unresolvedImagBank(fn: string, t: Typed | undefined, node: Node): boolean {
  // ln, √ and arcosh have no cut on the right half.
  const rightHalfIsOffCut = !["ln", "sqrt", "arcosh"].includes(fn);
  return t?.t === "C" && t.im === "x" && (rightHalfIsOffCut || t.re !== "pos") && !isUnverified(node) && !rangeOf(node).im && overflowedFloat(node);
}

/** The inverse trigonometric and hyperbolic functions, by the library's names. */
const INVERSE_FNS = new Set(["arcsin", "arccos", "arsinh", "arcosh", "artanh", "arctan"]);
/** Real functions of a real, and the odd ones that keep a zero's sign. */
const KEEP_REAL = new Set(["exp", "sin", "cos", "tan", "sinh", "cosh", "tanh", "arctan", "sqr", "inv", "half", "minus", "sigma", "abs"]);
const ODD_REAL = new Set(["sin", "tan", "sinh", "tanh", "arctan", "half", "minus"]);

/**
 * f(arg) by Annex G for a real argument: ln and sqrt of a positive and the
 * functions above stay real, and so do asin, acos, asinh, acosh and atanh on their
 * real domain (G.7: a real operand keeps the real function). Past it they are the
 * complex function at x + 0i.
 */
function callTyped(name: string, arg: Typed, node: Node, argNode: Node): Typed {
  if (arg.t === "free") return FREE;
  // cacosh(x ± 0i) on [−1, 1) is +0 ± i·acos x.
  if (name === "arcosh" && arg.t === "C" && (arg.im === "+0" || arg.im === "-0")) {
    const x = realBounds(argNode);
    if (x && x.lo >= -1 && x.hi < 1) return { t: "C", re: "+0", im: arg.im === "-0" ? "neg" : "pos" };
  }
  // Inverse trig/hyperbolic functions on finite x ± 0i away from their zeros keep a known imaginary-zero sign (Annex G):
  // cacos flips the zero sign on [−1, 1); casin, catan, casinh, cacosh (x > 1) and catanh preserve it.
  if (arg.t === "C" && zeroSign(arg.im) && !mayBeInfinite(argNode)) {
    const x = realBounds(argNode);
    if (name === "arccos" && x && x.lo >= -1 && x.hi < 1) {
      return refineTyped({ t: "C", re: "pos", im: negSign(arg.im) }, node);
    }
    if (name === "arcsin" && x && ((x.lo >= -1 && x.hi < 0) || (x.lo > 0 && x.hi <= 1))) {
      return refineTyped({ t: "C", re: x.lo > 0 ? "pos" : "neg", im: arg.im }, node);
    }
    if ((name === "arctan" || name === "arsinh") && x && (x.lo > 0 || x.hi < 0)) {
      return refineTyped({ t: "C", re: x.lo > 0 ? "pos" : "neg", im: arg.im }, node);
    }
    if (name === "arcosh" && x && x.lo > 1) {
      return refineTyped({ t: "C", re: "pos", im: arg.im }, node);
    }
    if (name === "artanh" && x && ((x.lo > -1 && x.hi < 0) || (x.lo > 0 && x.hi < 1))) {
      return refineTyped({ t: "C", re: x.lo > 0 ? "pos" : "neg", im: arg.im }, node);
    }
  }
  // Im f(x + iy) has the sign of y for exp, tan, sinh and tanh (e^x sin y, sinh 2y over a positive, sinh x cos y, sin 2y over a
  // positive for tanh... for |y| below pi/2 near the real axis): a finite x with a signed zero y keeps that zero.
  if (arg.t === "C" && zeroSign(arg.im) && !mayBeInfinite(argNode)) {
    if (["exp", "tan", "sinh", "tanh"].includes(name)) {
      return refineTyped({ t: "C", re: "?", im: arg.im }, node);
    }
    if (name === "cosh") {
      return refineTyped({ t: "C", re: "pos", im: mulSign(arg.re, arg.im) }, node);
    }
    if (name === "cos" && zeroSign(arg.re)) {
      return refineTyped({ t: "C", re: "pos", im: negSign(mulSign(arg.re, arg.im)) }, node);
    }
    if (name === "sin" || name === "cos") {
      const x = realBounds(argNode);
      if (x && Number.isFinite(x.lo) && Number.isFinite(x.hi) && Math.abs(x.lo) <= 1e6 && Math.abs(x.hi) <= 1e6 && x.hi - x.lo < 1e-6) {
        const mid = (x.lo + x.hi) / 2;
        const rad = (x.hi - x.lo) / 2 + 1e-12;
        const d = name === "sin" ? Math.cos(mid) : -Math.sin(mid);
        if (d > rad) return refineTyped({ t: "C", re: "?", im: arg.im }, node);
        if (d < -rad) return refineTyped({ t: "C", re: "?", im: negSign(arg.im) }, node);
      }
    }
  }
  if (arg.t !== "R") return refineTyped(UNKNOWN_C, node);
  if (KEEP_REAL.has(name)) {
    if (name === "abs") return refineTyped({ t: "R", re: "?" }, node);
    if ((name === "exp" && !mayBeInfinite(argNode)) || name === "cosh") return refineTyped({ t: "R", re: "pos" }, node);
    const re = ODD_REAL.has(name) && zeroSign(arg.re) ? (name === "minus" ? negSign(arg.re) : arg.re) : "?";
    return refineTyped({ t: "R", re }, node);
  }
  const x = realBounds(argNode);
  // ln 1 is +0 (Annex G), so atan(ln 1) is +0 and 0·i − atan(ln 1) is −0 + 0i.
  if ((name === "ln" || name === "log") && x && x.lo === 1 && x.hi === 1) return refineTyped({ t: "R", re: "+0" }, node);
  if ((name === "ln" || name === "log" || name === "sqrt") && (arg.re === "pos" || (x && x.lo > 0) || realInfinitySign(argNode) === 1)) {
    return refineTyped({ t: "R", re: name === "sqrt" ? "pos" : "?" }, node);
  }
  if ((name === "ln" || name === "log") && (arg.re === "+0" || (x && x.lo === 0 && x.hi === 0 && arg.re !== "-0"))) {
    return { t: "R", re: "neg" };
  }
  if (name === "sqrt" && (arg.re === "neg" || (x && x.hi < 0))) {
    return refineTyped({ t: "C", re: "+0", im: "pos" }, node);
  }
  // cacos(x + 0i) past 1 is +0 − i·acosh x.
  // An argument with no float (exp(800)) is past 1 when the library proves it so.
  if (name === "arccos" && (x ? x.lo > 1 : floatHuge(argNode) && provenAboveOne(argNode))) return { t: "C", re: "+0", im: "neg" };
  // exp(800) + 0.1 is positive and its float overflowed: past 1 too. Left untyped, arctan read the real
  // zero of acos as −0 and printed −π/2.
  if (!x && name === "arccos" && arg.re === "pos" && overflowedFloat(argNode)) return { t: "C", re: "+0", im: "neg" };
  // G.7: a real operand on a real function's domain keeps the real function. The result is real, and a
  // later operation that leaves the reals promotes it with +0 (acos(acos(0)) is cacos(pi/2 + 0i)).
  const zeroKept = zeroSign(arg.re) ? arg.re : "?";
  if (x && name === "arcsin" && x.lo >= -1 && x.hi <= 1) return refineTyped({ t: "R", re: zeroKept }, node);
  if (x && name === "arccos" && x.lo >= -1 && x.hi <= 1) return refineTyped({ t: "R", re: "?" }, node);
  if (name === "arsinh") return refineTyped({ t: "R", re: zeroKept }, node);
  // cacosh's real part is never negative, and a zero one is +0: −acosh(−0.5) is −0 − 2.09i.
  // On [−1, 1] it is +0 + i·acos x, whose float may be NaN (acosh(−0.5)).
  if (name === "arcosh" && (x ? x.lo >= -1 && x.hi < 1 : wellInsideUnit(argNode))) return { t: "C", re: "+0", im: "pos" };
  if (x && name === "arcosh" && x.lo >= 1) return refineTyped({ t: "R", re: "?" }, node);
  if (name === "artanh") {
    if (x && (x.lo > 1 || x.hi < -1)) return refineTyped({ t: "C", re: "?", im: "pos" }, node);
    if (x && x.lo > -1 && x.hi < 1) return refineTyped({ t: "R", re: zeroKept }, node);
    const im = valueSign(node, "im");
    return refineTyped({ t: "C", re: "?", im: im !== "?" ? im : "+0" }, node);
  }
  return refineTyped(UNKNOWN_C, node);
}

/** A float reading with an infinite part: exp(800) reads ∞, and exp(800) + 0.1 reads −∞i. */
function overflowedFloat(node: Node): boolean {
  const v = readingOf(node);
  return !!v && (Math.abs(v.re) === Number.POSITIVE_INFINITY || Math.abs(v.im) === Number.POSITIVE_INFINITY);
}

/** With no range (−√2/2 has none), a float comfortably between −1 and 1. */
function wellInsideUnit(node: Node): boolean {
  const v = readingOf(node);
  return !!v && v.im === 0 && Math.abs(v.re) < 0.999;
}

function realBounds(node: Node): { lo: number; hi: number } | null {
  const known = knownValue(node);
  if (known) return besideUnit(node, { lo: known.re, hi: known.re });
  // A float that overflowed says nothing, but an exact integer, decimal or rational has its sign and size.
  const iv = rangeOf(node).re ?? hugeRealBounds(node);
  return iv && besideUnit(node, iv);
}

/**
 * The float box of an exact 1 + 10^(−300) is [1 − ulp, 1 + ulp] (or the point 1), so acos of it was
 * typed as neither side of ±1 and sqrt(−i·acos(1 + 10^(−300))) printed the other bank. An exact
 * rational or decimal says which side of ±1 the value is on.
 */
function besideUnit(node: Node, iv: { lo: number; hi: number }): { lo: number; hi: number } {
  let { lo, hi } = iv;
  for (const c of [-1, 1]) {
    if (lo > c || hi < c) continue;
    const q = exactRationalOf(node);
    const dec = q ? null : exactDecimalOf(node);
    if (!q && !dec) break;
    const gap = q ? q.n - BigInt(c) * q.d : dec!.n - BigInt(c) * BigInt(10) ** BigInt(dec!.s);
    const zero = BigInt(0);
    if (gap === zero) return { lo: c, hi: c };
    const step = Math.abs(c) * Number.EPSILON;
    if (gap > zero) [lo, hi] = [c + step, Math.max(hi, c + step)];
    else [lo, hi] = [Math.min(lo, c - step), c - step];
  }
  return { lo, hi };
}

/** The library's own name for a node's function meaning, for a leaf the keys built. */
const MEANING_NAME: Record<string, string> = { asin: "arcsin", acos: "arccos", atan: "arctan", atanh: "artanh", asinh: "arsinh", acosh: "arcosh" };

/**
 * The type of a value that reaches the parser as a node: a field, a stack row,
 * or a literal. The parser's stamp says complex. Otherwise a value with a
 * nonzero imaginary part is complex (imaginary when its real part is 0), and a
 * real value is real unless it is a function's result, whose type is that
 * function's on its argument.
 */
function nodeTyped(node: Node, depth = 0): Typed {
  if (node.type === "var" || isUnverified(node) || isExactUnsure(node)) return FREE;
  const pressed = keyTypes.get(node);
  if (pressed && pressed !== "conflict") return refineTyped(pressed, node);
  const range = rangeOf(node);
  const known = knownValue(node);
  // The parser's marks need no range (acosh(−0.5) has neither range nor float).
  const stamp = cutImagOf(node);
  const axisSign = stamp === null ? axisRealSign(node) : undefined;
  if (axisSign !== undefined) return axisSign === 1 && !isComplexAxis(node) ? { t: "I", im: valueSign(node, "im") } : { t: "C", re: axisSign === 1 ? "+0" : "-0", im: valueSign(node, "im") };
  if (!known && (!range.re || !range.im)) return FREE;
  if (stamp !== null) return { t: "C", re: valueSign(node, "re"), im: stamp === 1 ? "+0" : stamp === -1 ? "-0" : "?" };
  if (isComplexZero(node)) return UNKNOWN_C;
  const imZero = known ? known.im === 0 : range.im?.lo === 0 && range.im?.hi === 0;
  if (!imZero) {
    const reZero = known ? known.re === 0 : range.re?.lo === 0 && range.re?.hi === 0;
    const im = valueSign(node, "im");
    // A value on the imaginary axis is not typed imaginary: its float or circuit does
    // not say whether the real zero is +0 or −0 (−0 − 5i and −5i fold together), and
    // arsinh past ±i reads that sign (asinhArgument).
    return { t: "C", re: reZero ? "?" : valueSign(node, "re"), im };
  }
  const meaning = invMeaningsOf(node)[0] ?? meaningsOf(node)[0];
  if (meaning && meaning.arg !== node) {
    if (depth > 8) return UNKNOWN_C;
    const name = MEANING_NAME[meaning.fn] ?? meaning.fn;
    return callTyped(name, nodeTyped(meaning.arg, depth + 1), node, meaning.arg);
  }
  const zero = certifiedZeroSign(node);
  return { t: "R", re: zero === 1 ? "+0" : zero === -1 ? "-0" : valueSign(node, "re") };
}

/**
 * The type a key press gave the row it pushed. A row's value often keeps an
 * enclosure on its imaginary part that cannot show it is 0, so the type is
 * kept beside the node. A node two presses typed differently is not read.
 */
const keyTypes = new WeakMap<Node, Typed | "conflict">();

function sameTyped(a: Typed, b: Typed): boolean {
  return a.t === b.t && reOf(a) === reOf(b) && imOf(a) === imOf(b);
}

function noteKeyType(node: Node, t: Typed): void {
  if (t.t === "free") return;
  // A leaf that is not a complex zero is one shared node (the −0 that 1/ln(i·0) pushes is the −0 a later
  // key reads): the type of the press that made it is not the node's, and a later press of the same
  // value read it. The result then depended on what was pressed before.
  if (node.type === "input" && !isComplexZero(node)) return;
  const prev = keyTypes.get(node);
  keyTypes.set(node, prev === undefined || (prev !== "conflict" && sameTyped(prev, t)) ? t : "conflict");
}

function leafTyped(ast: Ast, node: Node): Typed {
  if (nonFiniteLeaf.has(ast)) return FREE;
  const sign = literalSignLeaf.get(ast);
  if (sign !== undefined) return { t: "R", re: sign };
  if (imagUnitLeaf.has(ast)) return { t: "I", im: "pos" };
  const literal = realLeaf.get(ast);
  if (literal !== undefined) {
    if (!Number.isFinite(literal)) return FREE;
    return { t: "R", re: literal > 0 ? "pos" : literal < 0 ? "neg" : Object.is(literal, -0) ? "-0" : "+0" };
  }
  return nodeTyped(node);
}

/** Exact values of the leaves the user wrote (a number literal, or i), and of what they build. */
const leafGaussian = new WeakMap<Ast, Gaussian>();
const astGaussian = new WeakMap<Ast, Gaussian | null>();
/** The same for a node a key press built, so the next press can read it. */
const nodeGaussian = new WeakMap<Node, Gaussian>();

function exactOfNode(node: Node): Gaussian | null {
  const kept = nodeGaussian.get(node) ?? factsOf(node).gaussian;
  if (kept) return kept;
  const zero = { n: BigInt(0), d: BigInt(1) };
  const re = exactRationalOf(node);
  if (re) return { re, im: zero };
  const im = factsOf(node).imagRational;
  return im ? { re: zero, im } : null;
}

function gaussianStep(ast: Ast): Gaussian | null {
  if (ast.k === "n") return leafGaussian.get(ast) ?? exactOfNode(ast.node);
  if (ast.k === "+" || ast.k === "*") {
    let acc: Gaussian | null = null;
    for (const arg of ast.args) {
      const part = gaussianOfAst(arg);
      if (!part) return null;
      acc = acc ? gaussianArith(ast.k === "+" ? "add" : "mul", acc, part) : part;
      if (!acc) return null;
    }
    return acc;
  }
  if (ast.k === "pre") {
    if (ast.name !== "neg") return null;
    const arg = gaussianOfAst(ast.arg);
    return arg ? { re: { n: -arg.re.n, d: arg.re.d }, im: { n: -arg.im.n, d: arg.im.d } } : null;
  }
  if (ast.k === "call") return null;
  const left = gaussianOfAst(ast.args[0]);
  const right = left ? gaussianOfAst(ast.args[1]) : null;
  if (!left || !right) return null;
  if (ast.name === "-") return gaussianArith("sub", left, right);
  if (ast.name === "/") return gaussianArith("div", left, right);
  // Only an integer power is exact here.
  if (right.im.n !== BigInt(0) || right.re.d !== BigInt(1)) return null;
  const p = right.re.n;
  if (p > BigInt(4000) || p < BigInt(-4000)) return null;
  return gaussianPow(left, p);
}

/** The exact value of a subexpression, or null. */
function gaussianOfAst(ast: Ast): Gaussian | null {
  const kept = astGaussian.get(ast);
  if (kept !== undefined) return kept;
  let value: Gaussian | null;
  try {
    value = gaussianStep(ast);
  } catch (err) {
    if (!(err instanceof RangeError)) throw err;
    value = null;
  }
  astGaussian.set(ast, value);
  return value;
}

const cancels = (t: Typed): boolean => t.t !== "free" && ((t.t !== "I" && t.re === "x") || (t.t !== "R" && t.im === "x"));

/**
 * A sum of nonzeros that cancels exactly is +0: 1 − 1 in (1 − i)·(1 + i), which no
 * float range shows. Only at the operation that cancels: an operand that already
 * holds an unsettled zero keeps it, since a later factor can turn that zero to −0.
 */
function cancelledZeros(t: Typed, ast: Ast, operands: readonly Typed[]): Typed {
  if (t.t === "free" || !cancels(t) || operands.some(cancels)) return t;
  const g = gaussianOfAst(ast);
  if (!g) return t;
  const part = (s: PartSign, p: "re" | "im"): PartSign => (s === "x" && g[p].n === BigInt(0) ? "+0" : s);
  if (t.t === "R") return { t: "R", re: part(t.re, "re") };
  if (t.t === "I") return { t: "I", im: part(t.im, "im") };
  return { t: "C", re: part(t.re, "re"), im: part(t.im, "im") };
}

/**
 * A chain of + or · typed in the grouping the user wrote, one operation at a time:
 * (1 + i)·(1 + i)·(−1) settles the +0 real part before the −1 makes it −0.
 */
function chainTyped(root: Ast, kind: "+" | "*"): Typed {
  const done = new Map<Ast, Typed>();
  const stack: Ast[] = [root];
  while (stack.length) {
    const ast = stack[stack.length - 1] as Ast;
    if (ast.k !== kind) {
      done.set(ast, typedOf.get(ast) ?? FREE);
      stack.pop();
      continue;
    }
    const open = ast.args.filter((a) => !done.has(a));
    if (open.length) {
      stack.push(...open);
      continue;
    }
    const parts = ast.args.map((a) => done.get(a) ?? FREE);
    const joined = parts.slice(1).reduce((acc, part) => (kind === "+" ? addTyped(acc, part) : mulTyped(acc, part)), parts[0] ?? FREE);
    done.set(ast, cancelledZeros(joined, ast, parts));
    stack.pop();
  }
  return done.get(root) ?? FREE;
}

/** The type of a folded subexpression, from its operands' types (Annex G). */
/**
 * Which parts of a value built on a typed ∞ are infinite (sign in its Typed). ∞ is
 * the real leaf {re}; i·∞ is {im}; −∞ − 0i is {re} beside an imaginary −0. Only
 * negation, sums and a finite real over such a value are followed (infiniteTyped);
 * anything else built on one stays untyped, as before.
 */
/** Set while a field compiles when a quotient by ∞ made a zero whose sign a loaded word cannot read. */
let zeroOverInfinity = false;
/** An infinity times a complex number with a signed-zero part (∞ · (x − 0i)): Annex G leaves a NaN part. */
let infiniteTimesZeroPart = false;
/** Rows and subtrees that are, or are built on, an infinity with a signed-zero part. */
const zeroPartInfinity = new WeakSet<Ast>();
const zeroPartInfinityRows = new WeakSet<Node>();
/** Key rows built on a real atan/asinh or an odd function of an imaginary number: Annex G gives them a zero part that meets an infinity as NaN. */
const zeroPartRows = new WeakSet<Node>();
/** Set while a root compiles when a finite non-real quotient by an infinity made a zero whose parts' signs are not followed. */
let unfollowedInfinityQuotient = false;
const infParts = new WeakMap<Ast, { re: boolean; im: boolean }>();

/** A row or field that is a real infinity (±∞) or an imaginary one (±i∞), as typed leaf and parts. */
function infiniteLeaf(node: Node): { typed: Typed; parts: { re: boolean; im: boolean } } | null {
  if (isUnverified(node) || isExactUnsure(node)) return null;
  // An ln row is left alone: ln(−i·0) is not ln(+0), and a row cannot say which zero it was made from.
  // ln(+0) of a certified real +0 is the real −∞ (plusZeroLog); the row's types are then followed like the typed ln(0).
  const pole = factsOf(node).builtFrom?.lnArg && !plusZeroLog(node) ? null : realInfinitySign(node);
  if (pole !== null) {
    // C(±∞, ±0) is not the real infinity. 1/(−∞ + 0i) and 1/(−∞) differ.
    if (hasExplicitImagZero(node) && node.type === "input") {
      const imNeg = Object.is(node.value.im, -0);
      return { typed: { t: "C", re: pole === 1 ? "pos" : "neg", im: imNeg ? "-0" : "+0" }, parts: { re: true, im: false } };
    }
    return { typed: { t: "R", re: pole === 1 ? "pos" : "neg" }, parts: { re: true, im: false } };
  }
  const dir = recordedDirection(node);
  if (dir) {
    const quarter = ((dir.quarter % 4) + 4) % 4;
    if (quarter === 1 || quarter === 3) return { typed: { t: "I", im: quarter === 1 ? "pos" : "neg" }, parts: { re: false, im: true } };
  }
  return null;
}

/** Rows that are the ln of a complex zero, and the sums, products and quotients built on them: an infinity with an imaginary part. */
const complexInfiniteRows = new WeakSet<Node>();

/** Key rows built from an infinity by arithmetic: the library keeps no infinity mark on a sum or product of them (−∞ − ∞). */
const infiniteRows = new WeakSet<Node>();

/** Rows that are the ln of a complex zero (i·0, i − i): −∞ with an imaginary part whose sign and bank a row does not hold. */
const lnOfComplexZeroRows = new WeakSet<Node>();

/** Rows that are a quotient, or a negated one: the divisor can be complex, so the row's type is not followed into a stamp. */
const quotientRows = new WeakSet<Node>();

/** Rows that are a finite number over such an ln: a zero whose imaginary sign is not carried. */
const lnOfZeroQuotients = new WeakSet<Node>();

/** ln of a certified real +0 (ln(e^(−∞))): the real infinity −∞, not a complex one. */
function plusZeroLog(node: Node): boolean {
  const arg = factsOf(node).builtFrom?.lnArg;
  return !!arg && certifiedZeroSign(arg) === 1 && !isComplexZero(arg);
}

/** A non-zero finite part typed with a known sign. */
const finiteSigned = (s: PartSign): boolean => s === "pos" || s === "neg";
/** A part whose sign the types did not follow. */
const unfollowedPart = (s: PartSign): boolean => s === "?" || s === "x";

/**
 * The type of a value that has a typed ∞ in it (Annex G): a sum takes the infinite
 * part's sign, a nonzero real times ∞ or i·∞ is that infinity, and a nonzero finite
 * real over one is a zero whose sign is the quotient's (1/(i·∞) = +0 − 0i). Null
 * is untyped.
 */
function infiniteTyped(ast: Ast, node: Node): Typed | null {
  const kidType = (a: Ast): Typed => typedOf.get(a) ?? FREE;
  const parts = (a: Ast) => infParts.get(a) ?? { re: false, im: false };
  const finiteKid = (a: Ast): boolean => {
    const n = foldedNodes.get(a);
    return !infParts.has(a) && !!n && !mayBeInfinite(n) && !isUnverified(n) && !isExactUnsure(n);
  };
  if (ast.k === "pre" && ast.name === "neg") {
    const p = parts(ast.arg);
    infParts.set(ast, p);
    return refineTyped(negTyped(kidType(ast.arg)), node);
  }
  // Real +∞ under sqrt stays real +∞ (C99 G.7): no zero part is introduced.
  // Complex +∞ + 0i and negative −∞ leave the reals and stay untyped here.
  if ((ast.k === "pre" && ast.name === "sqrt") || (ast.k === "call" && (UNARY_ALIAS[ast.name] ?? ast.name) === "sqrt" && ast.args.length === 1)) {
    const arg = ast.k === "pre" ? ast.arg : (ast.args[0] as Ast);
    const at = kidType(arg);
    const ap = parts(arg);
    if (at.t === "R" && at.re === "pos" && ap.re && !ap.im) {
      infParts.set(ast, { re: true, im: false });
      return { t: "R", re: "pos" };
    }
    return null;
  }
  if (ast.k === "+" || (ast.k === "bin" && ast.name === "-")) {
    const signs = ast.k === "+" ? ast.args.map((a) => kidType(a)) : [kidType((ast as { args: [Ast, Ast] }).args[0]), negTyped(kidType((ast as { args: [Ast, Ast] }).args[1]))];
    const operands = astChildren(ast);
    if (signs.some((t) => t.t === "free")) return null;
    const joined = ast.k === "+" ? chainTyped(ast, "+") : addTyped(signs[0] as Typed, signs[1] as Typed);
    let out: Typed = joined;
    const flags = { re: false, im: false };
    for (const part of ["re", "im"] as const) {
      const holders = operands.map((a, k) => ({ k, a })).filter(({ a }) => parts(a)[part]);
      if (!holders.length) continue;
      flags[part] = true;
      if (holders.length === 1) {
        const sign = (part === "re" ? reOf : imOf)(signs[(holders[0] as { k: number }).k] as Typed);
        if (!finiteSigned(sign)) return null;
        out = part === "re" ? { t: "C", re: sign, im: imOf(out) } : { t: "C", re: reOf(out), im: sign };
      } else {
        out = part === "re" ? { t: "C", re: "x", im: imOf(out) } : { t: "C", re: reOf(out), im: "x" };
      }
    }
    // A pure real or pure imaginary infinity keeps its single-part type.
    if (flags.re && !flags.im && out.t === "C" && joined.t === "R") out = { t: "R", re: reOf(out) };
    if (flags.im && !flags.re && out.t === "C" && joined.t === "I") out = { t: "I", im: imOf(out) };
    infParts.set(ast, flags);
    return refineTyped(out, node);
  }
  if (ast.k === "*") {
    const infinite = ast.args.filter((a) => infParts.has(a));
    const rest = ast.args.filter((a) => !infParts.has(a));
    const only = infinite.length === 1 ? parts(infinite[0] as Ast) : null;
    const it = infinite.length === 1 ? kidType(infinite[0] as Ast) : FREE;
    if (!only || (only.re === only.im) || (it.t !== "R" && it.t !== "I")) return null;
    for (const a of rest) {
      const t = kidType(a);
      const nz = (t.t === "R" && finiteSigned(t.re)) || (t.t === "I" && finiteSigned(t.im));
      if (!nz || !finiteKid(a)) return null;
    }
    const product = ast.args.map(kidType).slice(1).reduce((acc, t) => mulTyped(acc, t), kidType(ast.args[0] as Ast));
    if (product.t === "R" && finiteSigned(product.re)) infParts.set(ast, { re: true, im: false });
    else if (product.t === "I" && finiteSigned(product.im)) infParts.set(ast, { re: false, im: true });
    else return null;
    return refineTyped(product, node);
  }
  if (ast.k === "bin" && ast.name === "/") {
    const [l, r] = ast.args;
    // A finite number over a root of an infinity is a zero with both parts signed (2/(0 + ∞i) is +0 − 0i), not an imaginary zero.
    if (infParts.has(r) && !infParts.has(l) && rootOfInfinityAst(r)) {
      zeroOverInfinity = true;
      unfollowedInfinityQuotient = true;
      return { t: "C", re: "?", im: "?" };
    }
    if (!infParts.has(r) || infParts.has(l) || !finiteKid(l)) return null;
    // A finite number whose float overflowed (−exp(800)) over an infinity: its zero has no float to read, and the circuit negates the
    // quotient where Annex G divides the negated number ((−E)/(0 + ∞i) is +0 + 0i, −(E/(0 + ∞i)) is −0 + 0i): refused.
    const heldNum = foldedNodes.get(l);
    const numReading = heldNum ? readingOf(heldNum) : null;
    if (kidType(r).t !== "R" && (!numReading || !Number.isFinite(numReading.re) || !Number.isFinite(numReading.im))) {
      infiniteTimesZeroPart = true;
      return null;
    }
    // Provisional: the root refuses a zero whose parts end up untyped (refusedUnfollowedZero).
    if (kidType(l).t === "C") unfollowedInfinityQuotient = true;
    const p = parts(r);
    const num = kidType(l);
    const den = kidType(r);
    if (p.re === p.im) return null;
    const negativeDen = den.t === "R" ? den.re === "neg" : den.t === "I" ? den.im === "neg" : null;
    if (negativeDen === null || (den.t === "R" ? !finiteSigned(den.re) : den.t === "I" ? !finiteSigned(den.im) : true)) return null;
    // Both parts non-real (a complex numerator): the zero's parts take signs from Annex G's quotient, which are not followed.
    if (num.t === "C" && finiteSigned(num.re) && finiteSigned(num.im) && p.re && den.t === "R") {
      zeroOverInfinity = true;
      const zero = (s: PartSign): PartSign => ((s === "neg") !== negativeDen ? "-0" : "+0");
      return refineTyped({ t: "C", re: zero(num.re), im: zero(num.im) }, node);
    }
    // z / I(v) = (b/v) + i(−a/v). Both parts are signed zeros when a and b are finite and signed.
    if (num.t === "C" && finiteSigned(num.re) && finiteSigned(num.im) && !p.re && den.t === "I" && negativeDen !== null) {
      zeroOverInfinity = true;
      const vNeg = negativeDen;
      const reZ: PartSign = (num.im === "neg") !== vNeg ? "-0" : "+0";
      const imZ: PartSign = (num.re === "neg") !== vNeg ? "+0" : "-0";
      return refineTyped({ t: "C", re: reZ, im: imZ }, node);
    }
    if (num.t === "C" && (finiteSigned(num.re) || finiteSigned(num.im))) {
      zeroOverInfinity = true;
      unfollowedInfinityQuotient = true;
      return { t: "C", re: "?", im: "?" };
    }
    zeroOverInfinity = true;
    if (num.t === "R" && finiteSigned(num.re)) {
      const flip = (num.re === "neg") !== negativeDen;
      // a/(s·∞) is a real zero; a/(s·i∞) = −i·a/(s∞) is an imaginary one of the opposite sign.
      return refineTyped(p.re ? { t: "R", re: flip ? "-0" : "+0" } : { t: "I", im: flip ? "+0" : "-0" }, node);
    }
    if (num.t === "I" && finiteSigned(num.im)) {
      const flip = (num.im === "neg") !== negativeDen;
      // i·m/(s·∞) is an imaginary zero; i·m/(s·i∞) = m/(s∞) is a real one.
      return refineTyped(p.re ? { t: "I", im: flip ? "-0" : "+0" } : { t: "R", re: flip ? "-0" : "+0" }, node);
    }
    return null;
  }
  return null;
}

/** Key rows that are the ln of a −0 or of a complex zero (−∞ + πi), and what is built on them. */
const negativeLnRows = new WeakSet<Node>();

/** Key rows built on an infinity by any operation, a call included (atan(∞) is π/2, but its zero partner meets the infinity's parts). */
const infiniteOrigin = new WeakSet<Node>();

/** Key rows built on sin, cos or cosh of a number with a signed imaginary zero: that zero's sign is not followed. */
const unfollowedImagRows = new WeakSet<Node>();

/** Key rows that are an infinity over a non-real number: a direction off the axes that the row's type does not follow. */
const directedQuotientRows = new WeakSet<Node>();

/** Key rows that are sin, cos or tan of a nonzero argument landing on an exact zero (sin π), or its negation. */
const trigZeroRows = new WeakSet<Node>();

/** A typed zero that cancelled an i (exp(iπ)+1): its reciprocal is a complex infinity. */
const cancelledComplexZeroRows = new WeakSet<Node>();

/** A typed zero written with i whose signs are not proved: ln of it refuses, as the typed expression does. */
const unprovedLnZeros = new WeakSet<Node>();

/** Key rows that are such a call (sin i), or its negation: a zero real part the row's float does not show. */
const oddImaginaryRows = new WeakSet<Node>();

/** sin, tan, sinh, tanh, arcsin and artanh of an imaginary number are imaginary-axis values with a zero real part (sin i = 0 + 1.175i). */
function imaginaryOddCall(a: Ast): boolean {
  if (a.k !== "call" || a.args.length !== 1) return false;
  if (!["sin", "tan", "sinh", "tanh", "arcsin", "artanh"].includes(UNARY_ALIAS[a.name] ?? a.name)) return false;
  const t = typedOf.get(a.args[0] as Ast);
  return !!t && t.t === "I" && (t.im === "pos" || t.im === "neg");
}

/** −√(ln 0), √(−∞): a root of an infinity is +0 + ∞i (a zero real part beside an infinite imaginary one), whatever its sign.
 * Real √(+∞) stays real +∞ (typed R(pos)) and has no zero part. */
function rootOfInfinityAst(a: Ast, overflow = false): boolean {
  let inner = a;
  while (inner.k === "pre" && inner.name === "neg") inner = inner.arg;
  const realPos = (): boolean => {
    const t = typedOf.get(inner);
    return !!t && t.t === "R" && t.re === "pos";
  };
  if (inner.k === "pre") return inner.name === "sqrt" && !realPos() && astHoldsInfinity(inner.arg);
  if (inner.k !== "call") return false;
  const alias = UNARY_ALIAS[inner.name] ?? inner.name;
  if (alias === "sqrt") return !realPos() && inner.args.some((x) => astHoldsInfinity(x));
  // atan(±i) is 0 ± ∞i, the same shape.
  if (alias !== "arctan") return false;
  const held = foldedNodes.get(inner);
  if (!held || isUnverified(held) || isExactUnsure(held)) return false;
  if (mayBeInfinite(held) || recordedDirection(held) !== null || isNonfiniteNode(held)) return true;
  // atan of a finite number whose float overflowed (atan(−exp(800)), atan(−10^400)) is ±π/2 + a signed zero part, as atan(±∞) is.
  if (!overflow) return false;
  const arg = foldedNodes.get(inner.args[0] as Ast);
  return !!arg && overflowedFinite(arg);
}

/** A finite number whose float overflowed (exp(800), −10^400): no float reading, or an infinite one. */
function overflowedFinite(node: Node): boolean {
  if (isUnverified(node) || isExactUnsure(node)) return false;
  const v = readingOf(node);
  return isNonfiniteNode(node) || !v || !Number.isFinite(v.re) || !Number.isFinite(v.im);
}

/** A root of an infinity (rootOfInfinityAst) anywhere under this subtree. */
function holdsRootOfInfinity(root: Ast, overflow = false): boolean {
  const stack: Ast[] = [root];
  while (stack.length) {
    const a = stack.pop() as Ast;
    if (rootOfInfinityAst(a, overflow)) return true;
    for (const kid of astChildren(a)) stack.push(kid);
  }
  return false;
}

/** An infinity anywhere under this subtree (a typed ∞, or a node that may be one). */
function astHoldsInfinity(root: Ast): boolean {
  const stack: Ast[] = [root];
  while (stack.length) {
    const a = stack.pop() as Ast;
    if (infParts.has(a) || mayBeInfinite(foldedNodes.get(a) ?? (a.k === "n" ? a.node : ONE))) return true;
    for (const kid of astChildren(a)) stack.push(kid);
  }
  return false;
}

/**
 * sin, cos or tan of a nonzero argument that folds to an exact zero (sin(π), cos(π/2)): the zero's sign is not followed (the float
 * sin(π) is a tiny nonzero of either sign), so its reciprocal is not a signed infinity.
 */
/** The constant i, including a leaf the parser wrote for it. A real sqrt(−0) is typed C and is not this. */
function holdsNonReal(root: Ast): boolean {
  const stack: Ast[] = [root];
  while (stack.length) {
    const a = stack.pop() as Ast;
    if (a.k === "n" && (a.node === tI() || imagUnitLeaf.has(a))) return true;
    for (const kid of astChildren(a)) stack.push(kid);
  }
  return false;
}

/** On the tan-real shortcut, typedHere does not run: still refuse 1/tan(kπ). */
function noteTanTrigReciprocal(ast: Ast): void {
  if (ast.k === "bin" && ast.name === "/" && ast.args[1] && holdsTrigZero(ast.args[1])) infiniteTimesZeroPart = true;
  if (ast.k === "call" && (UNARY_ALIAS[ast.name] ?? ast.name) === "inv" && ast.args[0] && holdsTrigZero(ast.args[0])) infiniteTimesZeroPart = true;
  if (ast.k === "bin" && ast.name === "^" && ast.args[0] && ast.args[1] && holdsTrigZero(ast.args[0])) {
    const exp = foldedNodes.get(ast.args[1]);
    const n = exp ? provenInteger(exp) : undefined;
    if (n !== undefined && n < BigInt(0)) infiniteTimesZeroPart = true;
  }
}

function holdsTrigZero(root: Ast): boolean {
  const stack: Ast[] = [root];
  while (stack.length) {
    const a = stack.pop() as Ast;
    if (a.k === "call" && a.args.length === 1 && ["sin", "cos", "tan"].includes(UNARY_ALIAS[a.name] ?? a.name)) {
      const own = foldedNodes.get(a);
      const arg = foldedNodes.get(a.args[0] as Ast);
      if (own && arg && !isUnverified(own) && !isExactUnsure(own) && certifiedZeroSign(own) !== null && certifiedZeroSign(arg) === null) return true;
    }
    for (const kid of astChildren(a)) stack.push(kid);
  }
  return false;
}

/** A call to ln or log of an exact zero anywhere under this subtree (ln(−0) is −∞ + πi). */
function holdsLnOfZero(root: Ast): boolean {
  const stack: Ast[] = [root];
  while (stack.length) {
    const a = stack.pop() as Ast;
    if (a.k === "call" && a.args.length === 1 && ["ln", "log"].includes(a.name)) {
      const arg = foldedNodes.get(a.args[0] as Ast);
      if (arg && !isUnverified(arg) && !isExactUnsure(arg) && certifiedZeroSign(arg) !== null) return true;
    }
    for (const kid of astChildren(a)) stack.push(kid);
  }
  return false;
}

/** A value whose imaginary part is certified 0 by its range or exact value even where no float reads (tan(10^400 + 0i)). */
function imaginaryPartZero(node: Node): boolean {
  const known = knownValue(node);
  if (known) return known.im === 0;
  const im = rangeOf(node).im;
  return !!im && im.lo === 0 && im.hi === 0;
}

/** A zero made by a quotient, whose parts' signs the type does not follow, or follows as a +0 real part beside a −0 leaf. */
function zeroQuotientUnfollowed(arg: Ast, argNode: Node, t: Typed): boolean {
  let inner = arg;
  while (inner.k === "pre" && inner.name === "neg") inner = inner.arg;
  if (!(inner.k === "bin" && inner.name === "/")) return false;
  // A real quotient (0/(−∞)) and a number over a typed infinity (0/(i·∞)) keep their zeros as before.
  if (infParts.has(inner.args[1] as Ast) || (realAst(inner.args[0] as Ast).real && realAst(inner.args[1] as Ast).real)) return false;
  if (isUnverified(argNode) || isExactUnsure(argNode)) return false;
  const v = readingOf(argNode);
  if (!v || v.re !== 0 || v.im !== 0) return false;
  const unfollowed = t.t === "free" || (t.t === "C" && (unfollowedPart(t.re) || unfollowedPart(t.im))) || (t.t === "R" && unfollowedPart(t.re)) || (t.t === "I" && unfollowedPart(t.im));
  return unfollowed || (reOf(t) === "+0" && certifiedZeroSign(argNode) === -1);
}

function typedHere(ast: Ast, node: Node): Typed {
  const kid = (a: Ast | undefined): Typed => (a ? (typedOf.get(a) ?? FREE) : FREE);
  if (ast.k === "n") {
    if (nonFiniteLeaf.has(ast) && !isUnverified(node) && !isExactUnsure(node)) {
      infParts.set(ast, { re: true, im: false });
      return { t: "R", re: "pos" };
    }
    // A field or stack row that is a real infinity enters sums as the same typed ∞.
    const inf = ast.node.type === "var" || realLeaf.has(ast) || imagUnitLeaf.has(ast) ? null : infiniteLeaf(node);
    if (inf) {
      infParts.set(ast, inf.parts);
      return inf.typed;
    }
    return leafTyped(ast, node);
  }
  {
    const kids = astChildren(ast);
    // A nested sum or product has no type of its own (the chain is typed whole): its parts are read the same way.
    const kidTyped = (a: Ast): Typed | undefined => typedOf.get(a) ?? (a.k === "*" || a.k === "+" ? chainTyped(a, a.k) : undefined);
    const zeroPart = (a: Ast): boolean => {
      const t = kidTyped(a);
      if (!t) return false;
      if (t.t === "I") return t.im === "+0" || t.im === "-0";
      if (t.t !== "C") return false;
      if (t.im === "+0" || t.im === "-0") return true;
      // A complex-typed finite value whose imaginary sign no rule followed and which reads real (acos(1 − 0·i) − 3π/2): a zero part.
      if (t.im !== "?" && t.im !== "x") return false;
      const held = foldedNodes.get(a);
      const v = held && !isUnverified(held) && !isExactUnsure(held) ? readingOf(held) : null;
      return !!v && v.im === 0 && Number.isFinite(v.re);
    };
    const infiniteFactor = (a: Ast): boolean => infParts.has(a) || mayBeInfinite(foldedNodes.get(a) ?? ONE);
    const holdsInfinity = (x: Ast): boolean => infiniteFactor(x) || astChildren(x).some(holdsInfinity);
    // An infinity whose own imaginary part is a signed zero beside a signed real part: (ln 0 + (−i)·0).
    const signedReal = (a: Ast): boolean => {
      const t = kidTyped(a);
      return !!t && t.t === "C" && (t.re === "pos" || t.re === "neg");
    };
    const carries = (a: Ast): boolean => zeroPartInfinity.has(a) || (zeroPart(a) && signedReal(a) && infiniteFactor(a));
    const product = ast.k === "*" || (ast.k === "bin" && (ast.name === "/" || ast.name === "^"));
    const distinct = kids.some((z, k) => zeroPart(z) && kids.some((f, j) => j !== k && holdsInfinity(f)));
    if (product && (kids.some(carries) || distinct)) {
      // Dividing by C(±∞, ±0) is the quotient. The flag is for a zero part times an infinity.
      const dividing = ast.k === "bin" && ast.name === "/";
      const num = dividing ? ast.args[0] : undefined;
      const denAst = dividing ? ast.args[1] : undefined;
      const posRealAtanDen =
        !!denAst &&
        denAst.k === "call" &&
        denAst.args.length === 1 &&
        (UNARY_ALIAS[denAst.name] ?? denAst.name) === "arctan" &&
        realAst(denAst.args[0] as Ast).real &&
        (() => {
          const at = typedOf.get(denAst.args[0] as Ast);
          const nt = num ? kidTyped(num) : undefined;
          return at?.t === "R" && at.re === "pos" && nt?.t === "C" && nt.re === "pos" && nt.im === "+0";
        })();
      if (!(dividing && num && !carries(num) && (!distinct || posRealAtanDen))) infiniteTimesZeroPart = true;
    }
    // A finite complex number with a zero real part (tan(i·∞) is +0 + i, i·tan(...)) times an infinity: ∞·(±0) is NaN in Annex G.
    const imaginaryAxis = (t: Typed | undefined): boolean => !!t && (t.t === "I" || (t.t === "C" && (t.re === "+0" || t.re === "-0")));
    const zeroRe = (a: Ast): boolean => {
      const t = kidTyped(a);
      // An odd function of an imaginary number (tan(i·∞) = 0 + i) has a zero real part.
      if (a.k === "call" && ["sin", "tan", "sinh", "tanh", "arcsin", "artanh"].includes(UNARY_ALIAS[a.name] ?? a.name) && imaginaryAxis(typedOf.get(a.args[0] as Ast))) return true;
      // A negation or an integer power of one keeps a zero part: (tan(−i∞))^6 is −1 + 0i, and its inverse is 0 + i.
      if (a.k === "pre" && a.name === "neg") return zeroRe(a.arg);
      if (a.k === "bin" && a.name === "^" && a.args[1]) {
        const e = foldedNodes.get(a.args[1]);
        if (e && provenInteger(e) !== undefined && zeroRe(a.args[0] as Ast)) return true;
      }
      if (infiniteFactor(a)) return false;
      // atan of a real is a real and +0i in Annex G (typed real here): its +0i meets the infinity beside it.
      const holdsAtan = (x: Ast): boolean => (x.k === "call" && (UNARY_ALIAS[x.name] ?? x.name) === "arctan") || astChildren(x).some(holdsAtan);
      if (holdsAtan(a)) return true;
      return !!t && t.t === "C" && (t.re === "+0" || t.re === "-0");
    };
    if (ast.k === "*" && kids.some((z, k) => zeroRe(z) && kids.some((f, j) => j !== k && holdsInfinity(f)))) infiniteTimesZeroPart = true;
    // sqrt of an infinity is +0 + ∞i or ∞ + 0i (the zero part is real): beside another infinity it meets that zero part as NaN.
    // Real sqrt(+∞) is typed R(pos) with no zero part.
    const rootOfInfinity = (a: Ast): boolean => {
      let inner = a;
      // −√(ln 0) is −0 − ∞i: negated, it is still a zero part beside an infinite one.
      while (inner.k === "pre" && inner.name === "neg") inner = inner.arg;
      const it = typedOf.get(inner);
      if (it && it.t === "R" && it.re === "pos") return false;
      return (inner.k === "call" && (UNARY_ALIAS[inner.name] ?? inner.name) === "sqrt" && inner.args.some(holdsInfinity)) || (inner.k === "pre" && inner.name === "sqrt" && holdsInfinity(inner.arg));
    };
    if (ast.k === "*") {
      // The chain is flat: (√(ln 0)·(−i·∞))·3 meets the root and the infinity in one product.
      const factors = operandsOf(ast);
      if (factors.some((z, k) => rootOfInfinity(z) && factors.some((f, j) => j !== k && holdsInfinity(f)))) infiniteTimesZeroPart = true;
    }
    // The ln of a complex zero is −∞ beside a zero or π imaginary part, not a real infinity: times another infinity that part is NaN in Annex G.
    const lnOfZeroPart = (a: Ast): boolean => {
      if (a.k !== "call" || a.args.length !== 1 || !["ln", "log"].includes(a.name)) return false;
      const t = typedOf.get(a.args[0] as Ast);
      return !!t && (t.t === "I" || t.t === "C") && (zeroSign(imOf(t)) || zeroSign(reOf(t)));
    };
    if (ast.k === "*" && operandsOf(ast).some((z, k, all) => lnOfZeroPart(z) && all.some((f, j) => j !== k && holdsInfinity(f)))) infiniteTimesZeroPart = true;
    // exp of the ln of a zero that is not real (exp(−∞ + πi) is −0 + 0i) is a zero or an infinity whose parts take signs no type follows.
    if (ast.k === "call" && (UNARY_ALIAS[ast.name] ?? ast.name) === "exp" && ast.args.length === 1 && holdsLnOfZero(ast.args[0] as Ast) && typedOf.get(ast.args[0] as Ast)?.t !== "R" && !realAst(ast.args[0] as Ast).real) infiniteTimesZeroPart = true;
    // A real ±0 beside a non-real infinity ((i·∞)·0) is the indeterminate 0·∞ (a real infinity has its own named refusal).
    const realZero = (a: Ast): boolean => {
      const t = kidTyped(a);
      return !!t && t.t === "R" && (t.re === "+0" || t.re === "-0");
    };
    if (ast.k === "*" && kids.some((z) => realZero(z)) && kids.some((f) => holdsInfinity(f) && typedOf.get(f)?.t !== "R" && !realAst(f).real)) infiniteTimesZeroPart = true;
    // An infinity with a zero real part (−0 − i∞) raised to a power past ±1 is that infinity times itself, whose zero part meets
    // an infinite one in Annex G ((−0 − i∞)² has a NaN imaginary part): refused, not shown as 0 or ∞.
    if (ast.k === "bin" && ast.name === "^") {
      const base = ast.args[0];
      const bt = typedOf.get(base);
      const nodeOf = (a: Ast | undefined): Node | undefined => (a ? (foldedNodes.get(a) ?? (a.k === "n" ? a.node : undefined)) : undefined);
      const exp = nodeOf(ast.args[1]);
      const n = exp ? provenInteger(exp) : undefined;
      const zeroish = (s: PartSign): boolean => s === "+0" || s === "-0";
      // The square of an imaginary zero is the real −0. A proven integer power through 64 is a
      // refused terminal (markTypedZero), so it must not refuse the whole expression. Past 64,
      // and only then, the word's real 0 is still not that sign.
      if (bt && bt.t === "I" && zeroish(bt.im) && n !== undefined && n !== BigInt(0) && (n < BigInt(0) ? -n : n) >= BigInt(2) && n % BigInt(2) === BigInt(0) && (n < BigInt(0) ? -n : n) > BigInt(64)) infiniteTimesZeroPart = true;
      const baseNode = nodeOf(base);
      if (n !== undefined && n < BigInt(0) && baseNode && certifiedZeroSign(baseNode) !== null && holdsTrigZero(base)) infiniteTimesZeroPart = true;
      if (n !== undefined && n < BigInt(0) && baseNode && certifiedZeroSign(baseNode) !== null && bt?.t !== "I" && holdsNonReal(base)) infiniteTimesZeroPart = true;
      // A negative power of an infinity whose real sign no node records (−∞ − ∞), or of a non-real one (ln(−0) is −∞ + πi):
      // the zero it reads has parts whose signs are not followed, and the engine prints +0 for a −0.
      if (n !== undefined && n < BigInt(0) && baseNode && (mayBeInfinite(baseNode) || infiniteRows.has(baseNode)) && !isUnverified(baseNode) && !isExactUnsure(baseNode) && !isUnverified(node) && !isExactUnsure(node) && bt?.t !== "I" && !(bt?.t === "R" && n % BigInt(2) === BigInt(0)) && (realInfinitySign(baseNode) === null || bt?.t === "C")) {
        const zeroPower = readingOf(node);
        if (zeroPower && zeroPower.re === 0 && zeroPower.im === 0) infiniteTimesZeroPart = true;
      }
      // An even power of a zero whose type is not followed (a quotient by an infinity): the real −0 it should be reads 0.
      if (bt && bt.t !== "R" && !realAst(base).real && (bt.t === "free" || holdsInfinity(base)) && baseNode && n !== undefined && (n < BigInt(0) ? -n : n) >= BigInt(2) && n % BigInt(2) === BigInt(0) && !isUnverified(baseNode) && !isExactUnsure(baseNode)) {
        const v = readingOf(baseNode);
        if (v && v.re === 0 && v.im === 0) infiniteTimesZeroPart = true;
      }
      // A negative power of an imaginary zero (i − i) is an infinity on the imaginary axis whose direction the circuit does not hold.
      if (bt && bt.t === "I" && zeroish(bt.im) && n !== undefined && n < BigInt(0)) infiniteTimesZeroPart = true;
      // A complex infinity (−∞ + πi, 1 − ln(0·i)) times itself is C99's ∞·(a part that boxes to 0): NaN, not an infinity or a 0.
      if (bt && bt.t === "C" && n !== undefined && (n >= BigInt(2) || n <= BigInt(-2)) && baseNode && (infParts.has(base) || mayBeInfinite(baseNode) || infiniteRows.has(baseNode)) && !isUnverified(baseNode) && !isExactUnsure(baseNode)) infiniteTimesZeroPart = true;
      // exp of an infinity off the real axis (exp(π − ln(0·i)) = ∞ + 0i) is one too.
      if (n !== undefined && (n >= BigInt(2) || n <= BigInt(-2)) && baseNode && !isUnverified(baseNode) && !isExactUnsure(baseNode) && base.k === "call" && (UNARY_ALIAS[base.name] ?? base.name) === "exp" && base.args.length === 1) {
        const expArg = typedOf.get(base.args[0] as Ast);
        if (expArg && (expArg.t === "C" || expArg.t === "I") && astHoldsInfinity(base.args[0] as Ast)) infiniteTimesZeroPart = true;
      }
      // A power past 1 or any negative power of a root of an infinity (+0 + ∞i): its zero part meets the infinite one, or the quotient's zero has signed parts.
      if (n !== undefined && (n >= BigInt(2) || n <= BigInt(-1)) && rootOfInfinityAst(base)) infiniteTimesZeroPart = true;
      // A negative power of a root of an infinity (1/(−0 − ∞i) is −0 + 0i): the zero's parts are not followed.
      if (n !== undefined && n < BigInt(0) && baseNode && sqrtOfInfinity.has(baseNode) && !isUnverified(baseNode)) infiniteTimesZeroPart = true;
      // A power past ±1 of the ln of a complex zero (−∞ + 0i times itself meets ∞·0): NaN in Annex G, not an infinity.
      if (n !== undefined && (n >= BigInt(2) || n <= BigInt(-2)) && baseNode && lnOfComplexZeroRows.has(baseNode) && !isUnverified(baseNode)) infiniteTimesZeroPart = true;
      const infiniteBase = infParts.has(base) || (!!baseNode && (mayBeInfinite(baseNode) || sqrtOfInfinity.has(baseNode)));
      // A power past ±1 of an infinity whose type is not followed (sqrt(−∞)² is −∞ + NaN·i in Annex G).
      const rv = baseNode ? readingOf(baseNode) : null;
      if (bt && bt.t === "free" && infiniteBase && !(rv && rv.im === 0) && n !== undefined && (n < BigInt(0) ? -n : n) >= BigInt(2)) infiniteTimesZeroPart = true;
      // A key row built on the sqrt of an infinity is typed imaginary, but its real zero is a signed one (sqrtOfInfinity).
      const zeroPartBase = !!bt && ((bt.t === "C" && (zeroish(bt.re) || zeroish(bt.im) || (!!baseNode && sqrtOfInfinity.has(baseNode)))) || (bt.t === "I" && !!baseNode && sqrtOfInfinity.has(baseNode)));
      if (zeroPartBase && infiniteBase && !(n === BigInt(1) || n === BigInt(0) || (n === BigInt(-1) && bt.t === "I" && !(baseNode && sqrtOfInfinity.has(baseNode))))) infiniteTimesZeroPart = true;
    }
    if (kids.some(carries) || (kids.some(zeroPart) && kids.some(infiniteFactor))) zeroPartInfinity.add(ast);
  }
  if (isUnverified(node) || isExactUnsure(node)) return FREE;
  // A value with a typed ∞ in it is followed only where infiniteTyped says; everything else is untyped.
  if (astChildren(ast).some((a) => infParts.has(a))) return infiniteTyped(ast, node) ?? FREE;
  if (ast.k === "+" || ast.k === "*") {
    return refineTyped(chainTyped(ast, ast.k), node);
  }
  if (ast.k === "pre") {
    if (ast.name === "neg") return refineTyped(negTyped(kid(ast.arg)), node);
    return callTyped("sqrt", kid(ast.arg), node, foldedNodes.get(ast.arg) ?? node);
  }
  if (ast.k === "call") {
    const arg = ast.args[0];
    const argNode = arg ? foldedNodes.get(arg) : undefined;
    if (ast.args.length !== 1 || !arg || !argNode) return refineTyped(UNKNOWN_C, node);
    // A call on a zero that a quotient made, whose signs the type does not follow or contradicts (0/(−2 + 0i) is +0 − 0i beside a −0
    // leaf, (10^400)/ln(i − i) has parts of no type): the call reads the leaf's sign, not the quotient's, so it is refused.
    if (zeroQuotientUnfollowed(arg, argNode, kid(arg))) infiniteTimesZeroPart = true;
    // A call on an infinity over a non-real number ((∞ + 0i)/(1 + 2i) has the direction −63°): the quotient's type is not followed, and a
    // call on it would read it as the real infinity (ln drops the −π/4). A directed pure-axis quotient (±∞/±i) keeps its direction.
    if (arg.k === "bin" && arg.name === "/" && infParts.has(arg.args[0] as Ast) && !infParts.has(arg.args[1] as Ast) && ["C", "I"].includes(kid(arg.args[1]).t) && !(kid(arg.args[1]).t === "I" && recordedDirection(argNode) !== null)) infiniteTimesZeroPart = true;
    const callName = UNARY_ALIAS[ast.name] ?? ast.name;
    if (callName === "inv" && certifiedZeroSign(argNode) !== null && (holdsTrigZero(arg) || (kid(arg).t !== "I" && holdsNonReal(arg)))) infiniteTimesZeroPart = true;
    return callTyped(callName, kid(arg), node, argNode);
  }
  const [l, r] = ast.args;
  const a = kid(l);
  const b = kid(r);
  if (ast.name === "-") return refineTyped(cancelledZeros(addTyped(a, negTyped(b)), ast, [a, b]), node);
  if (ast.name === "/") {
    // A quotient by an imaginary zero ((10^400·i − 10^400·i) or i−i) is an infinity on the imaginary axis;
    // when settleDivByTypedZero did not settle it to an exact axis infinity, refuse.
    const settledAxisInf =
      !touchesCancellation(r) &&
      ((a.t === "R" && (a.re === "pos" || a.re === "neg")) || (a.t === "I" && (a.im === "pos" || a.im === "neg"))) &&
      !isUnverified(node) &&
      !isExactUnsure(node);
    if (b.t === "I" && (b.im === "+0" || b.im === "-0") && a.t !== "free" && !settledAxisInf) infiniteTimesZeroPart = true;
    // A complex number whose real part is 0 (sqrt(−4), tan(−i·∞)) over a real zero: the real part is 0/0, NaN in Annex G,
    // where an imaginary type (i/0) is just the infinity on the axis.
    {
      const top = l ? foldedNodes.get(l) : undefined;
      const bottom = r ? foldedNodes.get(r) : undefined;
      if (top && bottom && a.t !== "I" && a.t !== "R" && !isUnverified(top) && !isExactUnsure(top) && !isUnverified(bottom) && !isExactUnsure(bottom) && !isComplexZero(bottom)) {
        const tv = readingOf(top);
        const bv = readingOf(bottom);
        const zeroBottom = !!bv && bv.re === 0 && bv.im === 0 && (certifiedZeroSign(bottom) !== null || astHoldsInfinity(r as Ast));
        // Either part of the numerator is a zero: its own 0/0 is NaN. An odd function of an imaginary number (sin i) has a zero real part,
        // and a complex type whose imaginary part is a zero or reads real (tan(−10^400 + 0·i)) has a zero imaginary one.
        const zeroPartOver =
          (tv && tv.re === 0 && tv.im !== 0) ||
          (a.t === "C" && (zeroSign(a.re) || zeroSign(a.im) || ((a.im === "?" || a.im === "x") && ((!!tv && tv.im === 0 && Number.isFinite(tv.re)) || imaginaryPartZero(top))))) ||
          (!!l && (imaginaryOddCall(l) || (l.k === "n" && oddImaginaryRows.has(l.node))));
        if (zeroBottom && zeroPartOver) infiniteTimesZeroPart = true;
      }
    }
    // A finite nonzero number over a real infinity (ln 0, −∞, a recorded pole) is a zero: a real
    // one takes the sign of the quotient, and a non-real one has parts whose signs are not followed.
    const num = l ? foldedNodes.get(l) : undefined;
    const den = r ? foldedNodes.get(r) : undefined;
    const pole = den && num && !isUnverified(den) && !isExactUnsure(den) && !mayBeInfinite(num) && !isUnverified(num) && !isExactUnsure(num) ? realInfinitySign(den) : null;
    if (pole !== null && a.t !== "free" && (b.t === "R" || (b.t === "free" && den && plusZeroLog(den)))) {
      zeroOverInfinity = true;
      if (a.t === "R" && finiteSigned(a.re)) return refineTyped({ t: "R", re: (a.re === "neg") !== (pole === -1) ? "-0" : "+0" }, node);
      if (a.t === "I" && finiteSigned(a.im)) return refineTyped({ t: "I", im: (a.im === "neg") !== (pole === -1) ? "-0" : "+0" }, node);
      // Complex over a real infinity is part by part (G.5.1): each part's zero has the sign of its quotient.
      if (a.t === "C" && finiteSigned(a.re) && finiteSigned(a.im)) {
        const zero = (s: PartSign): PartSign => ((s === "neg") !== (pole === -1) ? "-0" : "+0");
        return refineTyped({ t: "C", re: zero(a.re), im: zero(a.im) }, node);
      }
      if (a.t === "C" && (finiteSigned(a.re) || finiteSigned(a.im))) {
        unfollowedInfinityQuotient = true;
        return { t: "C", re: "?", im: "?" };
      }
    }
    // A value over a non-real infinity can be a zero whose parts take signs from the quotient.
    if (den && mayBeInfinite(den)) zeroOverInfinity = true;
    // A number over a root of an infinity (+0 + ∞i) is a zero with both parts signed ((−10^52)/(0 + ∞i) is +0 − 0i): not followed,
    // except where annexInfQuotient already certified both signed zeros from a finite complex numerator whose parts are proved
    // nonzero and agree with float ((1 + i)/atan(i) = +0 − 0i), or where the denominator is a finite real atan(±∞ or ±overflow) = ±π/2
    // with either a numerator whose parts are both proved nonzero ((1 + i)/atan(±∞)) or a positive denominator with C(pos, +0) ((1 + 0*i)/atan(10^400)).
    const finiteRealAtanSafe = (() => {
      if (!r || !den || r.k !== "call" || r.args.length !== 1 || (UNARY_ALIAS[r.name] ?? r.name) !== "arctan") return false;
      if (recordedDirection(den) !== null) return false;
      const rArg = r.args[0] as Ast;
      if (!realAst(rArg).real) return false;
      const rArgT = typedOf.get(rArg);
      const dv = readingOf(den);
      const rb = realBounds(den);
      const pos = (rArgT?.t === "R" && rArgT.re === "pos") || (!!dv && Number.isFinite(dv.re) && dv.im === 0 && dv.re > 1) || (!!rb && rb.lo > 1 && imaginaryPartZero(den));
      const neg = (rArgT?.t === "R" && rArgT.re === "neg") || (!!dv && Number.isFinite(dv.re) && dv.im === 0 && dv.re < -1) || (!!rb && rb.hi < -1 && imaginaryPartZero(den));
      if (!pos && !neg) return false;
      if (a.t === "C" && finiteSigned(a.re) && finiteSigned(a.im)) return true;
      return a.t === "C" && a.re === "pos" && a.im === "+0" && pos;
    })();
    if (r && !finiteRealAtanSafe && (rootOfInfinityAst(r) || (holdsRootOfInfinity(r, true) && !(!!l && realAst(l).real && realAst(r).real)))) {
      if (rootOfInfinityAst(r)) {
        const nv = num ? readingOf(num) : null;
        const provedComplexNum =
          a.t === "C" &&
          finiteSigned(a.re) &&
          finiteSigned(a.im) &&
          !!nv &&
          Number.isFinite(nv.re) &&
          Number.isFinite(nv.im) &&
          Math.abs(nv.re) > 1e-8 &&
          Math.abs(nv.im) > 1e-8 &&
          (nv.re < 0) === (a.re === "neg") &&
          (nv.im < 0) === (a.im === "neg");
        if (provedComplexNum && certifiedInfQuotient(node) && node.type === "input") {
          return {
            t: "C",
            re: Object.is(node.value.re, -0) ? "-0" : "+0",
            im: Object.is(node.value.im, -0) ? "-0" : "+0",
          };
        }
      }
      infiniteTimesZeroPart = true;
    }
    // A number over an odd function of an imaginary infinity (tan(i∞) = +0 + i): its zero real part gives the quotient signed parts no type follows.
    if (r && r.k === "call" && r.args.length === 1 && ["sin", "tan", "sinh", "tanh"].includes(UNARY_ALIAS[r.name] ?? r.name)) {
      const argT = typedOf.get(r.args[0] as Ast);
      if (argT && (argT.t === "I" || (argT.t === "C" && zeroSign(argT.re))) && astHoldsInfinity(r.args[0] as Ast)) infiniteTimesZeroPart = true;
    }
    if (r && den && certifiedZeroSign(den) !== null && holdsTrigZero(r)) infiniteTimesZeroPart = true;
    // A reciprocal of a zero that cancelled a non-real part (1/(exp(iπ)+1), 1/(1+0i−1))
    // is a complex infinity, not the real +∞ of 1/0. An imaginary zero (1/(0·i)) stays on its axis.
    if (r && den && certifiedZeroSign(den) !== null && b.t !== "I" && holdsNonReal(r)) infiniteTimesZeroPart = true;
    const quotient = refineTyped(cancelledZeros(divTyped(a, b), ast, [a, b]), node);
    // A finite non-real number over any other infinity (a recorded direction, i·∞): a zero whose parts
    // take their signs from Annex G's complex quotient, which divTyped does not follow.
    const infinite = !!den && !isUnverified(den) && !isExactUnsure(den) && (mayBeInfinite(den) || recordedDirection(den) !== null || pole !== null);
    if (infinite && a.t === "C" && !!num && !mayBeInfinite(num) && !isUnverified(num) && !isExactUnsure(num) && quotient.t === "C" && (unfollowedPart(quotient.re) || unfollowedPart(quotient.im))) {
      unfollowedInfinityQuotient = true;
    }
    return quotient;
  }
  if (a.t === "free" || b.t === "free") return FREE;
  const base = foldedNodes.get(l);
  const power = r ? foldedNodes.get(r) : undefined;
  // z^1 is z, with its zeros.
  if (power && provenInteger(power) === BigInt(1)) return refineTyped(a, node);
  // A square is followed as z·z where that lands on a real or on a zero side: i^2·3 is
  // the real −3, and (−0 + 2i)^2 is −4 − 0i.
  // A cube and the higher powers go one factor at a time (z^3 = z·z^2): (−a − 0i)^3 is −0
  // below the axis, where the power word's float has noise and no zero to read.
  // i^3 is imaginary (−i), not a complex value with an unknown real part: without
  // that type, i^3·e^800 overflowed and asinh refused the real zero's sign.
  const wholePower = r && r.k === "n" && foldedNodes.get(r) ? provenInteger(foldedNodes.get(r) as Node) : undefined;
  if (wholePower !== undefined && wholePower >= BigInt(2) && wholePower <= BigInt(64) && a.t !== "R") {
    let powered = cancelledZeros(mulTyped(a, a), ast, [a]);
    for (let k = 2; k < Number(wholePower); k += 1) powered = cancelledZeros(mulTyped(powered, a), ast, [a]);
    const imagPower = powered.t === "I" && (finiteSigned(powered.im) || zeroSign(powered.im));
    if (powered.t === "R" || imagPower || (powered.t === "C" && (powered.im === "+0" || powered.im === "-0"))) return refineTyped(powered, node);
  }
  const bounds = base ? realBounds(base) : null;
  const exponent = foldedNodes.get(r);
  const whole = integerLiteral(r) || (!!exponent && provenInteger(exponent) !== undefined);
  // A real zero to a positive whole power keeps its sign for an odd power and is +0 for an even one (pow(−0, 2) is +0).
  if (a.t === "R" && b.t === "R" && zeroSign(a.re) && exponent) {
    const k = provenInteger(exponent);
    if (k !== undefined && k >= BigInt(1)) return refineTyped({ t: "R", re: k % BigInt(2) === BigInt(0) ? "+0" : a.re }, node);
  }
  const posBase = (a.t === "R" && a.re === "pos") || (!!bounds && bounds.lo > 0);
  if (a.t === "R" && b.t === "R" && (posBase || whole)) {
    const finite = !(base && mayBeInfinite(base)) && !(exponent && mayBeInfinite(exponent));
    return refineTyped({ t: "R", re: posBase && finite ? "pos" : "?" }, node);
  }
  return refineTyped(UNKNOWN_C, node);
}

let lastRootTyped: Typed = FREE;

/** A fresh refused leaf: no word carries it, so no other route reads a bank for it. */
function refusedLeaf(): Node {
  taintCount += 1;
  return markUnverified(input({ re: Number.NaN, im: Number.NaN }, `unverified-from:${taintCount}`));
}

/**
 * The argument arcsin or arccos reads. A real is Im +0, the circuit's own
 * reading. A complex value whose imaginary part is −0 is stamped (noteCutImag),
 * and the library and the ball take the other bank from the stamp. A zero
 * whose sign was not followed, on or past ±1, is refused: either bank could be
 * the answer. Null means refuse.
 */
function cutArgument(t: Typed, node: Node): Node | null {
  if (t.t !== "C" || isUnverified(node) || isExactUnsure(node)) return node;
  const im = t.im;
  if (im === "pos" || im === "neg" || im === "nz") return node;
  const known = knownValue(node);
  if (known && (!Number.isFinite(known.re) || !Number.isFinite(known.im))) return node;
  if (known && known.re === 0) return node;
  if (im === "+0") return cutImagOf(node) === null || cutImagOf(node) === 1 ? node : noteCutImag(node, 1);
  if (im === "-0") return cutImagOf(node) === -1 ? node : noteCutImag(node, -1);
  const iv = rangeOf(node).im;
  if (iv && (iv.lo > 0 || iv.hi < 0)) return node;
  const imZero = known ? known.im === 0 : !!iv && iv.lo === 0 && iv.hi === 0;
  if (im === "x" && !imZero) return node;
  const re = realBounds(node);
  if (re && re.lo > -1 && re.hi < 1) return node;
  if (!imZero) return cutImagOf(node) === 0 ? node : noteCutImag(node, 0);
  return null;
}

/**
 * The argument arsinh reads. On the imaginary axis past ±i, arsinh takes its bank
 * from the sign of the real zero (library.ts noteAxisReal): an imaginary type is
 * promoted with +0, and a complex value keeps the zero its operations left. A
 * zero whose sign was not followed gets no mark, and the library refuses there.
 */
function asinhArgument(t: Typed, node: Node): Node {
  if (isUnverified(node) || isExactUnsure(node) || axisRealSign(node) !== undefined) return node;
  const re = realBounds(node);
  if (re && (re.lo > 0 || re.hi < 0)) return node;
  // A real infinity (0^(−2/3)) is off the imaginary axis.
  if (realInfinitySign(node) !== null) return node;
  const v = readingOf(node);
  // Not proven on the axis: the type says so (imaginary, or a ±0 real part) only
  // if the float, where there is one, agrees that the real part is 0.
  // An overflowed float says nothing about the parts: −i·e^800 reads (−∞, 0).
  const float = v && Number.isFinite(v.re) && Number.isFinite(v.im) ? v : null;
  if (!(re && re.lo === 0 && re.hi === 0) && float && !(Math.abs(float.re) <= Math.abs(float.im) * 1e-12)) return node;
  // Between −i and i there is no cut (±i themselves are the branch points).
  if (factsOf(node).imaginaryUnit || !mayBePastImaginaryUnit(node)) return node;
  const sign = t.t === "I" ? 1 : t.t === "C" && t.re === "+0" ? 1 : t.t === "C" && t.re === "-0" ? -1 : null;
  // A real part that cancelled, with no range or float: its zero's sign is not known.
  // Nor is it for an unfollowed real part whose float overflowed (a stack row whose
  // type is C with re "?", not an I-typed power): the closed form picked a bank
  // there by rounding, and a sum read it.
  const overflowed = !!v && !float && !Number.isNaN(v.re) && !Number.isNaN(v.im);
  if (sign === null && !float && !re && t.t === "C" && (t.re === "x" || (overflowed && t.re === "?"))) return refusedLeaf();
  return sign === null ? node : noteAxisReal(node, sign);
}

/**
 * The argument arcosh reads. A complex value with imaginary −0 on its cut x < 1
 * is stamped (noteCutImag) so ball-inv.ts reads the lower bank; a zero whose sign
 * was not followed on the cut is refused. Null means refuse.
 */
function acoshArgument(t: Typed, node: Node): Node | null {
  if (t.t !== "C" || isUnverified(node) || isExactUnsure(node)) return node;
  if (t.im === "pos" || t.im === "neg" || t.im === "nz") return node;
  const known = knownValue(node);
  if (known && (!Number.isFinite(known.re) || !Number.isFinite(known.im))) return node;
  if (t.im === "+0") return cutImagOf(node) === null || cutImagOf(node) === 1 ? node : noteCutImag(node, 1);
  if (t.im === "-0") return cutImagOf(node) === -1 ? node : noteCutImag(node, -1);
  const iv = rangeOf(node).im;
  if (iv && (iv.lo > 0 || iv.hi < 0)) return node;
  const imZero = known ? known.im === 0 : !!iv && iv.lo === 0 && iv.hi === 0;
  if (t.im === "x" && !imZero) return node;
  const re = realBounds(node);
  if (re && re.lo >= 1) return node;
  if (t.im === "?" && !imZero) return cutImagOf(node) === 0 ? node : noteCutImag(node, 0);
  return null;
}

/**
 * The argument ln, sqrt, log or a power base reads. A real typed with Im −0
 * (−3 − 0i) is stamped so the library sees the lower bank (library.ts lowerBankCut).
 * A followed −0 is read from below (noteLowerBank). An unknown zero sign is refused,
 * since the gates take the upper bank.
 */
function lowerBankArgument(t: Typed | undefined, node: Node): Node {
  if (!t || t.t !== "C" || t.im === "+0" || t.im === "pos" || t.im === "neg" || t.im === "nz" || isUnverified(node) || isExactUnsure(node) || isComplexZero(node)) return node;
  // −0 is the lower bank; any other zero sign was not followed (x·x at x = −0 + 3i
  // is −9 − 0i), so it is stamped the same way and refused on the cut as well. The
  // stamp is on a fresh node that only this ln, sqrt or power reads.
  // A positive real part is off the cut of ln, sqrt and a power, whatever the zero.
  if (t.re === "pos") return node;
  // A signed complex zero already carries both signs. Stamping the lower bank
  // hides them and refuses ln(−0 − 0i).
  if ((t.re === "+0" || t.re === "-0") && t.im === "-0" && node.type === "input") return node;
  // A real infinity already carries its imaginary zero on the input. Stamping the
  // lower bank would hide that sign and refuse the infinite magnitude.
  if (t.im === "-0" && realInfinitySign(node) !== null) return node;
  // A followed −0 is read from below the cut, and the library answers there.
  if (t.im === "-0") return noteLowerBank(node);
  if (cutImagOf(node) === -1) return node;
  const known = knownValue(node);
  const iv = rangeOf(node).im;
  const imZero = known ? known.im === 0 : !!iv && iv.lo === 0 && iv.hi === 0;
  return imZero ? noteCutImag(node, -1) : node;
}

/**
 * The type a value keeps when it leaves the parser as a field or a stack row.
 * A complex value with a real value is stamped with its imaginary zero, on a
 * fresh node, so the next expression reads 2 − 0i and not the real 2.
 */
function stampLeaving(t: Typed, node: Node): Node {
  if (t.t !== "C" || isUnverified(node) || isExactUnsure(node) || isComplexZero(node)) return node;
  const im = t.im;
  if (im === "pos" || im === "neg" || im === "nz") return node;
  const known = knownValue(node);
  const range = rangeOf(node);
  const reOff = known ? known.re !== 0 && Number.isFinite(known.re) : !!range.re && (range.re.lo > 0 || range.re.hi < 0);
  const imZero = known ? known.im === 0 : range.im?.lo === 0 && range.im?.hi === 0;
  if (!reOff || !imZero) return node;
  const sign = im === "+0" ? 1 : im === "-0" ? -1 : 0;
  return cutImagOf(node) === sign ? node : noteCutImag(node, sign);
}

/** A field's value. A complex field keeps the sign of its imaginary zero (stampLeaving). */
export function compileField(source: string): Node {
  lastRootTyped = FREE;
  zeroOverInfinity = false;
  const node = compileExpression(source, {});
  // A field is read by what is built on it.
  if (lastDirectedRecovery) return refusedOffAxis();
  const t = lastRootTyped;
  // A field on the imaginary axis keeps its type beside the node, so its exact facts
  // stay: x·x at the field i is −1 with imaginary +0, and asinh(2·x) knows the real
  // zero's sign. A shared node two fields type differently is not read (noteKeyType).
  if (!isUnverified(node) && !isExactUnsure(node) && !isComplexZero(node)) {
    const v = readingOf(node);
    const noFloat = !v || Number.isNaN(v.re) || Number.isNaN(v.im);
    const axisType = t.t === "I" || (t.t === "C" && (t.re === "+0" || t.re === "-0"));
    // An axis type is kept whatever the float says: i·((e^40 + 3) − (e^40 + ½)) reads 0.
    // So is a real part that cancelled with no float to settle it: (acosh(−½) + 2) − 2.
    const cancelled = noFloat && t.t === "C" && t.re === "x";
    // A −0 with no range to hold a stamp: (π + 10^(−30))/π − 0·i, for arcsin and arccos.
    const unstamped = t.t === "C" && t.im === "-0" && !rangeOf(node).re;
    // A real past float range has no range either: x·i at −e^800 is imaginary.
    const overflowed = !noFloat && !(Number.isFinite(v.re) && Number.isFinite(v.im));
    if (axisType || cancelled || unstamped || (overflowed && t.t === "R") || (!noFloat && v.im !== 0 && Math.abs(v.re) <= Math.abs(v.im) * 1e-12)) noteKeyType(node, t);
  }
  // A complex-zero field that is −0 in a part keeps that type: its leaf reads
  // +0, and the keys took sqrt(x − 4) at x = 0 − 0·i as 2i and ln(x) at x = −0 + 0·i as −∞.
  if (isComplexZero(node) && t.t !== "free" && (reOf(t) === "-0" || imOf(t) === "-0")) noteKeyType(node, t);
  // A bank-built value is not followed into a loaded word, which reads cuts in gates (sqrt(−4−0i) + 1, then (x−1)²).
  if (readsBankBuilt(node)) return refusedLeaf();
  // A zero from a quotient by ∞ with a −0 part (1/(i·∞)): the word's gates read +0 there.
  // An infinity that itself has a −0 part (−∞ − 0i) is not that zero.
  if (t.t !== "free" && (reOf(t) === "-0" || imOf(t) === "-0") && (zeroOverInfinity || mayBeInfinite(node)) && !isComplexZero(node) && realInfinitySign(node) === null) return refusedLeaf();
  const field = stampLeaving(t, node);
  if (t.t === "C" && t.re === "-0") markNegRealField(field);
  return field;
}

/**
 * The argument a key press reads. arcsin and arccos read the stack row's
 * type (cutArgument), and arcosh refuses a −0 on its cut (acoshArgument);
 * null refuses the press.
 */
export function keyArgument(name: string, arg: Node): Node | null {
  const fn = UNARY_ALIAS[name] ?? name;
  if (fn === "arcosh") return acoshArgument(nodeTyped(arg), arg);
  if (fn === "arsinh" || fn === "arctan") return asinhArgument(nodeTyped(arg), arg);
  // Read the row's imaginary zero as typed expressions do (lowerBankArgument):
  // a followed −0 takes the lower bank, +0 takes the upper bank, and an unknown
  // zero sign on the negative real axis is stamped so the cut refuses instead of
  // certifying the upper bank.
  if (fn === "sqrt" || fn === "ln" || fn === "log") {
    return lowerBankArgument(nodeTyped(arg), arg);
  }
  if (fn !== "arcsin" && fn !== "arccos" && fn !== "artanh") return arg;
  return cutArgument(nodeTyped(arg), arg);
}

/** A refused key press: a fresh leaf, so the refusal stays off shared nodes. */
export function refusedKey(): Node {
  return refusedLeaf();
}

/** The node each folded subexpression produced, for the parent's complex-zero guard. */
const foldedNodes = new WeakMap<Ast, Node>();

/**
 * A real ±∞ or a real ±0 beside an imaginary zero (0·i). The zero folds to the
 * shared real 0, which drops Im −0. The type still has it: −∞ − 0i, +0 − 0i.
 */
function imagZeroOnto(leftAst: Ast, rightAst: Ast, left: Node, right: Node, sub: boolean): Node | null {
  const lt = typedOf.get(leftAst);
  const rt = typedOf.get(rightAst);
  if (!lt || !rt || rt.t !== "I" || (rt.im !== "+0" && rt.im !== "-0")) return null;
  const imNeg = sub ? rt.im === "+0" : rt.im === "-0";
  if (realInfinitySign(left) !== null) return realInfinityImag(left, imNeg);
  if (lt.t === "R" && (lt.re === "+0" || lt.re === "-0")) return signedComplexZero(lt.re === "-0", imNeg);
  return null;
}

/**
 * I(±0) beside a real ±0, with the imaginary zero on the left. Its sign stays.
 * Subtraction negates the real zero: i·0 − 0 is −0 + 0i, and ln of that is −∞ + πi.
 */
function imagBesideReal(imagAst: Ast, realAst: Ast, sub: boolean): Node | null {
  const it = typedOf.get(imagAst);
  const rt = typedOf.get(realAst);
  if (!it || !rt || it.t !== "I" || (it.im !== "+0" && it.im !== "-0")) return null;
  if (rt.t !== "R" || (rt.re !== "+0" && rt.re !== "-0")) return null;
  const realNeg = rt.re === "-0";
  return signedComplexZero(sub ? !realNeg : realNeg, it.im === "-0");
}

function foldAstBuild(ast: Ast): Node {
  if (ast.k === "n") return ast.node;
  // Flattening would split (a+b)+(-(a+b)) into a, b, and -(a+b), so the identical nodes never meet.
  if (ast.k === "+" && holdsNegatedGroup(ast)) {
    const parts = ast.args.map(foldAst);
    const first = parts[0];
    if (!first) throw new EmlError("The expression ended early.");
    return parts.slice(1).reduce((sum, part) => refuseFrom([sum, part], userAdd(sum, part)), first);
  }
  if (ast.k === "+" || ast.k === "*") {
    const flat = flattenAssoc(ast, ast.k);
    const parts = flat.map(foldAst);
    if (ast.k === "+" && flat.length === 2 && parts[0] && parts[1] && flat[0] && flat[1]) {
      const glued = imagZeroOnto(flat[0], flat[1], parts[0], parts[1], false) ?? imagZeroOnto(flat[1], flat[0], parts[1], parts[0], false);
      if (glued) return refuseFrom(parts, glued);
    }
    return refuseFrom(parts, ast.k === "*" ? productOf(parts) : balanced("+", parts));
  }
  if (ast.k === "pre") {
    const arg = foldAst(ast.arg);
    if (ast.name === "sqrt" && unresolvedImagBank("sqrt", typedOf.get(ast.arg), arg)) return refusedForSign(refusedLeaf());
    return refuseFrom([arg], ast.name === "neg" ? userNeg(arg) : tSqrt(lowerBankArgument(typedOf.get(ast.arg), arg)));
  }
  if (ast.k === "call") {
    const args = ast.args.map(foldAst);
    const fn = UNARY_ALIAS[ast.name] ?? ast.name;
    const only = ast.args[0];
    if (CUT_FNS.has(fn) && args.length === 1 && only && args[0] && unresolvedImagBank(fn, typedOf.get(only), args[0])) return refusedForSign(refusedLeaf());
    if (INVERSE_FNS.has(fn) && args.length === 1 && only && args[0]) noteHugeReal(only, args[0]);
    if ((fn === "arcsin" || fn === "arccos" || fn === "arcosh" || fn === "artanh") && args.length === 1 && only && args[0]) {
      const arg = fn === "arcosh" ? acoshArgument(typedOf.get(only) ?? FREE, args[0]) : cutArgument(typedOf.get(only) ?? FREE, args[0]);
      if (!arg) return refusedLeaf();
      args[0] = arg;
    }
    if ((fn === "arsinh" || fn === "arctan") && args.length === 1 && only && args[0]) args[0] = asinhArgument(typedOf.get(only) ?? FREE, args[0]);
    if (fn === "ln" || fn === "log" || fn === "sqrt" || fn === "pow") {
      ast.args.forEach((a, k) => {
        if (fn === "pow" && k > 0) return;
        const n = args[k];
        if (n) args[k] = lowerBankArgument(typedOf.get(a), n);
      });
    }
    return refuseFrom(args, applyNode(ast.name, args));
  }
  const left = foldAst(ast.args[0]);
  const right = foldAst(ast.args[1]);
  const pair = [left, right];
  if (ast.name === "-") {
    const glued = imagZeroOnto(ast.args[0], ast.args[1], left, right, true) ?? imagBesideReal(ast.args[0], ast.args[1], true);
    return refuseFrom(pair, glued ?? userSub(left, right));
  }
  if (ast.name === "/") {
    noteNumeratorSign(ast.args[0], left, right);
    return refuseFrom(pair, tDiv(overflowAsSign(ast.args[0], left, right), right));
  }
  // ln of a complex or imaginary zero is the complex infinity −∞ ± 0i, and cpow of it is not defined: 0^ln(−0·i)
  // printed 0 and 0.5^ln(2·i − 2·i) printed ∞. e^ of it is exp, which is defined (+0).
  if (ast.name === "^" && complexInfiniteExponent(left, ast.args[1], right)) return refusedForSign(refusedLeaf());
  // C99 Annex G: cpow(0, ±0i) and cpow(±0i, ±0i) are NaN, never 1.
  if (isNonRealZeroOperand(ast.args[1], right) && isZeroOrBadBase(ast.args[0], left)) {
    return refusedForSign(refusedLeaf());
  }
  // x^0 is 1 even when the exponent's sign was refused. refuseFrom would drop that 1.
  const powered = tPow(lowerBankArgument(ast.args[0] ? typedOf.get(ast.args[0]) : undefined, left), right);
  if (isZeroExponent(right)) return powered;
  return refuseFrom(pair, powered);
}

/**
 * A numerator over a real infinity whose own sign the library cannot read ((π/6)^0.5 has no
 * range): its typed sign is handed over when its float is finite, nonzero and agrees. The
 * zero the quotient makes takes that sign (Annex G: 1/(−∞) is −0).
 */
function noteNumeratorSign(l: Ast | undefined, left: Node, right: Node): void {
  if (!l || (realInfinitySign(right) === null && !recordedDirection(right))) return;
  const t = typedOf.get(l);
  if (!t || t.t !== "R" || !finiteSigned(t.re) || isUnverified(left) || isExactUnsure(left)) return;
  const v = readingOf(left);
  if (!v || !Number.isFinite(v.re) || !(Math.abs(v.im) <= Math.abs(v.re) * 1e-9) || v.re === 0 || Math.sign(v.re) !== (t.re === "pos" ? 1 : -1)) return;
  noteParsedRealSign(left, t.re === "pos" ? 1 : -1);
}

/**
 * A finite real that overflows float (exp(800)) over a real infinity is the signed zero of the quotient's sign (G.5.1: a finite x
 * over ±∞ is ±0 whatever x's size). Its float reads ∞ and the library holds no sign for it, so the numerator is read as ±1: the
 * zero takes the same sign, and the parser's type is what says that sign.
 */
function overflowAsSign(l: Ast | undefined, left: Node, right: Node): Node {
  const direction = recordedDirection(right);
  if (!l || realInfinitySign(right) === null || (direction && direction.quarter % 2 !== 0) || isUnverified(right) || isExactUnsure(right)) return left;
  if (isUnverified(left) || isExactUnsure(left) || factsOf(left).infinity?.kind !== "overflow") return left;
  const t = typedOf.get(l);
  if (!t || t.t !== "R" || !finiteSigned(t.re)) return left;
  return t.re === "pos" ? ONE : userNeg(ONE);
}

/** Stack-key counterpart to overflowAsSign: a finite real overflow (exp(800)) over a real ±∞ takes the quotient's zero sign. */
export function keyDivNumerator(left: Node, right: Node): Node {
  const direction = recordedDirection(right);
  if (realInfinitySign(right) === null || (direction && direction.quarter % 2 !== 0) || isUnverified(right) || isExactUnsure(right)) return left;
  if (complexInfiniteRows.has(right) || lnOfComplexZeroRows.has(right)) return left;
  if (isUnverified(left) || isExactUnsure(left) || factsOf(left).infinity?.kind !== "overflow") return left;
  const t = nodeTyped(left);
  if (t.t !== "R" || !finiteSigned(t.re)) return left;
  return t.re === "pos" ? ONE : userNeg(ONE);
}

export function compileExpression(source: string, variables: Record<string, Node>): Node {
  return isolateCircuit(() => {
    const root = compileNested(source, variables);
    // A trig angle past 10^15 under the root is refused; the root's own trig or
    // pole note already says the angle is too large.
    const note = precisionNoteOf(root);
    const own = note?.kind === "trig" || note?.kind === "pole";
    if (builtHugeAngle() && !own && root.type === "eml") markExactUnsure(root);
    return root;
  });
}

/**
 * The fold walks nested calls on the JavaScript stack. About 3000 nested exp( or
 * 5000 unary minus signs overflowed it, and the screen showed the engine's
 * "Maximum call stack size exceeded".
 */
function compileNested(source: string, variables: Record<string, Node>): Node {
  try {
    return compileParsed(source, variables);
  } catch (err) {
    if (err instanceof RangeError) throw new EmlError("The expression is nested too deeply.");
    throw err;
  }
}

function compileParsed(source: string, variables: Record<string, Node>): Node {
  unfollowedInfinityQuotient = false;
  const stack: Ast[] = [];
  for (const item of toRpn(tokenize(source))) {
    if (item.k === "num") {
      const leaf: Ast = { k: "n", node: literalNode(item.text) };
      const g = literalGaussian(item.text);
      if (g) leafGaussian.set(leaf, g);
      const trimmed = item.text.trim();
      if (/^(?:inf|infinity|∞)$/i.test(trimmed)) {
        realLeaf.set(leaf, Infinity);
        nonFiniteLeaf.add(leaf);
      } else {
        realLeaf.set(leaf, Number(item.text));
        const mant = trimmed.split(/[eE]/)[0] ?? "";
        const neg = mant.startsWith("-");
        literalSignLeaf.set(leaf, /[1-9]/.test(mant) ? (neg ? "neg" : "pos") : neg ? "-0" : "+0");
      }
      if (/^\d+$/.test(trimmed)) integerLeaf.add(leaf);
      stack.push(leaf);
      continue;
    }
    if (item.k === "const") {
      const leaf: Ast = { k: "n", node: item.name === "pi" ? tPi() : item.name === "e" ? tE() : tI() };
      if (item.name === "i") {
        leafGaussian.set(leaf, { re: { n: BigInt(0), d: BigInt(1) }, im: { n: BigInt(1), d: BigInt(1) } });
        imagUnitLeaf.add(leaf);
      }
      if (item.name !== "i") {
        realLeaf.set(leaf, item.name === "pi" ? Math.PI : Math.E);
        literalSignLeaf.set(leaf, "pos");
      }
      stack.push(leaf);
      continue;
    }
    if (item.k === "var") {
      const node = variables[item.name];
      if (!node) throw new EmlError(`Give ${item.name} a value first.`);
      stack.push({ k: "n", node });
      continue;
    }
    if (item.k === "call") {
      if (stack.length < item.argc) throw new EmlError("The expression ended early.");
      const args = stack.splice(stack.length - item.argc, item.argc);
      stack.push({ k: "call", name: item.name, args });
      continue;
    }
    if (item.name === "neg" || item.name === "sqrt") {
      const arg = stack.pop();
      if (!arg) throw new EmlError("The expression ended early.");
      stack.push({ k: "pre", name: item.name, arg });
      continue;
    }
    const right = stack.pop();
    const left = stack.pop();
    if (!left || !right) throw new EmlError("The expression ended early.");
    if (item.name === "+" || item.name === "*") stack.push({ k: item.name, args: [left, right] });
    else stack.push({ k: "bin", name: item.name, args: [left, right] });
  }
  const root = stack.pop();
  if (!root || stack.length) throw new EmlError("The expression has an extra symbol.");
  zeroOverInfinity = false;
  infiniteTimesZeroPart = false;
  offAxisZeros = [];
  directedRecoveries = [];
  lastDirectedRecovery = false;
  const node = foldAst(root);
  if (offAxisZeros.length || offAxisRefused.has(node)) return refusedOffAxis();
  if (directedRecoveries.length) {
    const only = directedRecoveries.length === 1 ? directedRecoveries[0] : undefined;
    if (!only || only.ast !== root || !recoveredZeroSound(only.fn, only.args, node)) return refusedOffAxis();
    lastDirectedRecovery = true;
  }
  noteHugeReal(root, node);
  if (infiniteTimesZeroPart) return refusedForSign(refusedLeaf());
  lastRootTyped = typedOf.get(root) ?? FREE;
  // A finite number over a non-real infinity is a zero whose parts take signs from Annex G's quotient
  // (−0 + 0i for π / (−sqrt(ln 0))). Those signs are not followed and the zero prints the same
  // either way, so a root that is such a zero is refused rather than shown as 0.
  const rootT = lastRootTyped;
  if (zeroOverInfinity && unfollowedZero(rootT, node)) return refusedLeaf();
  const exact = complexGaussian(root);
  if (exact) learn(node, { gaussian: exact });
  const rootType = typedOf.get(root) ?? FREE;
  const refused = refusedUnfollowedZero(rootType, node);
  if (refused) return refused;
  // An imaginary zero has the real part +0 (no promotion before a sum): −(i·0) is −0i, and prints 0 where its −0 leaf printed −0.
  if (printsNegativeForPositiveZero(rootType, node)) {
    if (rootType.t === "R" && rootType.re === "+0") {
      const marked = markTypedZero(rootType);
      if (marked) return noteCompiledZeroForKeys(root, marked);
    }
    return refusedLeaf();
  }
  // −2·((0.1 + 0.2)·i − 0.3·i) is 0 − 0i. No leaf certifies that zero and the engine printed −0, a −0 real part.
  if (rootType.t === "I" && rootType.im === "-0" && certifiedZeroSign(node) === null && !isUnverified(node) && !isExactUnsure(node) && !dependsOnUnverified(node) && hasCancellationDust(node)) return noteCompiledZeroForKeys(root, markFollowedImagZero("-0"));
  if (rootType.t === "I" && (rootType.im === "+0" || rootType.im === "-0") && certifiedZeroSign(node) !== null && !isUnverified(node)) {
    const showsNegImag = rootType.im === "-0" && (cutImagOf(node) === -1 || (node.type === "input" && Object.is(node.value.im, -0)));
    if (rootType.im === "-0" && !showsNegImag) return noteCompiledZeroForKeys(root, markFollowedImagZero("-0"));
    if (rootType.im === "+0" && imaginaryZeroOnNegativeLeaf(node)) return noteCompiledZeroForKeys(root, markFollowedImagZero("+0"));
  }
  const kept = keepComplexZero(root, node);
  const moved = withNegRealZero(rootType, kept);
  // A real −0 that no leaf holds (the product of two imaginary zeros): the terminal records it.
  // A live −0 leaf is not that sign (INV-T).
  if (moved === kept && rootType.t === "R" && rootType.re === "-0" && !isUnverified(kept) && !isExactUnsure(kept)) {
    const v = readingOf(kept);
    if (v && Object.is(v.re, 0) && v.im === 0) {
      const marked = markTypedZero(rootType);
      if (marked) return noteCompiledZeroForKeys(root, marked);
    }
  }
  if (typedZeroOf.has(moved)) return noteCompiledZeroForKeys(root, moved);
  return noteCompiledZeroForKeys(root, moved);
}

/**
 * A later key press has no AST. tan(π) folds to the shared 0, so the root is a
 * fresh zero the reciprocal can refuse. A zero that cancelled an i is marked
 * the same way: inv(exp(iπ)+1) is a complex infinity, not +∞.
 */
function noteCompiledZeroForKeys(root: Ast, node: Node): Node {
  if (isUnverified(node) || isExactUnsure(node) || certifiedZeroSign(node) === null) return node;
  let out = node;
  if (holdsTrigZero(root)) {
    if (sharedRow(out)) {
      out = naiveSub(ONE, ONE);
      markRecognized(out);
      markProvenReal(out);
    }
    trigZeroRows.add(out);
  }
  const rootT = typedOf.get(root);
  if (holdsNonReal(root) && rootT?.t !== "I") cancelledComplexZeroRows.add(out);
  if (holdsNonReal(root) && lnZeroUnproved(rootT, out, out, true)) unprovedLnZeros.add(out);
  return out;
}

/** A real or complex zero typed with real part +0 whose node is the −0 leaf. */
function printsNegativeForPositiveZero(t: Typed, node: Node): boolean {
  return (t.t === "R" || t.t === "C") && t.re === "+0" && imaginaryZeroOnNegativeLeaf(node);
}

/** A float reading that is not exactly 0: the zero came from a cancellation, whose sign the gates made up. */
function hasCancellationDust(node: Node): boolean {
  const v = readingOf(node);
  return !!v && (v.re !== 0 || v.im !== 0);
}

/** A certified zero that prints −0 (a −0 leaf), for a value whose type says it is imaginary with real part +0. */
function imaginaryZeroOnNegativeLeaf(node: Node): boolean {
  return !isUnverified(node) && !isExactUnsure(node) && !dependsOnUnverified(node) && certifiedZeroSign(node) === -1;
}

/** A literal as an exact rational: 10, 2.5, 1e-3. */
function literalGaussian(text: string): Gaussian | null {
  const m = /^(\d*)(?:\.(\d*))?(?:[eE]([+-]?\d+))?$/.exec(text.trim());
  if (!m || !(m[1] || m[2])) return null;
  const frac = m[2] ?? "";
  const exp = Number(m[3] ?? "0") - frac.length;
  if (!Number.isInteger(exp) || Math.abs(exp) > 1200) return null;
  const digits = BigInt(`${m[1]}${frac}` || "0");
  const ten = BigInt(10) ** BigInt(Math.abs(exp));
  const re = exp >= 0 ? { n: digits * ten, d: BigInt(1) } : { n: digits, d: ten };
  return { re, im: { n: BigInt(0), d: BigInt(1) } };
}

/**
 * The exact value of an expression the user wrote with i, numbers, +, −, ·, /
 * and integer powers, such as (10^200 + i)/(10^200 − i) − 1. The exact pass
 * reads x − 1 near 1 and can lose the square under the linear term; this is
 * the value it is compared with (gaussianReport in exact.ts). A real
 * expression has its rational and decimal facts and gets none.
 */
function complexGaussian(root: Ast): Gaussian | null {
  let complex = false;
  const pending: Ast[] = [root];
  while (pending.length) {
    const ast = pending.pop();
    if (!ast) continue;
    if (ast.k === "n") {
      const g = leafGaussian.get(ast);
      if (g && g.im.n !== BigInt(0)) complex = true;
    } else if (ast.k === "pre") pending.push(ast.arg);
    else pending.push(...ast.args);
  }
  if (!complex) return null;
  return gaussianOfAst(root);
}

const REF_UNARY: Record<string, (z: C) => C> = {
  exp: cexp,
  ln: clogPrincipal,
  sqrt: (z) => cpow(z, c(0.5)),
  sqr: (z) => cmul(z, z),
  inv: (z) => cdiv(c(1), z),
  half: (z) => cdiv(z, c(2)),
  minus: cneg,
  sin: csin,
  cos: ccos,
  tan: ctan,
  sinh: csinh,
  cosh: ccosh,
  tanh: ctanh,
  arcsin: casin,
  arccos: cacos,
  arctan: catan,
  arsinh: casinh,
  arcosh: cacosh,
  artanh: catanh,
  sigma: (z) => cdiv(c(1), cadd(c(1), cexp(cneg(z)))),
  abs: (z) => (z.im === 0 ? c(Math.abs(z.re)) : c(NaN)),
};

function applyRef(name: string, args: C[]): C {
  const z = args[0];
  const w = args[1];
  if (!z) return { re: NaN, im: NaN };
  if (name === "log" && !w) return clogPrincipal(z);
  const key = UNARY_ALIAS[name] ?? name;
  if (w && Object.hasOwn(binaryCalls, key)) return binaryCalls[key as keyof typeof binaryCalls].ref(z, w);
  const unary = REF_UNARY[key];
  return unary ? unary(z) : { re: NaN, im: NaN };
}

function refNumber(text: string): C {
  if (text === "inf") return c(Infinity);
  const value = Number(text);
  if (Number.isNaN(value)) throw new EmlError(`Cannot read the number ${text}.`);
  return c(value);
}

function refNeg(value: C): C {
  if (value.im === 0 && value.re === 0 && !Object.is(value.re, -0)) return { re: -0, im: 0 };
  return cneg(value);
}

/** The same expression on an ordinary complex calculator, for comparison. */
export function referenceExpression(source: string, variables: Record<string, C>): C | null {
  try {
    const stack: C[] = [];
    for (const item of toRpn(tokenize(source))) {
      if (item.k === "num") {
        stack.push(refNumber(item.text));
        continue;
      }
      if (item.k === "const") {
        stack.push(item.name === "pi" ? c(Math.PI) : item.name === "e" ? c(Math.E) : c(0, 1));
        continue;
      }
      if (item.k === "var") {
        stack.push(variables[item.name] ?? { re: NaN, im: NaN });
        continue;
      }
      if (item.k === "call") {
        const args = stack.splice(stack.length - item.argc, item.argc);
        stack.push(applyRef(item.name, args));
        continue;
      }
      if (item.name === "neg" || item.name === "sqrt") {
        const arg = stack.pop();
        if (!arg) return null;
        stack.push(item.name === "neg" ? refNeg(arg) : cpow(arg, c(0.5)));
        continue;
      }
      const right = stack.pop();
      const left = stack.pop();
      if (!left || !right) return null;
      if (item.name === "+") stack.push(cadd(left, right));
      else if (item.name === "-") stack.push(csub(left, right));
      else if (item.name === "*") stack.push(cmul(left, right));
      else if (item.name === "/") stack.push(cdiv(left, right));
      else stack.push(cpow(left, right));
    }
    return stack.length === 1 ? stack[0] ?? null : null;
  } catch {
    return null;
  }
}

/**
 * How the screen compares a result with an ordinary calculator.
 * A reference that collapsed to 0 while the printed value did not is float underflow,
 * including ln(1+10^(−130)), whose addend never reaches the float sum.
 */
export function agreementNote(caption: string, value: C, variables: Record<string, C>, text: string): string | null {
  const ref = referenceExpression(caption, variables);
  if (!ref || !isUsable(ref)) return null;
  const refZero = ref.re === 0 && (ref.im === 0 || Object.is(ref.im, -0));
  // A ball bound "|Re| < 10^−N" / "|Im| < 10^−N" is neither 0 nor a value a float reading can be checked against (ball-engine.md §4).
  if (isWholeBoundText(text)) return null;
  const textZero = text.trim() === "0" || text.trim() === "−0" || text.trim() === "-0";
  if (refZero && !textZero) return "float underflows";
  if (isUsable(value) && formatC(value) === formatC(ref)) return "matches the usual value";
  if (/tan\s*\(\s*pi\s*\/\s*2\s*\)/i.test(preprocess(caption))) {
    return "near a pole: this π/2 is not the mathematical pole, and the digits depend on the engine";
  }
  return `usual value ${formatC(ref)}`;
}
