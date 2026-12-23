/**
 * Bit-Motif & Tamari Graph Miner for constant EML binary programs.
 *
 * Run via: npx tsx scripts/binary-mine.ts
 */
import bestKnown from "../lib/eml/best-known.json";
import {
  binaryProgramInfo,
  binaryToFormula,
  binaryToRpn,
  maxBinaryProgram,
  minBinaryProgram,
  nextBinaryProgram,
  rpnToBinary,
} from "../lib/eml/binary";
import { type C } from "../lib/eml/complex";
import { evaluateReport, nodeFromRpn } from "../lib/eml/node";

// ---------------------------------------------------------------------------
// Helpers: AST spans, symbolic stack trace, evaluation
// ---------------------------------------------------------------------------

type AstNode =
  | { kind: "one"; start: number; end: number }
  | { kind: "eml"; start: number; end: number; left: AstNode; right: AstNode };

function parseAst(bits: string): AstNode {
  const stack: AstNode[] = [];
  for (let i = 0; i < bits.length; i += 1) {
    if (bits[i] === "1") {
      stack.push({ kind: "one", start: i, end: i + 1 });
    } else {
      const right = stack.pop()!;
      const left = stack.pop()!;
      stack.push({ kind: "eml", start: left.start, end: i + 1, left, right });
    }
  }
  if (stack.length !== 1) throw new Error(`Invalid binary program: ${bits}`);
  return stack[0]!;
}

function collectSubtrees(node: AstNode, out: AstNode[] = []): AstNode[] {
  out.push(node);
  if (node.kind === "eml") {
    collectSubtrees(node.left, out);
    collectSubtrees(node.right, out);
  }
  return out;
}

function fmtC(v: C, digits = 8): string {
  if (!Number.isFinite(v.re) || !Number.isFinite(v.im)) {
    return `(${v.re}, ${v.im}i)`;
  }
  const reStr = Math.abs(v.re) < 1e-14 ? "0" : v.re.toPrecision(digits).replace(/\.?0+(?=e|$)/, "");
  if (Math.abs(v.im) < 1e-14) return reStr;
  const sign = v.im >= 0 ? "+" : "-";
  const imStr = Math.abs(v.im).toPrecision(digits).replace(/\.?0+(?=e|$)/, "");
  return `${reStr}${sign}${imStr}i`;
}

function evalBinaryConst(bits: string): { value: C; finite: boolean; touchedLn0: boolean; overflowed: boolean } {
  const node = nodeFromRpn(binaryToRpn(bits).split(""));
  const rep = evaluateReport(node);
  const finite = Number.isFinite(rep.value.re) && Number.isFinite(rep.value.im) && !rep.overflowed;
  return { value: rep.value, finite, touchedLn0: rep.touchedLn0, overflowed: rep.overflowed };
}

function safeBinaryToRpn(bits: string): string {
  return bits.length === 0 ? "" : binaryToRpn(bits);
}

function evalCircumfix(pre: string, suf: string, x: C): C | null {
  const tokens = `${safeBinaryToRpn(pre)}x${safeBinaryToRpn(suf)}`.split("");
  const node = nodeFromRpn(tokens);
  const rep = evaluateReport(node, { x });
  if (!Number.isFinite(rep.value.re) || !Number.isFinite(rep.value.im) || rep.overflowed) return null;
  return rep.value;
}

// ---------------------------------------------------------------------------
// Symbolic stack combinator decoder for arbitrary bit suffixes
// ---------------------------------------------------------------------------

type StackEffect = {
  consumed: number;
  produced: number;
  formula: string;
  minHeightDrop: number;
  netDelta: number;
};

function decodeSuffixCombinator(sufBits: string): StackEffect {
  let height = 0;
  let minHeight = 0;
  let hasZero = false;
  for (const b of sufBits) {
    if (b === "0") hasZero = true;
    height += b === "1" ? 1 : -1;
    if (height < minHeight) minHeight = height;
  }
  // Every '0' pops 2 and pushes 1, so running height must stay >= 1 whenever a '0' finishes.
  const needed = hasZero ? Math.max(0, 1 - minHeight) : 0;
  // Stack before suffix: [s0, s1, ..., s_{needed-1}] with s_{needed-1} on top
  const stack: string[] = [];
  for (let i = 0; i < needed; i += 1) {
    stack.push(`s${i}`);
  }
  for (const b of sufBits) {
    if (b === "1") {
      stack.push("1");
    } else {
      const right = stack.pop()!;
      const left = stack.pop()!;
      stack.push(`E(${left}, ${right})`);
    }
  }
  return {
    consumed: needed,
    produced: stack.length,
    formula: stack.join(" | "),
    minHeightDrop: minHeight,
    netDelta: height,
  };
}

/**
 * Evaluate the stack state right before `suffixLen` bits of a valid binary program,
 * showing the actual stack values consumed by the suffix.
 */
function inspectStackBeforeSuffix(bits: string, suffixLen: number): { prefixStack: Array<{ rpn: string; val: C }>; suffixEffect: StackEffect } {
  const prefix = bits.slice(0, bits.length - suffixLen);
  const suffix = bits.slice(bits.length - suffixLen);
  const stack: string[] = [];
  for (const b of prefix) {
    if (b === "1") {
      stack.push("1");
    } else {
      const right = stack.pop()!;
      const left = stack.pop()!;
      stack.push(`${left}${right}E`);
    }
  }
  const prefixStack = stack.map((rpn) => ({
    rpn,
    val: evaluateReport(nodeFromRpn(rpn.split(""))).value,
  }));
  return { prefixStack, suffixEffect: decodeSuffixCombinator(suffix) };
}

// ---------------------------------------------------------------------------
// Algebraic function recognizer for unary circumfixes (pre, suf)
// ---------------------------------------------------------------------------

const cExp = (z: C): C => {
  const m = Math.exp(z.re);
  return { re: m * Math.cos(z.im), im: m * Math.sin(z.im) };
};
const cLog = (z: C): C => ({
  re: Math.log(Math.hypot(z.re, z.im)),
  im: z.re < 0 && z.im === 0 ? -Math.PI : Math.atan2(z.im, z.re),
});
const cAdd = (a: C, b: C): C => ({ re: a.re + b.re, im: a.im + b.im });
const cSub = (a: C, b: C): C => ({ re: a.re - b.re, im: a.im - b.im });
const cMul = (a: C, b: C): C => ({ re: a.re * b.re - a.im * b.im, im: a.re * b.im + a.im * b.re });
const cDiv = (a: C, b: C): C => {
  const d = b.re * b.re + b.im * b.im;
  return { re: (a.re * b.re + a.im * b.im) / d, im: (a.im * b.re - a.re * b.im) / d };
};
const E_C: C = { re: Math.E, im: 0 };
const ONE_C: C = { re: 1, im: 0 };
const EE_C: C = { re: Math.exp(Math.E), im: 0 };

type KnownFn = { name: string; fn: (x: C) => C };

const KNOWN_UNARY_FNS: KnownFn[] = [
  { name: "x", fn: (x) => x },
  { name: "exp(x)", fn: (x) => cExp(x) },
  { name: "exp(x) - 1", fn: (x) => cSub(cExp(x), ONE_C) },
  { name: "exp(x) + 1", fn: (x) => cAdd(cExp(x), ONE_C) },
  { name: "1 - exp(x)", fn: (x) => cSub(ONE_C, cExp(x)) },
  { name: "e - exp(x)", fn: (x) => cSub(E_C, cExp(x)) },
  { name: "exp(x) - e", fn: (x) => cSub(cExp(x), E_C) },
  { name: "ln(x)", fn: (x) => cLog(x) },
  { name: "-ln(x)", fn: (x) => cSub({ re: 0, im: 0 }, cLog(x)) },
  { name: "e - ln(x)", fn: (x) => cSub(E_C, cLog(x)) },
  { name: "e - 1 - ln(x)", fn: (x) => cSub(cSub(E_C, ONE_C), cLog(x)) },
  { name: "ln(x) - 1", fn: (x) => cSub(cLog(x), ONE_C) },
  { name: "ln(x) + 1", fn: (x) => cAdd(cLog(x), ONE_C) },
  { name: "1 - ln(x)", fn: (x) => cSub(ONE_C, cLog(x)) },
  { name: "e - x", fn: (x) => cSub(E_C, x) },
  { name: "x - e", fn: (x) => cSub(x, E_C) },
  { name: "x - 1", fn: (x) => cSub(x, ONE_C) },
  { name: "x + 1", fn: (x) => cAdd(x, ONE_C) },
  { name: "1 - x", fn: (x) => cSub(ONE_C, x) },
  { name: "-x", fn: (x) => ({ re: -x.re, im: -x.im }) },
  { name: "1/x", fn: (x) => cDiv(ONE_C, x) },
  { name: "-1/x", fn: (x) => cDiv({ re: -1, im: 0 }, x) },
  { name: "e/x", fn: (x) => cDiv(E_C, x) },
  { name: "x/e", fn: (x) => cDiv(x, E_C) },
  { name: "e*x", fn: (x) => cMul(E_C, x) },
  { name: "x - 2", fn: (x) => cSub(x, { re: 2, im: 0 }) },
  { name: "e - 1 - x", fn: (x) => cSub({ re: Math.E - 1, im: 0 }, x) },
  { name: "exp(exp(x))", fn: (x) => cExp(cExp(x)) },
  { name: "exp(exp(x)) - 1", fn: (x) => cSub(cExp(cExp(x)), ONE_C) },
  { name: "exp(exp(x) - 1)", fn: (x) => cExp(cSub(cExp(x), ONE_C)) },
  { name: "exp(exp(x) - 1) - 1", fn: (x) => cSub(cExp(cSub(cExp(x), ONE_C)), ONE_C) },
  { name: "e - exp(x) + 1", fn: (x) => cAdd(cSub(E_C, cExp(x)), ONE_C) },
  { name: "e - exp(exp(x))", fn: (x) => cSub(E_C, cExp(cExp(x))) },
  { name: "exp(e - x)", fn: (x) => cExp(cSub(E_C, x)) },
  { name: "exp(e - x) - 1", fn: (x) => cSub(cExp(cSub(E_C, x)), ONE_C) },
  { name: "exp(e - ln(x)) = e^e / x", fn: (x) => cDiv(EE_C, x) },
  { name: "e^e / x - 1", fn: (x) => cSub(cDiv(EE_C, x), ONE_C) },
  { name: "e - ln(exp(x) - 1)", fn: (x) => cSub(E_C, cLog(cSub(cExp(x), ONE_C))) },
  { name: "ln(exp(x) - 1)", fn: (x) => cLog(cSub(cExp(x), ONE_C)) },
  { name: "e - ln(e - x)", fn: (x) => cSub(E_C, cLog(cSub(E_C, x))) },
  { name: "ln(e - x)", fn: (x) => cLog(cSub(E_C, x)) },
  { name: "e - ln(e - ln(x))", fn: (x) => cSub(E_C, cLog(cSub(E_C, cLog(x)))) },
  { name: "ln(e - ln(x))", fn: (x) => cLog(cSub(E_C, cLog(x))) },
  { name: "e - ln(ln(x))", fn: (x) => cSub(E_C, cLog(cLog(x))) },
  { name: "ln(ln(x))", fn: (x) => cLog(cLog(x)) },
  { name: "exp(x) - ln(e - 1)", fn: (x) => cSub(cExp(x), cLog({ re: Math.E - 1, im: 0 })) },
  { name: "exp(e - 1) - ln(x)", fn: (x) => cSub({ re: Math.exp(Math.E - 1), im: 0 }, cLog(x)) },
  { name: "e^e - ln(x)", fn: (x) => cSub(EE_C, cLog(x)) },
  { name: "e^e - x", fn: (x) => cSub(EE_C, x) },
  { name: "exp(e - 1) - x", fn: (x) => cSub({ re: Math.exp(Math.E - 1), im: 0 }, x) },
  { name: "e^e - exp(x)", fn: (x) => cSub(EE_C, cExp(x)) },
  { name: "exp(x) - (e - 1)", fn: (x) => cSub(cExp(x), { re: Math.E - 1, im: 0 }) },
  { name: "exp(x) - ln(e - 1)", fn: (x) => cSub(cExp(x), { re: Math.log(Math.E - 1), im: 0 }) },
  { name: "exp(-x)", fn: (x) => cExp({ re: -x.re, im: -x.im }) },
  { name: "exp(-x) - 1", fn: (x) => cSub(cExp({ re: -x.re, im: -x.im }), ONE_C) },
  { name: "exp(1/x)", fn: (x) => cExp(cDiv(ONE_C, x)) },
  { name: "exp(x - 1)", fn: (x) => cExp(cSub(x, ONE_C)) },
  { name: "exp(1 - x)", fn: (x) => cExp(cSub(ONE_C, x)) },
  { name: "exp(x) - ln(x)", fn: (x) => cSub(cExp(x), cLog(x)) },
  { name: "exp(x) - x", fn: (x) => cSub(cExp(x), x) },
  { name: "x - ln(x)", fn: (x) => cSub(x, cLog(x)) },
  { name: "x + ln(x)", fn: (x) => cAdd(x, cLog(x)) },
  { name: "exp(e - ln(x)) - ln(e) = e^e/x - 1", fn: (x) => cSub(cDiv(EE_C, x), ONE_C) },
  { name: "exp(x) / e = exp(x - 1)", fn: (x) => cDiv(cExp(x), E_C) },
  { name: "ln(x - 1)", fn: (x) => cLog(cSub(x, ONE_C)) },
  { name: "ln(x + 1)", fn: (x) => cLog(cAdd(x, ONE_C)) },
  { name: "ln(1 - x)", fn: (x) => cLog(cSub(ONE_C, x)) },
  { name: "x / (x - 1)", fn: (x) => cDiv(x, cSub(x, ONE_C)) },
  { name: "1 / (1 - x)", fn: (x) => cDiv(ONE_C, cSub(ONE_C, x)) },
  { name: "1 / (x - 1)", fn: (x) => cDiv(ONE_C, cSub(x, ONE_C)) },
  { name: "1 / (x + 1)", fn: (x) => cDiv(ONE_C, cAdd(x, ONE_C)) },
  { name: "1 / ln(x)", fn: (x) => cDiv(ONE_C, cLog(x)) },
  { name: "1 / (e - x)", fn: (x) => cDiv(ONE_C, cSub(E_C, x)) },
  { name: "1 / (e - ln(x))", fn: (x) => cDiv(ONE_C, cSub(E_C, cLog(x))) },
  { name: "x / (e - 1)", fn: (x) => cDiv(x, { re: Math.E - 1, im: 0 }) },
  { name: "x^2", fn: (x) => cMul(x, x) },
  { name: "sqrt(x)", fn: (x) => cExp(cMul({ re: 0.5, im: 0 }, cLog(x))) },
  { name: "x / 2", fn: (x) => ({ re: x.re / 2, im: x.im / 2 }) },
  { name: "2 * x", fn: (x) => ({ re: x.re * 2, im: x.im * 2 }) },
  { name: "-x - 1", fn: (x) => ({ re: -x.re - 1, im: -x.im }) },
  { name: "1 - 1/x", fn: (x) => cSub(ONE_C, cDiv(ONE_C, x)) },
  { name: "1/x - 1", fn: (x) => cSub(cDiv(ONE_C, x), ONE_C) },
  { name: "e - 1/x", fn: (x) => cSub(E_C, cDiv(ONE_C, x)) },
  { name: "e + x", fn: (x) => cAdd(E_C, x) },
  { name: "e + ln(x)", fn: (x) => cAdd(E_C, cLog(x)) },
  { name: "e - 1 + x", fn: (x) => cAdd({ re: Math.E - 1, im: 0 }, x) },
  { name: "ln(exp(x) + 1)", fn: (x) => cLog(cAdd(cExp(x), ONE_C)) },
  { name: "exp(x) - (e - ln(x))", fn: (x) => cSub(cExp(x), cSub(E_C, cLog(x))) },
  { name: "e - ln(exp(x) - 1) [nested]", fn: (x) => cSub(E_C, cLog(cSub(cExp(x), ONE_C))) },
  { name: "ln(1/x) = -ln(x)", fn: (x) => cLog(cDiv(ONE_C, x)) },
  { name: "x - 1 - 1 = x - 2", fn: (x) => cSub(x, { re: 2, im: 0 }) },
  { name: "1 / (exp(x) - 1)", fn: (x) => cDiv(ONE_C, cSub(cExp(x), ONE_C)) },
  { name: "1 / exp(x) = exp(-x)", fn: (x) => cDiv(ONE_C, cExp(x)) },
  { name: "exp(e - 1 - ln(x)) = e^(e-1)/x", fn: (x) => cDiv({ re: Math.exp(Math.E - 1), im: 0 }, x) },
  { name: "exp(e - ln(x)) - e = e^e/x - e", fn: (x) => cSub(cDiv(EE_C, x), E_C) },
  { name: "exp(e - x) - e", fn: (x) => cSub(cExp(cSub(E_C, x)), E_C) },
  { name: "e - exp(e - x)", fn: (x) => cSub(E_C, cExp(cSub(E_C, x))) },
  { name: "e - exp(e - ln(x)) = e - e^e/x", fn: (x) => cSub(E_C, cDiv(EE_C, x)) },
  { name: "exp(1 - ln(x)) = e/x", fn: (x) => cDiv(E_C, x) },
  { name: "exp(e) - exp(x)", fn: (x) => cSub(EE_C, cExp(x)) },
  { name: "exp(ln(x) - 1) = x/e", fn: (x) => cDiv(x, E_C) },
  { name: "x/e - 1", fn: (x) => cSub(cDiv(x, E_C), ONE_C) },
  { name: "e - x/e", fn: (x) => cSub(E_C, cDiv(x, E_C)) },
  { name: "exp(x/e)", fn: (x) => cExp(cDiv(x, E_C)) },
  { name: "e - ln(x - 1)", fn: (x) => cSub(E_C, cLog(cSub(x, ONE_C))) },
  { name: "exp(1/x) - 1", fn: (x) => cSub(cExp(cDiv(ONE_C, x)), ONE_C) },
  { name: "exp(-ln(x)) = 1/x", fn: (x) => cDiv(ONE_C, x) },
  { name: "exp(e - 1) - exp(x)", fn: (x) => cSub({ re: Math.exp(Math.E - 1), im: 0 }, cExp(x)) },
  { name: "1 - e + x", fn: (x) => cAdd(cSub(ONE_C, E_C), x) },
  { name: "ln(e - exp(x))", fn: (x) => cLog(cSub(E_C, cExp(x))) },
  { name: "e - ln(e - exp(x))", fn: (x) => cSub(E_C, cLog(cSub(E_C, cExp(x)))) },
  { name: "exp(ln(x) + 1) = e*x", fn: (x) => cMul(E_C, x) },
  { name: "e*x - 1", fn: (x) => cSub(cMul(E_C, x), ONE_C) },
  { name: "ln(x) - e", fn: (x) => cSub(cLog(x), E_C) },
  { name: "e - ln(x) - 1", fn: (x) => cSub(cSub(E_C, cLog(x)), ONE_C) },
  // Projective / Möbius e^e-cancelling & shift-conjugate families
  { name: "e^e / (e^e - ln(x))", fn: (x) => cDiv(EE_C, cSub(EE_C, cLog(x))) },
  { name: "e^e / (e^e - x)", fn: (x) => cDiv(EE_C, cSub(EE_C, x)) },
  { name: "e^e / (e^e - ln(x)) - 1", fn: (x) => cSub(cDiv(EE_C, cSub(EE_C, cLog(x))), ONE_C) },
  { name: "e^e / (e^e - x) - 1", fn: (x) => cSub(cDiv(EE_C, cSub(EE_C, x)), ONE_C) },
  { name: "e^e / (exp(x) - e^e) - 1", fn: (x) => cSub(cDiv(EE_C, cSub(cExp(x), EE_C)), ONE_C) },
  { name: "(2x - 1) / (1 - x) = x/(1-x) - 1", fn: (x) => cSub(cDiv(x, cSub(ONE_C, x)), ONE_C) },
  { name: "e^e / (2*e^e - exp(x))", fn: (x) => cDiv(EE_C, cSub({ re: 2 * EE_C.re, im: 0 }, cExp(x))) },
  { name: "x / (2x - 1)  [Möbius 0x3522]", fn: (x) => cDiv(x, cSub({ re: 2 * x.re, im: 2 * x.im }, ONE_C)) },
  { name: "e^e / (2*e^e - exp(x)) - 1", fn: (x) => cSub(cDiv(EE_C, cSub({ re: 2 * EE_C.re, im: 0 }, cExp(x))), ONE_C) },
  { name: "(1 - x) / (2x - 1)  [Möbius 0xd48c]", fn: (x) => cDiv(cSub(ONE_C, x), cSub({ re: 2 * x.re, im: 2 * x.im }, ONE_C)) },
  { name: "e + 1 - exp(x)", fn: (x) => cSub({ re: Math.E + 1, im: 0 }, cExp(x)) },
  { name: "e + 1 - e^e/x", fn: (x) => cSub({ re: Math.E + 1, im: 0 }, cDiv(EE_C, x)) },
  { name: "e + 1 - exp(e - x)", fn: (x) => cSub({ re: Math.E + 1, im: 0 }, cExp(cSub(E_C, x))) },
  { name: "e + 1 - x", fn: (x) => cSub({ re: Math.E + 1, im: 0 }, x) },
  { name: "e^(e - e^(e - e^e)) - ln(x) [const - ln(x)]", fn: (x) => cSub({ re: Math.exp(Math.E - Math.exp(Math.E - EE_C.re)), im: 0 }, cLog(x)) },
];

// Deterministic complex test points with small imaginary part so exp(x) and e^e/x stay well inside Im ∈ (-π, π)
const TEST_SAMPLES: C[] = [
  { re: 1.17, im: 0.04 },
  { re: 1.53, im: -0.05 },
  { re: 1.85, im: 0.03 },
  { re: 0.87, im: -0.02 },
  { re: 1.34, im: 0.06 },
  { re: 1.72, im: -0.04 },
  { re: 1.29, im: 0.0 },
  { re: 1.61, im: 0.0 },
];

function recognizeUnary(pre: string, suf: string): { match: string | null; outputs: C[] | null; formula: string } {
  const outputs: C[] = [];
  for (const s of TEST_SAMPLES) {
    const v = evalCircumfix(pre, suf, s);
    if (!v) return { match: null, outputs: null, formula: circumfixFormula(pre, suf) };
    outputs.push(v);
  }
  // Check constant (relative tolerance so tiny slowly-varying functions don't false-positive)
  const first = outputs[0]!;
  const firstMag = Math.hypot(first.re, first.im);
  if (outputs.every((o) => Math.hypot(o.re - first.re, o.im - first.im) <= 1e-12 * Math.max(firstMag, 1e-30))) {
    return { match: `const(${fmtC(first, 6)})`, outputs, formula: circumfixFormula(pre, suf) };
  }
  for (const cand of KNOWN_UNARY_FNS) {
    let ok = true;
    for (let i = 0; i < TEST_SAMPLES.length; i += 1) {
      const expected = cand.fn(TEST_SAMPLES[i]!);
      const actual = outputs[i]!;
      const scale = Math.max(1, Math.hypot(expected.re, expected.im));
      if (Math.hypot(actual.re - expected.re, actual.im - expected.im) > 1e-9 * scale) {
        ok = false;
        break;
      }
    }
    if (ok) return { match: cand.name, outputs, formula: circumfixFormula(pre, suf) };
  }
  return { match: null, outputs, formula: circumfixFormula(pre, suf) };
}

function circumfixFormula(pre: string, suf: string): string {
  const rpn = `${safeBinaryToRpn(pre)}x${safeBinaryToRpn(suf)}`;
  const stack: string[] = [];
  for (const ch of rpn) {
    if (ch === "1" || ch === "x") stack.push(ch);
    else {
      const b = stack.pop()!;
      const a = stack.pop()!;
      stack.push(`E(${a}, ${b})`);
    }
  }
  return stack[0] ?? "?";
}

function enumerateAllShortCircumfixes(maxDeltaBits: number): Array<{ pre: string; suf: string }> {
  const out: Array<{ pre: string; suf: string }> = [];
  for (let g = 1; g <= Math.floor(maxDeltaBits / 2); g += 1) {
    const hi = maxBinaryProgram(g);
    let cur = minBinaryProgram(g);
    while (cur <= hi) {
      const bits = cur.toString(2);
      for (let i = 0; i < bits.length; i += 1) {
        if (bits[i] === "1") {
          out.push({ pre: bits.slice(0, i), suf: bits.slice(i + 1) });
        }
      }
      cur = nextBinaryProgram(cur + BigInt(1));
    }
  }
  return out;
}

// ---------------------------------------------------------------------------
// Tamari Rotation Graph (undirected)
// ---------------------------------------------------------------------------

function rightRotations(bits: string): string[] {
  const root = parseAst(bits);
  const out: string[] = [];
  const visit = (node: AstNode): void => {
    if (node.kind !== "eml") return;
    if (node.left.kind === "eml") {
      // E(E(A, B), C) -> E(A, E(B, C))
      // bits: [A][B]0[C]0 -> [A][B][C]00
      const a = bits.slice(node.left.left.start, node.left.left.end);
      const b = bits.slice(node.left.right.start, node.left.right.end);
      const c = bits.slice(node.right.start, node.right.end);
      out.push(`${bits.slice(0, node.start)}${a}${b}${c}00${bits.slice(node.end)}`);
    }
    visit(node.left);
    visit(node.right);
  };
  visit(root);
  return out;
}

// ---------------------------------------------------------------------------
// Main report
// ---------------------------------------------------------------------------

function main(): void {
  console.log("========================================================================");
  console.log("PART 1A: RECURRING HEX / BIT MOTIF SCAN OF lib/eml/best-known.json");
  console.log("========================================================================\n");

  const programs = bestKnown.programs as Record<string, string>;
  type ConstProg = { id: string; rpn: string; bits: string; hex: string; k: number; gates: number; val: C };
  const consts: ConstProg[] = [];
  for (const [id, rpn] of Object.entries(programs)) {
    if (!/^[1E]+$/.test(rpn)) continue;
    const bits = rpnToBinary(rpn);
    const info = binaryProgramInfo(bits, 512)!;
    const val = evaluateReport(nodeFromRpn(rpn.split(""))).value;
    consts.push({ id, rpn, bits, hex: info.hex, k: bits.length, gates: (bits.length - 1) / 2, val });
  }
  consts.sort((a, b) => a.k - b.k || a.id.localeCompare(b.id));

  console.log(`Constant programs in best-known.json: ${consts.length}`);
  console.log(`${"ID".padEnd(14)} ${"K".padStart(3)} ${"Hex".padEnd(28)} Value`);
  console.log("-".repeat(72));
  for (const c of consts) {
    console.log(`${c.id.padEnd(14)} ${String(c.k).padStart(3)} ${c.hex.padEnd(28)} ${fmtC(c.val, 6)}`);
  }

  // 1. Common hex/bit suffixes
  console.log("\n--- Common Hex Suffixes (1..4 hex nibbles = 4..16 bits, count >= 3) ---");
  const hexSuffixCounts = new Map<string, string[]>();
  for (const c of consts) {
    const rawHex = c.hex.slice(2);
    for (let len = 1; len <= Math.min(4, rawHex.length); len += 1) {
      const suf = rawHex.slice(-len);
      const list = hexSuffixCounts.get(suf) ?? [];
      list.push(c.id);
      hexSuffixCounts.set(suf, list);
    }
  }
  const rankedHexSuf = [...hexSuffixCounts.entries()]
    .filter(([, ids]) => ids.length >= 3)
    .sort((a, b) => b[0].length - a[0].length || b[1].length - a[1].length);

  for (const [hx, ids] of rankedHexSuf.slice(0, 20)) {
    const bits = BigInt(`0x${hx}`).toString(2).padStart(hx.length * 4, "0");
    const eff = decodeSuffixCombinator(bits);
    console.log(`  0x${hx.padEnd(4)} (${bits.padEnd(16)}) count=${String(ids.length).padStart(2)}  stack(-${eff.consumed}->${eff.produced})  ids=[${ids.join(", ")}]`);
  }

  // 2. Deep decode of 0x3522 (and 0x3522c / 0xca4c etc.)
  console.log("\n--- Deep Decode of 0x3522 (0011010100100010) and its Siblings ---");
  const motif3522Bits = "0011010100100010";
  const eff3522 = decodeSuffixCombinator(motif3522Bits);
  console.log(`0x3522 = ${motif3522Bits} (16 bits, 6 ones, 10 zeros, net stack delta = ${eff3522.netDelta})`);
  console.log(`Consumes ${eff3522.consumed} stack items (s0..s${eff3522.consumed - 1}) -> produces ${eff3522.produced}:`);
  console.log(`  Tree: ${eff3522.formula}`);
  // Also decode the 14-bit core 11010100100010 (without the two leading 0s) and 13-bit / 17-bit contexts
  const motif3522Core = "11010100100010";
  const effCore = decodeSuffixCombinator(motif3522Core);
  console.log(`Core after '00': 11010100100010 (14 bits) consumes ${effCore.consumed} items: ${effCore.formula}`);

  const matches3522 = consts.filter((c) => c.bits.endsWith(motif3522Bits) || c.hex.includes("3522") || c.bits.includes(motif3522Core));
  for (const m of matches3522) {
    const idx = m.bits.indexOf(motif3522Core);
    const tailLen = m.bits.length - idx;
    const before = inspectStackBeforeSuffix(m.bits, m.bits.endsWith(motif3522Bits) ? 16 : tailLen);
    console.log(`\n  [${m.id}] K=${m.k} hex=${m.hex} val=${fmtC(m.val, 8)}`);
    console.log(`    Match at bit ${idx} (tail=${m.bits.slice(idx)}, hex_tail=0x${BigInt("0b" + m.bits.slice(idx)).toString(16)})`);
    console.log(`    Stack immediately before suffix (${before.prefixStack.length} items, bottom -> top):`);
    before.prefixStack.forEach((item, i) => {
      console.log(`      s${i}: ${item.rpn} (K=${item.rpn.length}) = ${fmtC(item.val, 8)}`);
    });
  }

  // Also check what 0x3522c / 0x6a4c etc. are in -1/3, -2/3, -3/2, -3, etc.
  console.log("\n--- Longest Recurring Bit Suffixes (len >= 6, count >= 4) ---");
  const bitSufMap = new Map<string, string[]>();
  for (const c of consts) {
    for (let len = 6; len <= Math.min(24, c.bits.length - 1); len += 1) {
      const s = c.bits.slice(-len);
      const list = bitSufMap.get(s) ?? [];
      list.push(c.id);
      bitSufMap.set(s, list);
    }
  }
  const bitSufs = [...bitSufMap.entries()]
    .filter(([, ids]) => ids.length >= 4)
    .sort((a, b) => b[0].length - a[0].length || b[1].length - a[1].length);
  // Keep maximal suffixes (not strictly contained in a longer suffix with the exact same id set)
  const maximalSufs: Array<[string, string[]]> = [];
  for (const entry of bitSufs) {
    const [s, ids] = entry;
    const idKey = ids.join(",");
    const shadowed = maximalSufs.some(([ls, lids]) => ls.endsWith(s) && lids.join(",") === idKey);
    if (!shadowed) maximalSufs.push(entry);
  }
  for (const [s, ids] of maximalSufs.slice(0, 15)) {
    const eff = decodeSuffixCombinator(s);
    console.log(`  len=${String(s.length).padStart(2)} ${s.padEnd(20)} count=${String(ids.length).padStart(2)} (-${eff.consumed}->${eff.produced}) ids=[${ids.join(", ")}]`);
    console.log(`         tree=${eff.formula}`);
  }

  // 3. Recurring valid unary circumfixes extracted from best-known.json
  console.log("\n--- Recurring Valid Unary Circumfixes (pre, suf) in best-known.json ---");
  const circumfixUses = new Map<string, { pre: string; suf: string; uses: Array<{ id: string; inner: string; innerVal: C }> }>();
  for (const c of consts) {
    const ast = parseAst(c.bits);
    const nodes = collectSubtrees(ast);
    const seenInProg = new Set<string>();
    for (const n of nodes) {
      const len = n.end - n.start;
      if (len === c.bits.length) continue; // trivial empty circumfix
      if (len === 1) continue; // skip single-leaf '1' slots to focus on non-trivial wrapped subexpressions
      const pre = c.bits.slice(0, n.start);
      const suf = c.bits.slice(n.end);
      const key = `${pre}|${suf}`;
      if (seenInProg.has(key)) continue;
      seenInProg.add(key);
      const inner = c.bits.slice(n.start, n.end);
      const innerVal = evaluateReport(nodeFromRpn(binaryToRpn(inner).split(""))).value;
      const entry = circumfixUses.get(key) ?? { pre, suf, uses: [] };
      entry.uses.push({ id: c.id, inner, innerVal });
      circumfixUses.set(key, entry);
    }
  }

  const recurringCircumfixes = [...circumfixUses.values()]
    .filter((e) => e.uses.length >= 2)
    .sort((a, b) => b.uses.length - a.uses.length || (a.pre.length + a.suf.length) - (b.pre.length + b.suf.length));

  console.log(`Found ${recurringCircumfixes.length} distinct recurring circumfixes (used >= 2 times on non-leaf subtrees). Top 25:`);
  for (const item of recurringCircumfixes.slice(0, 25)) {
    const rec = recognizeUnary(item.pre, item.suf);
    const delta = item.pre.length + item.suf.length;
    const ids = item.uses.map((u) => u.id).join(", ");
    console.log(
      `  Δ=${String(delta).padStart(2)} (${item.pre || "ε"} · x · ${item.suf || "ε"}) count=${String(item.uses.length).padStart(2)} => ${rec.match ?? "unrecognized"}`,
    );
    if (!rec.match) {
      console.log(`       formula: ${rec.formula}`);
    }
    console.log(`       used in: [${ids}]`);
  }

  // 4. Exhaustive scan of ALL short valid unary circumfixes (Δ <= 10 bits)
  console.log("\n--- Exhaustive Algebraic Scan of All Short Unary Circumfixes (Δ <= 10 bits) ---");
  const shortCircs = enumerateAllShortCircumfixes(10);
  console.log(`Enumerated ${shortCircs.length} valid unary circumfixes with 2 <= Δ <= 10 bits.`);

  const recognizedByFn = new Map<string, Array<{ pre: string; suf: string; delta: number }>>();
  let recognizedCount = 0;
  for (const c of shortCircs) {
    const rec = recognizeUnary(c.pre, c.suf);
    if (rec.match) {
      recognizedCount += 1;
      const arr = recognizedByFn.get(rec.match) ?? [];
      arr.push({ pre: c.pre, suf: c.suf, delta: c.pre.length + c.suf.length });
      recognizedByFn.set(rec.match, arr);
    }
  }
  console.log(`Recognized ${recognizedCount}/${shortCircs.length} circumfixes across ${recognizedByFn.size} algebraic unary functions:`);
  const sortedFns = [...recognizedByFn.entries()].sort((a, b) => a[1][0]!.delta - b[1][0]!.delta || a[0].localeCompare(b[0]));
  for (const [fnName, list] of sortedFns) {
    list.sort((a, b) => a.delta - b.delta || a.pre.length - b.pre.length);
    const best = list[0]!;
    const alts = list.length > 1 ? ` (+${list.length - 1} equiv)` : "";
    console.log(`  Δ=${String(best.delta).padStart(2)}  ${fnName.padEnd(36)}  (${best.pre || "ε"} · x · ${best.suf || "ε"})${alts}`);
  }

  // ---------------------------------------------------------------------------
  // PART 1B: TAMARI LATTICE GEOMETRY REPORT (K = 5, 7, 9, 11, 13)
  // ---------------------------------------------------------------------------
  console.log("\n========================================================================");
  console.log("PART 1B: TAMARI LATTICE GEOMETRY REPORT (K = 5, 7, 9, 11, 13)");
  console.log("========================================================================\n");

  for (const K of [5, 7, 9, 11, 13]) {
    const g = (K - 1) / 2;
    const hi = maxBinaryProgram(g);
    let cur = minBinaryProgram(g);
    const vertices: string[] = [];
    const evals = new Map<string, { value: C; finite: boolean; touchedLn0: boolean; overflowed: boolean }>();

    while (cur <= hi) {
      const bits = cur.toString(2);
      vertices.push(bits);
      evals.set(bits, evalBinaryConst(bits));
      cur = nextBinaryProgram(cur + BigInt(1));
    }

    let finiteVerts = 0;
    let strictFiniteVerts = 0;
    for (const v of evals.values()) {
      if (v.finite) {
        finiteVerts += 1;
        if (!v.touchedLn0) strictFiniteVerts += 1;
      }
    }

    let totalEdges = 0;
    let finFinEdges = 0;
    const jumps: number[] = [];
    let closestPair: { a: string; b: string; za: C; zb: C; dist: number } | null = null;
    let closestDistinctPair: { a: string; b: string; za: C; zb: C; dist: number } | null = null;
    let maxJumpPair: { a: string; b: string; za: C; zb: C; dist: number } | null = null;

    for (const a of vertices) {
      const ea = evals.get(a)!;
      const rights = rightRotations(a);
      for (const b of rights) {
        totalEdges += 1;
        const eb = evals.get(b)!;
        if (ea.finite && eb.finite) {
          finFinEdges += 1;
          const dist = Math.hypot(ea.value.re - eb.value.re, ea.value.im - eb.value.im);
          if (Number.isFinite(dist)) {
            jumps.push(dist);
            if (!closestPair || dist < closestPair.dist) {
              closestPair = { a, b, za: ea.value, zb: eb.value, dist };
            }
            if (dist > 1e-13 && (!closestDistinctPair || dist < closestDistinctPair.dist)) {
              closestDistinctPair = { a, b, za: ea.value, zb: eb.value, dist };
            }
            if (!maxJumpPair || dist > maxJumpPair.dist) {
              maxJumpPair = { a, b, za: ea.value, zb: eb.value, dist };
            }
          }
        }
      }
    }

    jumps.sort((x, y) => x - y);
    const median =
      jumps.length === 0
        ? NaN
        : jumps.length % 2 === 1
          ? jumps[(jumps.length - 1) / 2]!
          : 0.5 * (jumps[jumps.length / 2 - 1]! + jumps[jumps.length / 2]!);
    const maxJump = jumps.length > 0 ? jumps[jumps.length - 1]! : NaN;

    console.log(`K=${K} (g=${g}):`);
    console.log(`  Vertices C_${g} = ${vertices.length}  (finite: ${finiteVerts}, strict-finite: ${strictFiniteVerts})`);
    console.log(`  Tamari edges |E| = ${totalEdges}  (expected (g-1)*C_g/2 = ${((g - 1) * vertices.length) / 2})  |  finite-to-finite edges = ${finFinEdges}`);
    console.log(`  Finite jump |z1 - z2|:  median = ${median.toPrecision(6)}  |  max = ${maxJump.toPrecision(6)}`);
    if (closestPair) {
      const ha = binaryProgramInfo(closestPair.a)!.hex;
      const hb = binaryProgramInfo(closestPair.b)!.hex;
      console.log(`  Closest finite Tamari pair (|Δz| = ${closestPair.dist.toExponential(6)}):`);
      console.log(`    A: ${ha} (${closestPair.a}) = ${binaryToFormula(closestPair.a)} => ${fmtC(closestPair.za, 10)}`);
      console.log(`    B: ${hb} (${closestPair.b}) = ${binaryToFormula(closestPair.b)} => ${fmtC(closestPair.zb, 10)}`);
    }
    if (closestDistinctPair && closestPair && closestPair.dist <= 1e-13) {
      const ha = binaryProgramInfo(closestDistinctPair.a)!.hex;
      const hb = binaryProgramInfo(closestDistinctPair.b)!.hex;
      console.log(`  Closest DISTINCT finite Tamari pair (|Δz| = ${closestDistinctPair.dist.toExponential(6)}):`);
      console.log(`    A: ${ha} (${closestDistinctPair.a}) => ${fmtC(closestDistinctPair.za, 10)}`);
      console.log(`    B: ${hb} (${closestDistinctPair.b}) => ${fmtC(closestDistinctPair.zb, 10)}`);
    }
    console.log();
  }
}

main();
