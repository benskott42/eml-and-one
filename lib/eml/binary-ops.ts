/**
 * Bit-level algebraic opcodes, Tamari rotations, full Cycle-Lemma orbits,
 * and lossless Catalan data ↔ EML binary codecs.
 *
 * Built on top of the core representation in `./binary`:
 *   bit `1` = press `1`   (stack +1)
 *   bit `0` = press `EML` (stack -1)
 */
import bestKnown from "./best-known.json";
import {
  binaryProgramInfo,
  binaryToRank,
  binaryToRpn,
  isValidBinaryProgram,
  rankToBinary,
  rpnToBinary,
} from "./binary";
import { MAX_RANK_GATES, catalan, isProgram, rotateToProgram } from "./programIndex";

export type BitOpcodeId =
  | "exp"
  | "expMinus1"
  | "eMinusLn"
  | "eMinus"
  | "ln"
  | "dec"
  | "oneMinus"
  | "logit"
  | "inc"
  | "neg"
  | "negStrict"
  | "inv"
  | "invStrict"
  | "mobiusHalf"
  | "mobiusNeg"
  | "mobiusSub"
  | "mobiusOneMinus"
  | "invSub1"
  | "ln1p"
  | "softplus"
  | "softplusStrict"
  | "xDiv1pX"
  | "sigmaStrict";

export type BitOpcodeSpec = {
  id: BitOpcodeId;
  label: string;
  formula: string;
  prefix: string;
  suffix: string;
  deltaBits: number;
  usesLn0?: boolean;
  /** Note on branch/strip domain, if restricted. */
  note: string;
};

/**
 * Unary algebraic bit-macros acting on any valid binary EML program `p`.
 * Wrapping `p` as `prefix + p + suffix` always yields a valid binary EML program
 * of length `p.length + deltaBits`.
 */
export const BIT_OPCODES: readonly BitOpcodeSpec[] = [
  {
    id: "sigmaStrict",
    label: "σ(X)",
    formula: "1 / (1 + exp(−X)) via strict e^e cancellation (1-use)",
    prefix: "11",
    suffix: "100111111000100110100010100010",
    deltaBits: 32,
    note: "Global logistic sigmoid on ℂ \\ {i(2k+1)π} without ln 0 (Lean: Eml.UnaryOps.evalRpn_wrap_sigmaStrict_value).",
  },
  {
    id: "xDiv1pX",
    label: "X/(1 + X)",
    formula: "projective e^e-cancelling X/(1 + X) without ln 0",
    prefix: "11",
    suffix: "0111111000100110100010100010",
    deltaBits: 30,
    note: "Global rational map x ↦ x/(1 + x) on ℂ \\ {0, −1} without ln 0.",
  },
  {
    id: "softplusStrict",
    label: "ln(1 + e^X) (strict)",
    formula: "strict softplus without ln 0",
    prefix: "11111111000100",
    suffix: "101001000100",
    deltaBits: 26,
    note: "Exact softplus ln(1 + e^X) for Im(e^X) ∈ (−π, π) without ln 0.",
  },
  {
    id: "softplus",
    label: "ln(1 + e^X)",
    formula: "ln(eml(X, e^{−1}))",
    prefix: "11",
    suffix: "1111101000011001000100",
    deltaBits: 24,
    usesLn0: true,
    note: "Global softplus ln(1 + e^X) on ℂ \\ {i(2k+1)π}; uses ln 0 = −∞.",
  },
  {
    id: "ln1p",
    label: "ln(1 + X)",
    formula: "ln(e − (e − 1 − X))",
    prefix: "11111111000100",
    suffix: "1001000100",
    deltaBits: 24,
    note: "Exact ln(1 + X) on Im X ∈ (−π, π) without ln 0.",
  },
  {
    id: "mobiusHalf",
    label: "X/(2X − 1)",
    formula: "projective e^e-cancelling Möbius involution (0x3522)",
    prefix: "11101",
    suffix: "011010100100010",
    deltaBits: 20,
    note: "Möbius involution x ↦ x/(2x − 1) behind 1/2, 1/3, and 2/3.",
  },
  {
    id: "inc",
    label: "X + 1",
    formula: "e − (exp(ln(e − 1)) − X)",
    prefix: "111111000100",
    suffix: "100100",
    deltaBits: 18,
    note: "Exact on Im X ∈ (−π, π) without ln 0.",
  },
  {
    id: "mobiusNeg",
    label: "(2X − 1)/(1 − X)",
    formula: "projective e^e-cancelling Möbius map (0x1a8c)",
    prefix: "11",
    suffix: "01101010001100",
    deltaBits: 16,
    note: "Möbius map x ↦ (2x − 1)/(1 − x) behind −2, −3/2, −3, and −5/3.",
  },
  {
    id: "invSub1",
    label: "1/(X − 1)",
    formula: "projective e^e-cancelling Möbius map x/(x − 1) − 1",
    prefix: "11101",
    suffix: "01010001100",
    deltaBits: 16,
    note: "Exact on X ≠ 0, 1 with Im(e^e / X) ∈ [−π, π); no ln 0.",
  },
  {
    id: "negStrict",
    label: "−X (strict)",
    formula: "eml(ln(e − X), exp(e))",
    prefix: "111",
    suffix: "1000100110100",
    deltaBits: 16,
    note: "Negation without ln 0 for X ≠ e and Im X ∈ [−π, π).",
  },
  {
    id: "invStrict",
    label: "1/X (strict)",
    formula: "exp(eml(ln(e − ln X), exp(e)))",
    prefix: "111",
    suffix: "0010011010010",
    deltaBits: 16,
    note: "Reciprocal without ln 0 on ℂ \\ {0, e^e}.",
  },
  {
    id: "mobiusSub",
    label: "X/(X − 1)",
    formula: "projective e^e-cancelling Möbius involution (Δ=14)",
    prefix: "11101",
    suffix: "010100010",
    deltaBits: 14,
    note: "Möbius involution x ↦ x/(x − 1) for X ≠ 0, 1 and Im(e^e / X) ∈ [−π, π); no ln 0.",
  },
  {
    id: "mobiusOneMinus",
    label: "X/(1 − X)",
    formula: "projective e^e-cancelling Möbius map (Δ=14)",
    prefix: "11",
    suffix: "011010100010",
    deltaBits: 14,
    note: "Global Möbius map x ↦ x/(1 − x) on ℂ \\ {0, 1}; no ln 0.",
  },
  {
    id: "neg",
    label: "−X",
    formula: "eml(−∞, exp X)",
    prefix: "11111010000",
    suffix: "100",
    deltaBits: 14,
    usesLn0: true,
    note: "Exact on Im X ∈ [−π, π); uses ln 0 = −∞.",
  },
  {
    id: "inv",
    label: "1/X",
    formula: "exp(eml(−∞, X))",
    prefix: "11111010000",
    suffix: "010",
    deltaBits: 14,
    usesLn0: true,
    note: "Reciprocal on ℂ \\ {0}; uses ln 0 = −∞.",
  },
  {
    id: "logit",
    label: "ln(X/(1−X))",
    formula: "e − ln(e^e/X − e^e)",
    prefix: "11",
    suffix: "0110101000",
    deltaBits: 12,
    note: "Logit −lowerLog((1 − X)/X), exact ln(X/(1 − X)) on (0, 1); no ln 0.",
  },
  {
    id: "oneMinus",
    label: "1 − X",
    formula: "eml(0, exp X)",
    prefix: "1110100",
    suffix: "100",
    deltaBits: 10,
    note: "Exact 1 − X on Im X ∈ [−π, π) without ln 0.",
  },
  {
    id: "dec",
    label: "X − 1",
    formula: "exp(ln X) − 1",
    prefix: "11",
    suffix: "01001100",
    deltaBits: 10,
    note: "Exact for every X ≠ 0 in ℂ (prefix 11, suffix 0x4c).",
  },
  {
    id: "ln",
    label: "ln(X)",
    formula: "eml(1, exp(eml(1, X)))",
    prefix: "11",
    suffix: "0100",
    deltaBits: 6,
    note: "Principal logarithm on ℂ \\ {0} (prefix 11, suffix 0x4).",
  },
  {
    id: "eMinus",
    label: "e − X",
    formula: "eml(1, exp X)",
    prefix: "1",
    suffix: "100",
    deltaBits: 4,
    note: "Exact on the lower strip Im X ∈ [−π, π).",
  },
  {
    id: "expMinus1",
    label: "exp(X) − 1",
    formula: "eml(X, e)",
    prefix: "",
    suffix: "1100",
    deltaBits: 4,
    note: "Appending hex nibble 0xc (1100₂) computes exp(X) − 1.",
  },
  {
    id: "exp",
    label: "exp(X)",
    formula: "eml(X, 1)",
    prefix: "",
    suffix: "10",
    deltaBits: 2,
    note: "2-bit suffix opcode: (N << 2) | 0b10.",
  },
  {
    id: "eMinusLn",
    label: "e − ln(X)",
    formula: "eml(1, X)",
    prefix: "1",
    suffix: "0",
    deltaBits: 2,
    note: "2-bit circumfix: wraps X in 1…0.",
  },
];

const OPCODE_BY_ID: Record<BitOpcodeId, BitOpcodeSpec> = Object.fromEntries(
  BIT_OPCODES.map((op) => [op.id, op]),
) as Record<BitOpcodeId, BitOpcodeSpec>;

/** Apply a unary bit-level opcode to a valid binary EML program string (`0`/`1`). */
export function applyBitOpcode(bits: string, id: BitOpcodeId): string {
  const rpn = binaryToRpn(bits);
  if (!isProgram(rpn)) throw new RangeError("Not a valid binary EML program.");
  const spec = OPCODE_BY_ID[id];
  return `${spec.prefix}${bits}${spec.suffix}`;
}

/**
 * Explicit `(10*n - 1)`-bit binary EML program for any positive integer `n >= 1`,
 * using no `ln 0` (pure ℂ):
 *   n = 1 -> 9 bits  (e - (e - 1))
 *   n = 2 -> 19 bits (0x7e264)
 *   n = 3 -> 29 bits (0x1fe26264)
 *   n = 4 -> 39 bits (0x7fe2626264)
 */
export function integerBinaryProgram(n: number): string {
  if (!Number.isInteger(n) || n < 1) {
    throw new RangeError("Integer program requires n >= 1.");
  }
  let inner = "11100"; // e - 1
  for (let k = 1; k < n; k += 1) {
    inner = `11${inner}01001100`; // X - 1
  }
  return `1${inner}100`; // e - (e - n) = n
}

export type DisassemblyLayer = {
  opcode: BitOpcodeSpec;
  prefixStart: number;
  prefixEnd: number;
  suffixStart: number;
  suffixEnd: number;
};

export type DisassemblySegment = {
  bits: string;
  role: "prefix" | "core" | "suffix";
  layerIndex: number | null;
  label: string;
};

export type BinaryDisassembly = {
  bits: string;
  layers: DisassemblyLayer[];
  coreBits: string;
  coreStart: number;
  coreEnd: number;
  coreName: string | null;
  expression: string;
  segments: DisassemblySegment[];
};

const KNOWN_CONST_NAMES: Record<string, string> = {
  "1": "1",
  "110": "e",
  "11100": "e − 1",
  "1110100": "0",
  "11111010000": "−∞",
};

let knownBinaryLookup: Map<string, string> | null = null;
function getKnownBinaryLookup(): Map<string, string> {
  if (knownBinaryLookup) return knownBinaryLookup;
  const map = new Map<string, string>(Object.entries(KNOWN_CONST_NAMES));
  const programs = bestKnown.programs as Record<string, string>;
  const labels: Record<string, string> = {
    "-inf": "−∞",
    "-1": "−1",
    "-2": "−2",
    "-3": "−3",
    "-1/2": "−1/2",
    "-1/3": "−1/3",
    "-2/3": "−2/3",
    "-3/2": "−3/2",
    "-5/2": "−5/2",
    "-5/3": "−5/3",
    ipi: "+iπ",
    "-ipi": "−iπ",
    "2ipi": "2πi",
    "-2ipi": "−2πi",
    ln2: "ln 2",
    "-ln2": "−ln 2",
    ln3: "ln 3",
    sqrt2: "√2",
    pi: "π",
    "pi^2": "π²",
    "-e": "−e",
    "e^2": "e²",
  };
  for (const [id, rpn] of Object.entries(programs)) {
    if (!/^[1E]+$/.test(rpn)) continue;
    const bin = rpnToBinary(rpn);
    if (!map.has(bin)) {
      map.set(bin, labels[id] ?? id);
    }
  }
  knownBinaryLookup = map;
  return map;
}

/**
 * Peel outer bit-level algebraic opcodes from a valid binary EML program
 * until reaching either a recognized constant core or an irreducible tree.
 */
export function disassembleBinary(bits: string, maxLayers = 16): BinaryDisassembly {
  const rpn = binaryToRpn(bits);
  if (!isProgram(rpn)) throw new RangeError("Not a valid binary EML program.");
  const known = getKnownBinaryLookup();
  const layers: DisassemblyLayer[] = [];
  let start = 0;
  let end = bits.length;

  // Prefer longest-delta opcodes first (BIT_OPCODES is ordered dec -> ln -> neg -> inv -> eMinus -> expMinus1 -> exp -> eMinusLn).
  for (let depth = 0; depth < maxLayers; depth += 1) {
    const cur = bits.slice(start, end);
    // Stop peeling once we hit a tiny atomic core (K <= 5) or −∞, except let callers
    // still see how records like −1 (0x7d0c = exp(−∞) − 1) or ln 2 (11 + 2 + 0x4) decompose!
    if (cur === "1" || cur === "110" || cur === "11100" || cur === "1110100" || cur === "11111010000") {
      break;
    }
    let matched: BitOpcodeSpec | null = null;
    for (const op of BIT_OPCODES) {
      if (cur.length <= op.deltaBits) continue;
      if (op.prefix && !cur.startsWith(op.prefix)) continue;
      if (op.suffix && !cur.endsWith(op.suffix)) continue;
      const inner = cur.slice(op.prefix.length, cur.length - op.suffix.length);
      if (inner.length > 0 && isProgram(binaryToRpn(inner))) {
        matched = op;
        break;
      }
    }
    if (!matched) break;
    const nextStart = start + matched.prefix.length;
    const nextEnd = end - matched.suffix.length;
    layers.push({
      opcode: matched,
      prefixStart: start,
      prefixEnd: nextStart,
      suffixStart: nextEnd,
      suffixEnd: end,
    });
    start = nextStart;
    end = nextEnd;
  }

  const coreBits = bits.slice(start, end);
  const coreName = known.get(coreBits) ?? null;

  // Build readable algebraic wrap expression from inside out.
  let expr = coreName ?? (binaryProgramInfo(coreBits)?.hex ?? coreBits);
  for (let i = layers.length - 1; i >= 0; i -= 1) {
    const op = layers[i]!.opcode;
    switch (op.id) {
      case "exp":
        expr = `exp(${expr})`;
        break;
      case "expMinus1":
        expr = `exp(${expr}) − 1`;
        break;
      case "ln":
        expr = `ln(${expr})`;
        break;
      case "eMinus":
        expr = `e − (${expr})`;
        break;
      case "eMinusLn":
        expr = `e − ln(${expr})`;
        break;
      case "dec":
        expr = `(${expr}) − 1`;
        break;
      case "inc":
        expr = `(${expr}) + 1`;
        break;
      case "neg":
      case "negStrict":
        expr = `−(${expr})`;
        break;
      case "inv":
      case "invStrict":
        expr = `1/(${expr})`;
        break;
      case "mobiusHalf":
        expr = `(${expr})/(2·(${expr}) − 1)`;
        break;
      case "mobiusNeg":
        expr = `(2·(${expr}) − 1)/(1 − (${expr}))`;
        break;
      case "mobiusSub":
        expr = `(${expr})/((${expr}) − 1)`;
        break;
      case "mobiusOneMinus":
        expr = `(${expr})/(1 − (${expr}))`;
        break;
      case "invSub1":
        expr = `1/((${expr}) − 1)`;
        break;
    }
  }

  // Build ordered bit segments (outer prefixes, core, inner-to-outer suffixes).
  const segments: DisassemblySegment[] = [];
  for (let i = 0; i < layers.length; i += 1) {
    const layer = layers[i]!;
    if (layer.prefixEnd > layer.prefixStart) {
      segments.push({
        bits: bits.slice(layer.prefixStart, layer.prefixEnd),
        role: "prefix",
        layerIndex: i,
        label: layer.opcode.label,
      });
    }
  }
  segments.push({
    bits: coreBits,
    role: "core",
    layerIndex: null,
    label: coreName ?? "core",
  });
  for (let i = layers.length - 1; i >= 0; i -= 1) {
    const layer = layers[i]!;
    if (layer.suffixEnd > layer.suffixStart) {
      segments.push({
        bits: bits.slice(layer.suffixStart, layer.suffixEnd),
        role: "suffix",
        layerIndex: i,
        label: layer.opcode.label,
      });
    }
  }

  return {
    bits,
    layers,
    coreBits,
    coreStart: start,
    coreEnd: end,
    coreName,
    expression: expr,
    segments,
  };
}

/** Parsed binary EML syntax tree with exact bit spans and post-order node ids. */
export type BinaryAst =
  | { kind: "one"; id: number; start: number; end: number; step: number }
  | { kind: "eml"; id: number; start: number; end: number; step: number; left: BinaryAst; right: BinaryAst };

/** Parse a valid binary EML program into its AST with exact `[start, end)` bit offsets. */
export function parseBinaryAst(bits: string): BinaryAst {
  const rpn = binaryToRpn(bits);
  if (!isProgram(rpn)) throw new RangeError("Not a valid binary EML program.");
  const stack: BinaryAst[] = [];
  for (let i = 0; i < bits.length; i += 1) {
    const step = i + 1;
    if (bits[i] === "1") {
      stack.push({ kind: "one", id: i, start: i, end: i + 1, step });
    } else {
      const right = stack.pop()!;
      const left = stack.pop()!;
      stack.push({
        kind: "eml",
        id: i,
        start: left.start,
        end: i + 1,
        step,
        left,
        right,
      });
    }
  }
  return stack[0]!;
}

export type TamariDirection = "right" | "left";

export type TamariMove = {
  /** Post-order bit index (`id`) of the parent `eml` gate where the rotation applies. */
  parentId: number;
  /** Post-order bit index (`id`) of the child `eml` gate that lifts to the parent position. */
  childId: number;
  /**
   * `"right"`: `E(E(A, B), C) -> E(A, E(B, C))` (strictly INCREASES unsigned binary value).
   * `"left"`:  `E(A, E(B, C)) -> E(E(A, B), C)` (strictly DECREASES unsigned binary value).
   */
  direction: TamariDirection;
  /** Resulting valid binary program of identical length `K`. */
  bits: string;
  /** Resulting RPN word over `{1, E}`. */
  rpn: string;
  /** Hex label of the mutated program (when within 256 bits). */
  hex: string | null;
};

/**
 * List every legal single-edge Tamari tree rotation from a valid binary EML program.
 * Every neighbor has the exact same length `K` and popcount `g + 1`.
 */
export function tamariNeighbors(bits: string): TamariMove[] {
  const root = parseBinaryAst(bits);
  const moves: TamariMove[] = [];

  const visit = (node: BinaryAst): void => {
    if (node.kind !== "eml") return;
    // Right rotation: E(E(A, B), C) -> E(A, E(B, C))
    // Bit layout: [A][B]0[C]0 -> [A][B][C]00
    if (node.left.kind === "eml") {
      const a = bits.slice(node.left.left.start, node.left.left.end);
      const b = bits.slice(node.left.right.start, node.left.right.end);
      const c = bits.slice(node.right.start, node.right.end);
      const mutated = `${bits.slice(0, node.start)}${a}${b}${c}00${bits.slice(node.end)}`;
      moves.push({
        parentId: node.id,
        childId: node.left.id,
        direction: "right",
        bits: mutated,
        rpn: binaryToRpn(mutated),
        hex: binaryProgramInfo(mutated)?.hex ?? null,
      });
    }
    // Left rotation: E(A, E(B, C)) -> E(E(A, B), C)
    // Bit layout: [A][B][C]00 -> [A][B]0[C]0
    if (node.right.kind === "eml") {
      const a = bits.slice(node.left.start, node.left.end);
      const b = bits.slice(node.right.left.start, node.right.left.end);
      const c = bits.slice(node.right.right.start, node.right.right.end);
      const mutated = `${bits.slice(0, node.start)}${a}${b}0${c}0${bits.slice(node.end)}`;
      moves.push({
        parentId: node.id,
        childId: node.right.id,
        direction: "left",
        bits: mutated,
        rpn: binaryToRpn(mutated),
        hex: binaryProgramInfo(mutated)?.hex ?? null,
      });
    }
    visit(node.left);
    visit(node.right);
  };

  visit(root);
  return moves;
}

export type CycleRotationStep = {
  offset: number;
  bits: string;
  hex: string | null;
  minHeight: number;
  valid: boolean;
};

export type CycleWheelData = {
  inputBits: string;
  ones: number;
  zeros: number;
  balanced: boolean;
  canonicalOffset: number;
  canonicalBits: string;
  canonicalRpn: string;
  canonicalHex: string | null;
  rotations: CycleRotationStep[];
};

/**
 * Balance an arbitrary non-empty bitstring by appending the minimum number of `1`s or `0`s
 * needed so `ones = zeros + 1` (odd length `2g + 1`), ready for Raney's Cycle Lemma.
 */
export function balanceBitstring(rawBits: string): string {
  const cleaned = rawBits.replace(/[\s_]/g, "");
  if (!/^[01]+$/.test(cleaned)) throw new RangeError("Use only 0 and 1.");
  let ones = 0;
  for (let i = 0; i < cleaned.length; i += 1) {
    if (cleaned[i] === "1") ones += 1;
  }
  const zeros = cleaned.length - ones;
  if (ones === zeros + 1) return cleaned;
  if (ones < zeros + 1) return cleaned + "1".repeat(zeros + 1 - ones);
  return cleaned + "0".repeat(ones - 1 - zeros);
}

/**
 * Compute all `2g + 1` cyclic rotations of a balanced bitstring (`ones = zeros + 1`),
 * identifying the unique valid Raney cut (`minHeight === 1`, `valid === true`).
 */
export function cycleOrbitAll(bits: string): CycleWheelData {
  if (!/^[01]+$/.test(bits)) throw new RangeError("Use only 0 and 1.");
  let ones = 0;
  for (let i = 0; i < bits.length; i += 1) {
    if (bits[i] === "1") ones += 1;
  }
  const zeros = bits.length - ones;
  if (ones !== zeros + 1) {
    throw new RangeError(`Expected ones = zeros + 1 (got ${ones} ones and ${zeros} zeros).`);
  }
  const canonicalRpn = rotateToProgram(binaryToRpn(bits));
  const canonicalBits = rpnToBinary(canonicalRpn);
  const rotations: CycleRotationStep[] = [];
  let canonicalOffset = 0;

  for (let k = 0; k < bits.length; k += 1) {
    const rot = bits.slice(k) + bits.slice(0, k);
    let h = 0;
    let minH = Infinity;
    for (let i = 0; i < rot.length; i += 1) {
      h += rot[i] === "1" ? 1 : -1;
      if (h < minH) minH = h;
    }
    const valid = minH >= 1 && h === 1;
    if (valid) canonicalOffset = k;
    rotations.push({
      offset: k,
      bits: rot,
      hex: binaryProgramInfo(rot)?.hex ?? null,
      minHeight: minH,
      valid,
    });
  }

  return {
    inputBits: bits,
    ones,
    zeros,
    balanced: true,
    canonicalOffset,
    canonicalBits,
    canonicalRpn,
    canonicalHex: binaryProgramInfo(canonicalBits)?.hex ?? null,
    rotations,
  };
}

export type EmlCodecResult = {
  rank: bigint;
  binaryInt: bigint;
  bits: string;
  rpn: string;
  hex: string;
  gates: number;
  k: number;
};

/**
 * Maximum Catalan rank supported at `maxGates` (exclusive upper bound: sum_{m=0}^{maxGates} C_m).
 */
export function maxCodecRank(maxGates = MAX_RANK_GATES): bigint {
  let total = BigInt(0);
  for (let m = 0; m <= maxGates; m += 1) {
    total += catalan(m);
  }
  return total;
}

/**
 * Losslessly encode a non-negative integer `rank` into its unique valid binary EML program
 * via the Catalan bijection (`rankToBinary`).
 */
export function bigintToEmlBinary(rank: bigint, maxGates = MAX_RANK_GATES): EmlCodecResult {
  if (rank < BigInt(0)) throw new RangeError("Rank must be non-negative.");
  const binaryInt = rankToBinary(rank, maxGates);
  const bits = binaryInt.toString(2);
  const rpn = binaryToRpn(bits);
  const k = bits.length;
  return {
    rank,
    binaryInt,
    bits,
    rpn,
    hex: `0x${binaryInt.toString(16)}`,
    gates: (k - 1) / 2,
    k,
  };
}

/** Decode any valid binary EML program (`bits` or `BigInt`) back to its unique Catalan rank. */
export function emlBinaryToBigint(bitsOrInt: string | bigint): bigint {
  const n = typeof bitsOrInt === "bigint" ? bitsOrInt : BigInt(`0b${bitsOrInt}`);
  if (!isValidBinaryProgram(n)) throw new RangeError("Not a valid binary EML program.");
  return binaryToRank(n);
}

/**
 * Losslessly encode an arbitrary UTF-8 string into a unique valid binary EML program.
 * Prepends a `0x01` sentinel byte before the UTF-8 payload (with empty string -> rank 0)
 * so leading zero bytes and empty strings round-trip identically.
 */
export function textToEmlBinary(text: string, maxGates = MAX_RANK_GATES): EmlCodecResult {
  const bytes = new TextEncoder().encode(text);
  let value = BigInt(0);
  if (bytes.length > 0) {
    value = BigInt(1); // leading sentinel byte guarantees bijectivity on byte arrays
    for (const byte of bytes) {
      value = (value << BigInt(8)) | BigInt(byte);
    }
  }
  return bigintToEmlBinary(value, maxGates);
}

/**
 * Decode a valid binary EML program produced by `textToEmlBinary` back to its UTF-8 text.
 * Returns `null` if the rank's sentinel framing is invalid UTF-8 or malformed.
 */
export function emlBinaryToText(bitsOrInt: string | bigint): string | null {
  let value: bigint;
  try {
    value = emlBinaryToBigint(bitsOrInt);
  } catch {
    return null;
  }
  if (value === BigInt(0)) return "";
  const bytes: number[] = [];
  let cur = value;
  while (cur > BigInt(0)) {
    bytes.push(Number(cur & BigInt(0xff)));
    cur >>= BigInt(8);
  }
  bytes.reverse();
  // Leading byte must be the 0x01 sentinel emitted by textToEmlBinary.
  if (bytes[0] !== 1) return null;
  try {
    return new TextDecoder("utf-8", { fatal: true }).decode(new Uint8Array(bytes.slice(1)));
  } catch {
    return null;
  }
}
