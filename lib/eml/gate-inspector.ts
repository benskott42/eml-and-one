/**
 * Interactive Gate-by-Gate EML Tree & Bit-Slice Inspector for 1-variable `f(x)` circuits.
 *
 * Parses any compact `{1, x, E}` RPN word into its post-order binary tree with exact
 * `[start, end)` token/bit spans, SVG tree layout coordinates, per-gate `Node` subtrees
 * (for live complex domain coloring at any intermediate gate), Tamari rotations that
 * preserve `x` leaves, and bit-opcode wraps.
 */
import { binaryProgramInfo, binaryToRpn } from "./binary";
import { BIT_OPCODES, type BitOpcodeId } from "./binary-ops";
import { nodeToEmlExpr } from "./export";
import { nodeFromRpn, rpnTokens, type Node } from "./node";

export const MAX_INSPECT_TREE_K = 65;

export type GateNodeKind = "one" | "x" | "eml";

export type GateTreeNode = {
  /** Post-order index `0 .. K-1` in the RPN word (and Dyck skeleton bitstring). */
  id: number;
  token: "1" | "x" | "E";
  /** Dyck skeleton bit: `'1'` for leaves (`1` or `x`), `'0'` for `E` gates. */
  bit: "1" | "0";
  kind: GateNodeKind;
  /** Exact half-open `[start, end)` slice of this subtree in `rpn` and `maskBits`. */
  start: number;
  end: number;
  leftId: number | null;
  rightId: number | null;
  parentId: number | null;
  depth: number;
  /** SVG layout coordinates inside `0..width` × `0..height`. */
  x: number;
  y: number;
  /** Whether this subtree depends on `x`. */
  hasX: boolean;
  /** 1-based EML gate order for `eml` nodes (`null` for leaves). */
  gateNumber: number | null;
  subRpn: string;
  subMaskBits: string;
  subHex: string | null;
  formula: string;
  subNode: Node;
};

export type GateTreeEdge = {
  parentId: number;
  childId: number;
  side: "left" | "right";
};

export type GateTreeModel = {
  rpn: string;
  k: number;
  gateCount: number;
  /** Dyck skeleton (`1` for `1`/`x`, `0` for `E`). */
  maskBits: string;
  hex: string | null;
  nodes: readonly GateTreeNode[];
  edges: readonly GateTreeEdge[];
  rootId: number;
  width: number;
  height: number;
  maxDepth: number;
  /** Ordered post-order node ids of `x`-dependent subtrees (from first `x` leaf up to root). */
  xStepIds: readonly number[];
  /** Ordered post-order node ids of all `E` gates. */
  emlIds: readonly number[];
};

export type RpnTamariMove = {
  parentId: number;
  childId: number;
  direction: "left" | "right";
  rpn: string;
  maskBits: string;
  hex: string | null;
};

export type GateQuickOpcode = {
  id: BitOpcodeId;
  label: string;
  deltaBits: number;
};

export const GATE_QUICK_OPCODES: readonly GateQuickOpcode[] = [
  { id: "exp", label: "exp(f)", deltaBits: 2 },
  { id: "ln", label: "ln(f)", deltaBits: 6 },
  { id: "eMinus", label: "e − f", deltaBits: 4 },
  { id: "oneMinus", label: "1 − f", deltaBits: 10 },
  { id: "mobiusOneMinus", label: "f/(1−f)", deltaBits: 14 },
  { id: "ln1p", label: "ln(1+f)", deltaBits: 24 },
  { id: "sigmaStrict", label: "σ(f)", deltaBits: 32 },
];

const OPCODE_BY_ID = new Map(BIT_OPCODES.map((op) => [op.id, op]));

/** Validate a `{1, x, E}` RPN word using the Raney Dyck stack height invariant. */
export function isValidVarRpn(rpn: string): boolean {
  const n = rpn.length;
  if (n === 0 || (n & 1) === 0) return false;
  let h = 0;
  for (let i = 0; i < n; i += 1) {
    const ch = rpn[i];
    if (ch === "1" || ch === "x") h += 1;
    else if (ch === "E") h -= 1;
    else return false;
    if (h < 1) return false;
  }
  return h === 1;
}

/** Extract a compact `{1, x, E}` RPN string from a `Node` when its expanded length `<= maxK`. */
export function extractCompactVarRpn(node: Node, maxK = MAX_INSPECT_TREE_K): string | null {
  const tokens = rpnTokens(node, maxK);
  if (!tokens || tokens.length === 0 || tokens.length > maxK) return null;
  for (const tok of tokens) {
    if (tok !== "1" && tok !== "x" && tok !== "E") return null;
  }
  const rpn = tokens.join("");
  return isValidVarRpn(rpn) ? rpn : null;
}

function shortFormula(node: Node, maxChars = 44): string {
  if (node.type === "one") return "1";
  if (node.type === "var") return node.name;
  const expr = nodeToEmlExpr(node, 48);
  if (!expr) return "eml(…)";
  return expr.length > maxChars ? `${expr.slice(0, maxChars - 1)}…` : expr;
}

/**
 * Parse a valid `{1, x, E}` RPN word into a full interactive Gate Tree model
 * with exact token/bit spans, SVG layout, and per-gate `Node` subtrees.
 */
export function parseGateTree(rpn: string, maxK = MAX_INSPECT_TREE_K): GateTreeModel | null {
  if (rpn.length === 0 || rpn.length > maxK || !isValidVarRpn(rpn)) return null;

  type Draft = {
    id: number;
    token: "1" | "x" | "E";
    bit: "1" | "0";
    kind: GateNodeKind;
    start: number;
    end: number;
    leftId: number | null;
    rightId: number | null;
    parentId: number | null;
    depth: number;
    col: number;
    hasX: boolean;
    gateNumber: number | null;
    subRpn: string;
    subMaskBits: string;
    subHex: string | null;
    subNode: Node;
    formula: string;
  };

  const maskBits = rpn.replace(/[1x]/g, "1").replace(/E/g, "0");
  const drafts: Draft[] = [];
  const stack: number[] = [];
  let gateCounter = 0;

  for (let i = 0; i < rpn.length; i += 1) {
    const tok = rpn[i] as "1" | "x" | "E";
    if (tok === "1" || tok === "x") {
      const subRpn = tok;
      const subNode = nodeFromRpn([tok]);
      drafts.push({
        id: i,
        token: tok,
        bit: "1",
        kind: tok === "1" ? "one" : "x",
        start: i,
        end: i + 1,
        leftId: null,
        rightId: null,
        parentId: null,
        depth: 0,
        col: 0,
        hasX: tok === "x",
        gateNumber: null,
        subRpn,
        subMaskBits: "1",
        subHex: "0x1",
        subNode,
        formula: tok,
      });
      stack.push(i);
    } else {
      const rightId = stack.pop()!;
      const leftId = stack.pop()!;
      const left = drafts[leftId]!;
      const right = drafts[rightId]!;
      left.parentId = i;
      right.parentId = i;
      gateCounter += 1;
      const start = left.start;
      const end = i + 1;
      const subRpn = rpn.slice(start, end);
      const subMaskBits = maskBits.slice(start, end);
      const subNode = nodeFromRpn(subRpn.split(""));
      drafts.push({
        id: i,
        token: "E",
        bit: "0",
        kind: "eml",
        start,
        end,
        leftId,
        rightId,
        parentId: null,
        depth: 0,
        col: 0,
        hasX: left.hasX || right.hasX,
        gateNumber: gateCounter,
        subRpn,
        subMaskBits,
        subHex: binaryProgramInfo(subMaskBits)?.hex ?? null,
        subNode,
        formula: shortFormula(subNode),
      });
      stack.push(i);
    }
  }

  const rootId = stack[0]!;

  // Assign in-order x-column and top-down depth for a clean non-overlapping binary tree layout.
  let nextCol = 0;
  let maxDepth = 0;
  const assignLayout = (id: number, depth: number): void => {
    const d = drafts[id]!;
    d.depth = depth;
    if (depth > maxDepth) maxDepth = depth;
    if (d.leftId !== null) assignLayout(d.leftId, depth + 1);
    d.col = nextCol;
    nextCol += 1;
    if (d.rightId !== null) assignLayout(d.rightId, depth + 1);
  };
  assignLayout(rootId, 0);

  const width = 340;
  const padX = 16;
  const padY = 18;
  const rowGap = maxDepth <= 5 ? 30 : maxDepth <= 9 ? 23 : 18;
  const height = Math.max(96, padY * 2 + maxDepth * rowGap);
  const colSpan = Math.max(1, nextCol - 1);

  const nodes: GateTreeNode[] = drafts.map((d) => ({
    id: d.id,
    token: d.token,
    bit: d.bit,
    kind: d.kind,
    start: d.start,
    end: d.end,
    leftId: d.leftId,
    rightId: d.rightId,
    parentId: d.parentId,
    depth: d.depth,
    x: nextCol === 1 ? width / 2 : padX + ((width - 2 * padX) * d.col) / colSpan,
    y: padY + d.depth * rowGap,
    hasX: d.hasX,
    gateNumber: d.gateNumber,
    subRpn: d.subRpn,
    subMaskBits: d.subMaskBits,
    subHex: d.subHex,
    formula: d.formula,
    subNode: d.subNode,
  }));

  const edges: GateTreeEdge[] = [];
  for (const n of nodes) {
    if (n.leftId !== null) edges.push({ parentId: n.id, childId: n.leftId, side: "left" });
    if (n.rightId !== null) edges.push({ parentId: n.id, childId: n.rightId, side: "right" });
  }

  const xStepIds: number[] = [];
  const emlIds: number[] = [];
  for (const n of nodes) {
    if (n.hasX) xStepIds.push(n.id);
    if (n.kind === "eml") emlIds.push(n.id);
  }

  return {
    rpn,
    k: rpn.length,
    gateCount: gateCounter,
    maskBits,
    hex: binaryProgramInfo(maskBits)?.hex ?? null,
    nodes,
    edges,
    rootId,
    width,
    height,
    maxDepth,
    xStepIds,
    emlIds,
  };
}

/**
 * List every legal single-edge Tamari tree rotation on a `{1, x, E}` RPN word,
 * preserving every `x` leaf and exact length `K`.
 */
export function tamariMovesForRpn(rpn: string): RpnTamariMove[] {
  const tree = parseGateTree(rpn, 255);
  if (!tree) return [];
  const moves: RpnTamariMove[] = [];

  for (const node of tree.nodes) {
    if (node.kind !== "eml" || node.leftId === null || node.rightId === null) continue;
    const left = tree.nodes[node.leftId]!;
    const right = tree.nodes[node.rightId]!;

    // Right rotation: E(E(A, B), C) -> E(A, E(B, C))
    // RPN layout: [A][B]E[C]E -> [A][B][C]EE
    if (left.kind === "eml" && left.leftId !== null && left.rightId !== null) {
      const ll = tree.nodes[left.leftId]!;
      const lr = tree.nodes[left.rightId]!;
      const a = rpn.slice(ll.start, ll.end);
      const b = rpn.slice(lr.start, lr.end);
      const c = rpn.slice(right.start, right.end);
      const mutated = `${rpn.slice(0, node.start)}${a}${b}${c}EE${rpn.slice(node.end)}`;
      const maskBits = mutated.replace(/[1x]/g, "1").replace(/E/g, "0");
      moves.push({
        parentId: node.id,
        childId: left.id,
        direction: "right",
        rpn: mutated,
        maskBits,
        hex: binaryProgramInfo(maskBits)?.hex ?? null,
      });
    }

    // Left rotation: E(A, E(B, C)) -> E(E(A, B), C)
    // RPN layout: [A][B][C]EE -> [A][B]E[C]E
    if (right.kind === "eml" && right.leftId !== null && right.rightId !== null) {
      const rl = tree.nodes[right.leftId]!;
      const rr = tree.nodes[right.rightId]!;
      const a = rpn.slice(left.start, left.end);
      const b = rpn.slice(rl.start, rl.end);
      const c = rpn.slice(rr.start, rr.end);
      const mutated = `${rpn.slice(0, node.start)}${a}${b}E${c}E${rpn.slice(node.end)}`;
      const maskBits = mutated.replace(/[1x]/g, "1").replace(/E/g, "0");
      moves.push({
        parentId: node.id,
        childId: right.id,
        direction: "left",
        rpn: mutated,
        maskBits,
        hex: binaryProgramInfo(maskBits)?.hex ?? null,
      });
    }
  }

  return moves;
}

/**
 * Wrap any valid `{1, x, E}` RPN word with a unary bit-opcode from `BIT_OPCODES`,
 * returning a new valid `{1, x, E}` RPN word of length `rpn.length + opcode.deltaBits`.
 */
export function wrapRpnWithOpcode(rpn: string, opcodeId: BitOpcodeId): string | null {
  if (!isValidVarRpn(rpn)) return null;
  const spec = OPCODE_BY_ID.get(opcodeId);
  if (!spec) return null;
  const prefixRpn = spec.prefix ? binaryToRpn(spec.prefix) : "";
  const suffixRpn = spec.suffix ? binaryToRpn(spec.suffix) : "";
  const wrapped = `${prefixRpn}${rpn}${suffixRpn}`;
  return isValidVarRpn(wrapped) ? wrapped : null;
}
