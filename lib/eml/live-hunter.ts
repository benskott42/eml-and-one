/**
 * Pure TypeScript evolutionary EML record hunter over valid binary `{0, 1}` EML words.
 *
 * Uses validity-preserving moves on balanced Dyck/EML bitstrings:
 *   1. Tamari tree rotations (same K, preserves popcount)
 *   2. Unary bit-opcode wrap & unwrap (`BIT_OPCODES`, respects strict / no-ln0 toggle)
 *   3. Binary EML combine `E(A, B) = A + B + "0"`
 *   4. Dyck subtree crossover (replace any balanced subtree span with another)
 *   5. Subtree shrinking / pruning (drives K down once near or at target)
 *   6. Local greedy polish (1-step opcodes + Tamari neighborhood on newly discovered elites)
 *
 * Designed to run inside a Web Worker (`hunter.worker.ts`) or deterministically in unit tests.
 */
import bestKnown from "./best-known.json";
import { binaryProgramInfo, binaryToRpn, rpnToBinary } from "./binary";
import { BIT_OPCODES, type BitOpcodeSpec } from "./binary-ops";
import { evaluateReport, nodeFromRpn } from "./node";

export type HunterConfig = {
  targetRe: number;
  targetIm: number;
  /** Maximum RPN length K (odd, clamped to [11, 127], default 65). */
  maxK?: number;
  /** When true, reject any circuit that evaluates ln(0). Default false. */
  strict?: boolean;
  /** Deterministic uint32 PRNG seed. */
  seed?: number;
  /** Number of top hits kept in the leaderboard (default 6). */
  topCount?: number;
};

export type HunterOrigin =
  | "seed"
  | "opcode"
  | "unwrap"
  | "tamari"
  | "crossover"
  | "combine"
  | "shrink"
  | "polish";

export type HunterHit = {
  bits: string;
  rpn: string;
  hex: string | null;
  k: number;
  re: number;
  im: number;
  absError: number;
  relError: number;
  usesLn0: boolean;
  exactMatch: boolean;
  origin: HunterOrigin;
};

export type HunterHistoryPoint = {
  evals: number;
  bestRelError: number;
  bestK: number;
};

export type HunterSnapshot = {
  evals: number;
  generations: number;
  populationSize: number;
  uniqueSeen: number;
  best: HunterHit | null;
  topHits: HunterHit[];
  history: HunterHistoryPoint[];
  exactMatch: boolean;
};

export type HunterSession = {
  stepBatch(iterations: number): HunterSnapshot;
  snapshot(): HunterSnapshot;
};

type Individual = {
  bits: string;
  k: number;
  re: number;
  im: number;
  absError: number;
  relError: number;
  score: number;
  usesLn0: boolean;
  origin: HunterOrigin;
};

type FastEvalResult = {
  re: number;
  im: number;
  usesLn0: boolean;
};

const MAX_STACK = 128;
const stRe = new Float64Array(MAX_STACK);
const stIm = new Float64Array(MAX_STACK);

/**
 * Fast allocation-free lower-cut EML evaluator over `{0, 1}` binary words.
 * Rejects overflow (`Re(x) > 500`), float64 underflow impostors (`finite Re(x) < -26`),
 * wild angles (`|Im(x)| > 1e6`), NaNs, and (in strict mode) any `ln(0)` / infinite intermediate.
 */
export function evalBinaryFast(bits: string, strict: boolean): FastEvalResult | null {
  const n = bits.length;
  if (n === 0 || (n & 1) === 0 || n > 255) return null;
  let sp = 0;
  let usesLn0 = false;

  for (let i = 0; i < n; i += 1) {
    const ch = bits.charCodeAt(i);
    if (ch === 49) {
      // '1'
      if (sp >= MAX_STACK) return null;
      stRe[sp] = 1;
      stIm[sp] = 0;
      sp += 1;
      continue;
    }
    if (ch !== 48 || sp < 2) return null; // '0'
    sp -= 1;
    const yRe = stRe[sp]!;
    const yIm = stIm[sp]!;
    const xRe = stRe[sp - 1]!;
    const xIm = stIm[sp - 1]!;

    // exp(x)
    if (!Number.isFinite(xIm) || Math.abs(xIm) > 1e6) return null;
    let eRe: number;
    let eIm: number;
    if (xRe === -Infinity) {
      if (strict) return null;
      eRe = 0;
      eIm = 0;
    } else if (!Number.isFinite(xRe) || xRe > 500 || xRe < -26) {
      return null;
    } else {
      const m = Math.exp(xRe);
      if (!Number.isFinite(m) || m === 0) return null;
      if (xIm === 0) {
        eRe = m;
        eIm = 0;
      } else {
        eRe = m * Math.cos(xIm);
        eIm = m * Math.sin(xIm);
      }
    }

    // ln_lower(y)
    if (Number.isNaN(yRe) || Number.isNaN(yIm)) return null;
    let lRe: number;
    let lIm: number;
    if (yRe === 0 && yIm === 0) {
      if (strict) return null;
      usesLn0 = true;
      lRe = -Infinity;
      lIm = 0;
    } else if (!Number.isFinite(yRe) || !Number.isFinite(yIm)) {
      if (strict) return null;
      usesLn0 = true;
      if (yRe === Infinity && yIm === 0) {
        lRe = Infinity;
        lIm = 0;
      } else if (yRe === -Infinity && yIm === 0) {
        lRe = Infinity;
        lIm = -Math.PI;
      } else {
        return null;
      }
    } else {
      const r = Math.hypot(yRe, yIm);
      if (r === 0 || !Number.isFinite(r)) return null;
      lRe = Math.log(r);
      if (yIm === 0) {
        lIm = yRe < 0 ? -Math.PI : 0;
      } else {
        lIm = Math.atan2(yIm, yRe);
      }
    }

    const rRe = eRe - lRe;
    const rIm = eIm - lIm;
    if (Number.isNaN(rRe) || Number.isNaN(rIm)) return null;
    stRe[sp - 1] = rRe;
    stIm[sp - 1] = rIm;
  }

  if (sp !== 1) return null;
  const outRe = stRe[0]!;
  const outIm = stIm[0]!;
  if (!Number.isFinite(outRe) || !Number.isFinite(outIm)) return null;
  return { re: outRe, im: outIm, usesLn0 };
}

/** Quick O(K) validity check for a binary `{0, 1}` EML word (Raney Dyck condition). */
export function isValidBinaryWord(bits: string): boolean {
  const n = bits.length;
  if (n === 0 || (n & 1) === 0) return false;
  let h = 0;
  for (let i = 0; i < n; i += 1) {
    const ch = bits.charCodeAt(i);
    if (ch === 49) h += 1;
    else if (ch === 48) h -= 1;
    else return false;
    if (h < 1) return false;
  }
  return h === 1;
}

/** Xorshift32 deterministic PRNG. */
class Rng {
  private s: number;
  constructor(seed: number) {
    this.s = seed >>> 0 || 0x9e3779b9;
  }
  nextU32(): number {
    let x = this.s;
    x ^= x << 13;
    x ^= x >>> 17;
    x ^= x << 5;
    this.s = x >>> 0;
    return this.s;
  }
  float(): number {
    return this.nextU32() / 4294967296;
  }
  int(max: number): number {
    return max <= 1 ? 0 : this.nextU32() % max;
  }
  pick<T>(arr: readonly T[]): T {
    return arr[this.int(arr.length)]!;
  }
}

type SpanNode = {
  start: number;
  end: number;
  isEml: boolean;
  leftIdx: number;
  rightIdx: number;
};

/** Parse all valid subtree spans of `bits` in O(K) time without string slicing. */
function parseSpans(bits: string): SpanNode[] {
  const nodes: SpanNode[] = [];
  const stack: number[] = [];
  for (let i = 0; i < bits.length; i += 1) {
    if (bits.charCodeAt(i) === 49) {
      const idx = nodes.length;
      nodes.push({ start: i, end: i + 1, isEml: false, leftIdx: -1, rightIdx: -1 });
      stack.push(idx);
    } else {
      const rightIdx = stack.pop()!;
      const leftIdx = stack.pop()!;
      const idx = nodes.length;
      nodes.push({
        start: nodes[leftIdx]!.start,
        end: i + 1,
        isEml: true,
        leftIdx,
        rightIdx,
      });
      stack.push(idx);
    }
  }
  return nodes;
}

/** Collect all single-edge Tamari rotation neighbors of `bits`. */
function fastTamariNeighbors(bits: string): string[] {
  const nodes = parseSpans(bits);
  const out: string[] = [];
  for (let i = 0; i < nodes.length; i += 1) {
    const node = nodes[i]!;
    if (!node.isEml) continue;
    const left = nodes[node.leftIdx]!;
    const right = nodes[node.rightIdx]!;
    // Right rotation: [A][B]0[C]0 -> [A][B][C]00
    if (left.isEml) {
      const ll = nodes[left.leftIdx]!;
      const lr = nodes[left.rightIdx]!;
      const a = bits.slice(ll.start, ll.end);
      const b = bits.slice(lr.start, lr.end);
      const c = bits.slice(right.start, right.end);
      out.push(`${bits.slice(0, node.start)}${a}${b}${c}00${bits.slice(node.end)}`);
    }
    // Left rotation: [A][B][C]00 -> [A][B]0[C]0
    if (right.isEml) {
      const rl = nodes[right.leftIdx]!;
      const rr = nodes[right.rightIdx]!;
      const a = bits.slice(left.start, left.end);
      const b = bits.slice(rl.start, rl.end);
      const c = bits.slice(rr.start, rr.end);
      out.push(`${bits.slice(0, node.start)}${a}${b}0${c}0${bits.slice(node.end)}`);
    }
  }
  return out;
}

/** Generate all valid binary EML trees up to `maxGates` (maxGates <= 5 -> 65 trees). */
function generateSmallTrees(maxGates: number): string[] {
  const byGates: string[][] = [["1"]];
  for (let g = 1; g <= maxGates; g += 1) {
    const list: string[] = [];
    for (let lg = 0; lg < g; lg += 1) {
      const rg = g - 1 - lg;
      const lefts = byGates[lg]!;
      const rights = byGates[rg]!;
      for (const a of lefts) {
        for (const b of rights) {
          list.push(`${a}${b}0`);
        }
      }
    }
    byGates.push(list);
  }
  return byGates.flat();
}

const SMALL_TREES_K11: readonly string[] = generateSmallTrees(5); // 1 + 1 + 2 + 5 + 14 + 42 = 65 trees
const TINY_ATOMS: readonly string[] = ["1", "110", "11100", "1110100", "11010", "1110010"];

const EXACT_REL_TOL = 1e-12;
const POP_SIZE = 96;
const ELITE_SIZE = 24;
const MAX_HISTORY = 64;
const MAX_SEEN = 45_000;

function computeScore(relError: number, k: number): number {
  if (relError <= EXACT_REL_TOL) {
    // Once at exact float precision, strongly reward shorter K.
    return relError + k * 1e-13;
  }
  return relError + k * 1e-9;
}

function clampMaxK(raw: number | undefined): number {
  if (typeof raw !== "number" || !Number.isFinite(raw)) return 65;
  let k = Math.floor(raw);
  if (k < 11) k = 11;
  if (k > 127) k = 127;
  if ((k & 1) === 0) k -= 1;
  return k;
}

function toHunterHit(ind: Individual): HunterHit | null {
  const rpn = binaryToRpn(ind.bits);
  // Cross-check every leaderboard hit against the main calculator's evaluator so
  // displayed values and strict/ln0 status match Load-into-Calculator 100%.
  const rep = evaluateReport(nodeFromRpn(rpn.split("")));
  if (rep.overflowed || rep.underflowed) return null;
  if (!Number.isFinite(rep.value.re) || !Number.isFinite(rep.value.im)) return null;
  const usesLn0 = ind.usesLn0 || rep.touchedLn0;
  return {
    bits: ind.bits,
    rpn,
    hex: binaryProgramInfo(ind.bits)?.hex ?? null,
    k: ind.k,
    re: rep.value.re,
    im: rep.value.im,
    absError: ind.absError,
    relError: ind.relError,
    usesLn0,
    exactMatch: ind.relError <= EXACT_REL_TOL,
    origin: ind.origin,
  };
}

/**
 * Create a resumable evolutionary EML record hunter session for `(targetRe, targetIm)`.
 */
export function createHunterSession(config: HunterConfig): HunterSession {
  const targetRe = config.targetRe;
  const targetIm = config.targetIm;
  const maxK = clampMaxK(config.maxK);
  const strict = Boolean(config.strict);
  const topCount = Math.max(1, Math.min(12, config.topCount ?? 6));
  const scale = Math.max(1, Math.hypot(targetRe, targetIm));
  const defaultSeed =
    ((Math.imul(Math.round(targetRe * 1e4) | 0, 2654435761) ^
      Math.imul(Math.round(targetIm * 1e4) | 0, 2246822519) ^
      (maxK << 7) ^
      (strict ? 0x5a5a5a5a : 0)) >>>
      0) || 1337;
  const rng = new Rng(config.seed ?? defaultSeed);

  const allowedOpcodes: readonly BitOpcodeSpec[] = BIT_OPCODES.filter(
    (op) => !strict || !op.usesLn0,
  );
  // Smaller-delta opcodes get higher weight during random mutation so trees don't bloat immediately.
  const weightedOpcodes: BitOpcodeSpec[] = [];
  for (const op of allowedOpcodes) {
    const w = op.deltaBits <= 6 ? 4 : op.deltaBits <= 16 ? 2 : 1;
    for (let i = 0; i < w; i += 1) weightedOpcodes.push(op);
  }

  let evals = 0;
  let generations = 0;
  let uniqueSeen = 0;
  const seen = new Set<string>();
  const population: Individual[] = [];
  const topHits: HunterHit[] = [];
  const history: HunterHistoryPoint[] = [];
  const polishQueue: string[] = [];
  const polished = new Set<string>();
  const seedPool: string[] = [];
  let initialized = false;
  let lastLoggedError = Infinity;
  let lastLoggedK = Infinity;

  function recordHistory(hit: HunterHit): void {
    const improved =
      hit.relError < lastLoggedError * 0.92 ||
      (hit.relError <= EXACT_REL_TOL && hit.k < lastLoggedK) ||
      history.length === 0;
    if (!improved) return;
    lastLoggedError = hit.relError;
    lastLoggedK = hit.k;
    history.push({ evals, bestRelError: hit.relError, bestK: hit.k });
    if (history.length > MAX_HISTORY) {
      // Keep first point + thin middle while preserving latest improvements.
      const thinned: HunterHistoryPoint[] = [history[0]!];
      for (let i = 1; i < history.length - 1; i += 2) {
        thinned.push(history[i]!);
      }
      thinned.push(history[history.length - 1]!);
      history.length = 0;
      history.push(...thinned);
    }
  }

  function tryInsertTop(ind: Individual): boolean {
    if (topHits.some((h) => h.bits === ind.bits)) return false;
    const worst = topHits[topHits.length - 1];
    if (topHits.length >= topCount && worst) {
      const worstScore = computeScore(worst.relError, worst.k);
      if (ind.score >= worstScore) return false;
    }
    const verified = toHunterHit(ind);
    if (!verified) return false;
    if (strict && verified.usesLn0) return false;
    // Recompute exact error from the calculator's verified evaluation.
    const absError = Math.hypot(verified.re - targetRe, verified.im - targetIm);
    const relError = absError / scale;
    verified.absError = absError;
    verified.relError = relError;
    verified.exactMatch = relError <= EXACT_REL_TOL;

    topHits.push(verified);
    topHits.sort((a, b) => computeScore(a.relError, a.k) - computeScore(b.relError, b.k) || a.k - b.k);
    if (topHits.length > topCount) topHits.length = topCount;

    const bestNow = topHits[0];
    if (bestNow) {
      recordHistory(bestNow);
    }
    if (!polished.has(ind.bits) && polishQueue.length < 32) {
      polishQueue.push(ind.bits);
    }
    return true;
  }

  function evaluateCandidate(bits: string, origin: HunterOrigin): Individual | null {
    if (bits.length === 0 || bits.length > maxK || (bits.length & 1) === 0) return null;
    if (seen.has(bits)) return null;
    if (seen.size >= MAX_SEEN) {
      // Reset dedup cache while retaining current population & elites so long runs stay bounded in memory.
      seen.clear();
      for (const p of population) seen.add(p.bits);
      for (const h of topHits) seen.add(h.bits);
    }
    seen.add(bits);
    uniqueSeen += 1;
    evals += 1;

    const res = evalBinaryFast(bits, strict);
    if (!res) return null;
    const absError = Math.hypot(res.re - targetRe, res.im - targetIm);
    const relError = absError / scale;
    const score = computeScore(relError, bits.length);
    const ind: Individual = {
      bits,
      k: bits.length,
      re: res.re,
      im: res.im,
      absError,
      relError,
      score,
      usesLn0: res.usesLn0,
      origin,
    };
    tryInsertTop(ind);
    return ind;
  }

  function insertPopulation(ind: Individual): void {
    if (population.length < POP_SIZE) {
      population.push(ind);
      return;
    }
    // Tournament replacement in the non-elite tail so elites are never overwritten.
    const idxA = ELITE_SIZE + rng.int(POP_SIZE - ELITE_SIZE);
    const idxB = ELITE_SIZE + rng.int(POP_SIZE - ELITE_SIZE);
    const victim = population[idxA]!.score >= population[idxB]!.score ? idxA : idxB;
    if (ind.score < population[victim]!.score || rng.float() < 0.15) {
      population[victim] = ind;
    }
  }

  function sortPopulation(): void {
    population.sort((a, b) => a.score - b.score || a.k - b.k);
  }

  function selectParent(): Individual {
    // 3-way tournament biased toward elites.
    let best = population[rng.int(population.length)]!;
    for (let i = 0; i < 2; i += 1) {
      const cand = population[rng.int(population.length)]!;
      if (cand.score < best.score) best = cand;
    }
    return best;
  }

  function mutate(parent: Individual): { bits: string; origin: HunterOrigin } | null {
    const roll = rng.float();

    // 1. Tamari rotation (24%)
    if (roll < 0.24) {
      const neighbors = fastTamariNeighbors(parent.bits);
      if (neighbors.length > 0) {
        return { bits: rng.pick(neighbors), origin: "tamari" };
      }
    }

    // 2. Bit-opcode wrap (22%)
    if (roll < 0.46 && weightedOpcodes.length > 0) {
      const op = rng.pick(weightedOpcodes);
      if (parent.k + op.deltaBits <= maxK) {
        return { bits: `${op.prefix}${parent.bits}${op.suffix}`, origin: "opcode" };
      }
    }

    // 3. Dyck subtree crossover (24%)
    if (roll < 0.70 && population.length >= 2) {
      const other = selectParent();
      const spansA = parseSpans(parent.bits);
      const spansB = parseSpans(other.bits);
      const nodeA = rng.pick(spansA);
      const nodeB = rng.pick(spansB);
      const lenA = nodeA.end - nodeA.start;
      const lenB = nodeB.end - nodeB.start;
      const newLen = parent.k - lenA + lenB;
      if (newLen >= 1 && newLen <= maxK) {
        const nextBits =
          parent.bits.slice(0, nodeA.start) +
          other.bits.slice(nodeB.start, nodeB.end) +
          parent.bits.slice(nodeA.end);
        if (nextBits !== parent.bits) {
          return { bits: nextBits, origin: "crossover" };
        }
      }
    }

    // 4. Binary EML combine E(A, B) (14%)
    if (roll < 0.84 && population.length >= 2) {
      const other = rng.float() < 0.5 ? selectParent() : null;
      const rhs = other ? other.bits : rng.pick(seedPool);
      if (parent.k + rhs.length + 1 <= maxK) {
        const nextBits = rng.float() < 0.5 ? `${parent.bits}${rhs}0` : `${rhs}${parent.bits}0`;
        return { bits: nextBits, origin: "combine" };
      }
    }

    // 5. Bit-opcode unwrap (8%)
    if (roll < 0.92) {
      for (const op of allowedOpcodes) {
        if (parent.k <= op.deltaBits) continue;
        if (op.prefix && !parent.bits.startsWith(op.prefix)) continue;
        if (op.suffix && !parent.bits.endsWith(op.suffix)) continue;
        const inner = parent.bits.slice(op.prefix.length, parent.k - op.suffix.length);
        if (inner.length > 0 && isValidBinaryWord(inner)) {
          return { bits: inner, origin: "unwrap" };
        }
      }
    }

    // 6. Subtree shrink / prune (fallback & 8%)
    const spans = parseSpans(parent.bits);
    const emlNodes = spans.filter((s) => s.isEml);
    if (emlNodes.length > 0) {
      const pick = rng.pick(emlNodes);
      const replacement =
        rng.float() < 0.65
          ? (() => {
              const child = rng.float() < 0.5 ? spans[pick.leftIdx]! : spans[pick.rightIdx]!;
              return parent.bits.slice(child.start, child.end);
            })()
          : rng.pick(TINY_ATOMS);
      const nextBits = parent.bits.slice(0, pick.start) + replacement + parent.bits.slice(pick.end);
      if (nextBits.length >= 1 && nextBits.length <= maxK && nextBits !== parent.bits) {
        return { bits: nextBits, origin: "shrink" };
      }
    }

    return null;
  }

  function polishBits(bits: string, budget: number): number {
    let used = 0;
    polished.add(bits);
    // Try every allowed opcode wrap + unwrap (skip already-seen words without burning budget).
    for (const op of allowedOpcodes) {
      if (used >= budget) return used;
      if (bits.length + op.deltaBits <= maxK) {
        const cand = `${op.prefix}${bits}${op.suffix}`;
        if (!seen.has(cand)) {
          const ind = evaluateCandidate(cand, "polish");
          used += 1;
          if (ind) insertPopulation(ind);
        }
      }
      if (bits.length > op.deltaBits) {
        if ((!op.prefix || bits.startsWith(op.prefix)) && (!op.suffix || bits.endsWith(op.suffix))) {
          const inner = bits.slice(op.prefix.length, bits.length - op.suffix.length);
          if (inner.length > 0 && !seen.has(inner) && isValidBinaryWord(inner)) {
            const ind = evaluateCandidate(inner, "polish");
            used += 1;
            if (ind) insertPopulation(ind);
          }
        }
      }
    }
    // Try single-edge Tamari neighbors when reasonably compact.
    if (bits.length <= 65) {
      for (const nb of fastTamariNeighbors(bits)) {
        if (used >= budget) return used;
        if (seen.has(nb)) continue;
        const ind = evaluateCandidate(nb, "polish");
        used += 1;
        if (ind) insertPopulation(ind);
      }
    }
    return used;
  }

  function initialize(): void {
    initialized = true;
    const rawSeeds = new Set<string>();
    for (const t of SMALL_TREES_K11) {
      if (t.length <= maxK) rawSeeds.add(t);
    }
    const programs = bestKnown.programs as Record<string, string>;
    for (const rpn of Object.values(programs)) {
      if (!/^[1E]+$/.test(rpn)) continue;
      if (rpn.length > maxK) continue;
      rawSeeds.add(rpnToBinary(rpn));
    }

    for (const bits of rawSeeds) {
      const ind = evaluateCandidate(bits, "seed");
      if (ind) {
        seedPool.push(bits);
        population.push(ind);
      }
    }
    if (seedPool.length === 0) seedPool.push("1");

    // Retain the best-scoring seeds in the initial population before tournament replacement.
    sortPopulation();
    if (population.length > POP_SIZE) population.length = POP_SIZE;

    // 1-step opcode sweep over the closest individuals + compact best-known seeds.
    const sweepSet = new Set<string>();
    for (let i = 0; i < Math.min(32, population.length); i += 1) {
      sweepSet.add(population[i]!.bits);
    }
    for (const bits of seedPool) {
      if (bits.length <= 29 && sweepSet.size < 80) sweepSet.add(bits);
    }
    for (const bits of sweepSet) {
      for (const op of allowedOpcodes) {
        if (bits.length + op.deltaBits > maxK) continue;
        const ind = evaluateCandidate(`${op.prefix}${bits}${op.suffix}`, "opcode");
        if (ind) population.push(ind);
      }
    }
    sortPopulation();
    if (population.length > POP_SIZE) population.length = POP_SIZE;

    // Pairwise EML combine among top 16 closest compact individuals (that can actually pair within maxK)
    // for fast 2-operand discovery (critical for complex targets like 1+2i and general real targets like 42).
    const compactCap = Math.max(19, Math.floor((maxK - 1) / 2));
    const topSeeds = population
      .filter((p) => p.k <= compactCap)
      .slice(0, 16)
      .map((p) => p.bits);
    for (let i = 0; i < topSeeds.length; i += 1) {
      for (let j = 0; j < topSeeds.length; j += 1) {
        const a = topSeeds[i]!;
        const b = topSeeds[j]!;
        if (a.length + b.length + 1 <= maxK) {
          const ind = evaluateCandidate(`${a}${b}0`, "combine");
          if (ind) population.push(ind);
        }
      }
    }
    sortPopulation();
    if (population.length > POP_SIZE) population.length = POP_SIZE;
  }

  function snapshot(): HunterSnapshot {
    const best = topHits[0] ?? null;
    return {
      evals,
      generations,
      populationSize: population.length,
      uniqueSeen,
      best,
      topHits: topHits.slice(),
      history: history.slice(),
      exactMatch: best?.exactMatch ?? false,
    };
  }

  function stepBatch(iterations: number): HunterSnapshot {
    if (!initialized) initialize();
    const targetOps = Math.max(1, Math.floor(iterations));
    let done = 0;

    // Drain any queued elite local-polish jobs first (capped per batch).
    while (polishQueue.length > 0 && done < targetOps) {
      const next = polishQueue.shift()!;
      if (polished.has(next)) continue;
      done += polishBits(next, Math.min(48, targetOps - done));
    }

    while (done < targetOps) {
      if (population.length === 0) break;
      const parent = selectParent();
      const child = mutate(parent);
      done += 1;
      if (!child) continue;
      const ind = evaluateCandidate(child.bits, child.origin);
      if (ind) insertPopulation(ind);
      if (done % POP_SIZE === 0) {
        generations += 1;
        sortPopulation();
        // Inject one fresh random seed + opcode wrap every few generations to prevent stagnation.
        if (generations % 4 === 0 && seedPool.length > 0 && weightedOpcodes.length > 0) {
          const s = rng.pick(seedPool);
          const op = rng.pick(weightedOpcodes);
          if (s.length + op.deltaBits <= maxK) {
            const fresh = evaluateCandidate(`${op.prefix}${s}${op.suffix}`, "opcode");
            if (fresh) insertPopulation(fresh);
          }
        }
      }
    }

    sortPopulation();
    return snapshot();
  }

  return { stepBatch, snapshot };
}
