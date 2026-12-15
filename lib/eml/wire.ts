import { besideSumOf, subOperandsOf, sumOperandsOf, invMeaningsOf, isMarkedExactInt, meaningsOf, noteBesideSum, noteBuiltSub, noteBuiltSum, noteInvMeaning, noteMeaning, noteSeriesMeaning, packFacts, seriesMeaningsOf, unpackFacts, type MeaningFn, type SeriesMeaning } from "./facts";
import { approxValue, noteApprox } from "./lowering";
import { E, ONE, V, freshInput, freshOne, input, notePrecision, precisionNoteOf, type Node } from "./node";

/**
 * Packed-token schema. 2 carries `ex` on a series meaning (facts.ts SeriesMeaning.exclusive)
 * and a fourth slot on `sers`. An older token leaves exclusive unset.
 */
export const WIRE_VERSION = 2;

/** A circuit sent to the exact worker. PostMessage keeps signed zeros. */
export type Wire =
  /** `own`: a 1 of its own (node.ts freshOne). The worker must not merge it, or the gates above it, with another. */
  | { i: number; k: "1"; own?: 1 }
  | { i: number; k: "v"; n: string }
  | { i: number; k: "in"; re: number; im: number; label: string; int?: string; unver?: 1; xu?: 1; lead?: 1 | string; se?: number; cap?: 1; dec?: number; nfr?: -1 | 1; nfi?: -1 | 1; nzr?: 1; nzi?: 1; inf?: 1; cz?: 1; tz?: -1 | 1; iz?: -1 | 0 | 1 }
  | {
      i: number;
      k: "E";
      a: number;
      b: number;
      pole?: number;
      trig?: number;
      /** asinh argument, or the two terms of an add whose range is unknown. */
      asinh?: number;
      /** arcosh argument. Float evaluation uses it to keep Im ≥ 0 on a negative real. */
      acosh?: number;
      addL?: number;
      addR?: number;
      /**
       * The operands of a real sum or difference the compiler built (facts.ts sumOperandsOf /
       * subOperandsOf). The ball engine refuses an infinite operand there, because the
       * rotation gives the wrong sign, so the worker needs these too or it certifies what
       * the page refuses.
       */
      sumL?: number;
      sumR?: number;
      subL?: number;
      subR?: number;
      lift?: 1;
      dec?: number;
      lead?: 1 | string;
      /** Base-10 exponent of the dropped error term on a crude linear series shortcut. */
      se?: number;
      shell?: 1;
      /** The add or sub gate between a 10^k lift and its drop; exact mode sizes its cancellation. */
      lc?: 1;
      /** A past-cap power, or a sum of two float underflows. A vanished result is not certified. */
      cap?: 1;
      /** A known point too small for 120 digits. Float64 still holds it; the range table does not survive the worker. */
      kr?: number;
      ki?: number;
      /** Exact integer when the float has already rounded or overflowed. */
      int?: string;
      /** The root's integer as the compiler built it; exact mode checks the gates against it. */
      pint?: string;
      /** A dropped term. Exact mode must not certify the gates. */
      unver?: 1;
      /** Exact mode cannot certify this value; float keeps its own. */
      xu?: 1;
      /** A zero whose signed parts are not tracked (facts.ts isComplexZero). */
      cz?: 1;
      /** Sign of a refused zero product certain as a final value (facts.ts terminalZeroSign). */
      tz?: -1 | 1;
      /** Imaginary-zero sign the parser stamped (facts.ts cutImagOf). */
      iz?: -1 | 0 | 1;
      /** Built from a ln 0, pole, or division by 0: an ∞ − ∞ here can be the value. */
      inf?: 1;
      /**
       * A huge integer kept beside a non-integer (facts.ts besideSumOf): the integer's
       * token, the small operand's token (packed even though no gate uses it), and
       * whether it was a subtraction. Without them the worker refuses the circuit.
       */
      bsH?: number;
      bsO?: number;
      bsSub?: 1;
      /** Library meanings recorded on this gate (facts.ts meaningsOf): [fn, argId] or [fn, argId, yId]. */
      mn?: Array<[MeaningFn, number] | [MeaningFn, number, number]>;
      /** Inverse-trig lowering: this node is f(invA). The point engine does not read it. */
      inv?: "asin" | "acos" | "acosh" | "atanh" | "atan";
      invA?: number;
      /** Series shortcut recorded as f(serA). The point engine does not read it. */
      ser?: SeriesMeaning["fn"];
      serA?: number;
      /** Theorem A side when ser is asinAsym. 1 is U, −1 is L. */
      asym?: 1 | -1;
      /** The primary series meaning is an exclusive tail (ball uses the Taylor ball alone). */
      ex?: 1;
      /** Additional series shortcuts when a hash-consed node carries more than one. A 4th slot of 1 is exclusive. */
      sers?: Array<[SeriesMeaning["fn"], number] | [SeriesMeaning["fn"], number, 1 | -1 | 0] | [SeriesMeaning["fn"], number, 1 | -1 | 0, 1]>;
    };

/** The two operands of each sum or difference recorded on a gate: its add note, built sum, built difference. */
function sumArms(n: Node): { left: Node; right: Node }[] {
  const arms: { left: Node; right: Node }[] = [];
  const note = precisionNoteOf(n);
  if (note?.kind === "add") arms.push(note);
  const sum = sumOperandsOf(n);
  if (sum) arms.push(sum);
  const sub = subOperandsOf(n);
  if (sub) arms.push(sub);
  return arms;
}

/** True when a known component is below the 120-digit floor and must travel with the circuit. */
function tinyPoint(re: number, im: number): boolean {
  const take = (part: number) => Number.isFinite(part) && part !== 0 && Math.floor(Math.log10(Math.abs(part))) <= -90;
  return take(re) || take(im);
}

export type PackedCircuit = { version: number; tokens: Wire[]; root: number };

export function packCircuit(root: Node): PackedCircuit {
  const tokens: Wire[] = [];
  const idOf = new Map<Node, number>();
  /** Every gate emitted, in order, for the note pass below. */
  const gates: { n: Node; token: Extract<Wire, { k: "E" }> }[] = [];
  const packFrom = (start: Node): void => {
  const visiting = new Set<Node>();
  const stack: { n: Node; seen: boolean }[] = [{ n: start, seen: false }];
  while (stack.length) {
    const frame = stack.pop();
    if (!frame) break;
    if (idOf.has(frame.n)) continue;
    if (frame.n.type !== "eml" || !frame.n.a || !frame.n.b) {
      const i = tokens.length;
      idOf.set(frame.n, i);
      if (frame.n.type === "one") tokens.push(frame.n === ONE ? { i, k: "1" } : { i, k: "1", own: 1 });
      else if (frame.n.type === "var") tokens.push({ i, k: "v", n: frame.n.name });
      else if (frame.n.type === "input") {
        // JSON drops Infinity and the sign of zero. The fresh worker receives the
        // circuit that way. PostMessage keeps both, and nfr/nfi/nzr/nzi say the same.
        const re = frame.n.value.re;
        const im = frame.n.value.im;
        const token: Wire = {
          i,
          k: "in",
          re: Number.isFinite(re) ? re : 0,
          im: Number.isFinite(im) ? im : 0,
          label: frame.n.label,
        };
        if (re === Infinity) token.nfr = 1;
        else if (re === -Infinity) token.nfr = -1;
        else if (Object.is(re, -0)) token.nzr = 1;
        if (im === Infinity) token.nfi = 1;
        else if (im === -Infinity) token.nfi = -1;
        else if (Object.is(im, -0)) token.nzi = 1;
        packFacts(frame.n, token);
        tokens.push(token);
      }
      continue;
    }
    if (!frame.seen) {
      if (visiting.has(frame.n)) continue;
      visiting.add(frame.n);
      stack.push({ n: frame.n, seen: true });
      // A remembered huge sum's operands go first, so their ids exist when this gate is emitted.
      const beside = besideSumOf(frame.n);
      if (beside) {
        if (!visiting.has(beside.other)) stack.push({ n: beside.other, seen: false });
        if (!visiting.has(beside.huge)) stack.push({ n: beside.huge, seen: false });
      } else if (!isMarkedExactInt(frame.n)) {
        for (const m of meaningsOf(frame.n)) {
          if (m.y && m.y !== frame.n && !visiting.has(m.y)) stack.push({ n: m.y, seen: false });
          if (m.arg !== frame.n && !visiting.has(m.arg)) stack.push({ n: m.arg, seen: false });
        }
      }
      stack.push({ n: frame.n.b, seen: false });
      stack.push({ n: frame.n.a, seen: false });
      for (const m of invMeaningsOf(frame.n)) if (m.arg !== frame.n && !visiting.has(m.arg)) stack.push({ n: m.arg, seen: false });
      for (const m of seriesMeaningsOf(frame.n)) if (m.arg !== frame.n && !visiting.has(m.arg)) stack.push({ n: m.arg, seen: false });
      continue;
    }
    visiting.delete(frame.n);
    const a = idOf.get(frame.n.a);
    const b = idOf.get(frame.n.b);
    if (a === undefined || b === undefined) continue;
    const i = tokens.length;
    idOf.set(frame.n, i);
    const note = precisionNoteOf(frame.n);
    const token: Wire = { i, k: "E", a, b };
    if (note?.kind === "pole") token.pole = idOf.get(note.arg);
    else if (note?.kind === "trig") token.trig = idOf.get(note.arg);
    else if (note?.kind === "asinh") token.asinh = idOf.get(note.arg);
    else if (note?.kind === "arcosh") token.acosh = idOf.get(note.arg);
    else if (note?.kind === "add") {
      token.addL = idOf.get(note.left);
      token.addR = idOf.get(note.right);
    }
    const known = approxValue(frame.n);
    if (known && tinyPoint(known.re, known.im)) {
      token.kr = known.re;
      token.ki = known.im;
    }
    const beside = besideSumOf(frame.n);
    if (beside) {
      const h = idOf.get(beside.huge);
      const o = idOf.get(beside.other);
      if (h !== undefined && o !== undefined) {
        token.bsH = h;
        token.bsO = o;
        if (beside.op === "sub") token.bsSub = 1;
      }
    } else if (!isMarkedExactInt(frame.n)) {
      const ms = meaningsOf(frame.n);
      if (ms.length > 0) {
        const packed: Array<[MeaningFn, number] | [MeaningFn, number, number]> = [];
        for (const m of ms) {
          const argId = idOf.get(m.arg);
          const yId = m.y ? idOf.get(m.y) : undefined;
          if (argId !== undefined && (!m.y || yId !== undefined)) {
            packed.push(yId !== undefined ? [m.fn, argId, yId] : [m.fn, argId]);
          }
        }
        if (packed.length > 0) token.mn = packed;
      }
    }
    packFacts(frame.n, token);
    const inv = invMeaningsOf(frame.n);
    const invArg = inv[0] ? idOf.get(inv[0].arg) : undefined;
    if (inv[0] && invArg !== undefined) {
      token.inv = inv[0].fn;
      token.invA = invArg;
    }
    const seriesList = seriesMeaningsOf(frame.n);
    const series = seriesList[0];
    const seriesArg = series ? idOf.get(series.arg) : undefined;
    if (series && seriesArg !== undefined) {
      token.ser = series.fn;
      token.serA = seriesArg;
      if (series.side) token.asym = series.side === "U" ? 1 : -1;
      if (series.exclusive) token.ex = 1;
      if (seriesList.length > 1) {
        const extra: Array<[SeriesMeaning["fn"], number] | [SeriesMeaning["fn"], number, 1 | -1 | 0] | [SeriesMeaning["fn"], number, 1 | -1 | 0, 1]> = [];
        for (let k = 1; k < seriesList.length; k += 1) {
          const m = seriesList[k] as SeriesMeaning;
          const mArg = idOf.get(m.arg);
          if (mArg === undefined) continue;
          const side = m.side === "U" ? 1 : m.side === "L" ? -1 : 0;
          if (m.exclusive) extra.push([m.fn, mArg, side, 1]);
          else if (m.side) extra.push([m.fn, mArg, side]);
          else extra.push([m.fn, mArg]);
        }
        if (extra.length > 0) token.sers = extra;
      }
    }
    tokens.push(token);
    gates.push({ n: frame.n, token });
  }
  };
  packFrom(root);
  const rootId = idOf.get(root);
  if (rootId === undefined) throw new Error("The circuit could not be packed.");
  // Sum and difference notes (an add note, builtSumOf, builtSubOf). The ball engine refuses
  // an infinite operand of such a sum, so the worker needs them to refuse what the page
  // refuses. Their operands are often not gates of the circuit, so they are packed here,
  // after the circuit, as subgraphs of their own: packing them inside the walk above can
  // meet a gate that is still being packed. unpackCircuit attaches these notes after every
  // node exists. Gates packed for a note get their own notes too (the loop reaches them).
  for (let g = 0; g < gates.length; g += 1) {
    const { n, token } = gates[g] as (typeof gates)[number];
    for (const arm of sumArms(n)) {
      if (!idOf.has(arm.left)) packFrom(arm.left);
      if (!idOf.has(arm.right)) packFrom(arm.right);
    }
    const note = precisionNoteOf(n);
    if (note?.kind === "add") {
      token.addL = idOf.get(note.left);
      token.addR = idOf.get(note.right);
    }
    const sum = sumOperandsOf(n);
    if (sum) {
      token.sumL = idOf.get(sum.left);
      token.sumR = idOf.get(sum.right);
    }
    const sub = subOperandsOf(n);
    if (sub) {
      token.subL = idOf.get(sub.left);
      token.subR = idOf.get(sub.right);
    }
  }
  return { version: WIRE_VERSION, tokens, root: rootId };
}

export function unpackCircuit(tokens: Wire[], root: number, version?: number): Node {
  if (version !== undefined && version !== WIRE_VERSION) {
    throw new Error(`Unsupported wire version: ${version} (expected ${WIRE_VERSION}).`);
  }
  const nodes: Node[] = [];
  for (const tok of tokens) {
    if (tok.k === "1") nodes[tok.i] = tok.own ? freshOne() : ONE;
    else if (tok.k === "v") nodes[tok.i] = V(tok.n);
    else if (tok.k === "in") {
      const re = tok.nzr === 1 ? -0 : tok.nfr === 1 ? Infinity : tok.nfr === -1 ? -Infinity : tok.re;
      const im = tok.nzi === 1 ? -0 : tok.nfi === 1 ? Infinity : tok.nfi === -1 ? -Infinity : tok.im;
      // A finite input leaf is shared by its value. A signless or refused mark, or a
      // signed terminal zero, must not reach every other 0.
      const node = tok.cz || tok.unver || tok.xu || tok.tz || tok.iz !== undefined ? freshInput({ re, im }, tok.label) : input({ re, im }, tok.label);
      unpackFacts(node, tok);
      nodes[tok.i] = node;
    }
    else {
      const a = nodes[tok.a];
      const b = nodes[tok.b];
      if (!a || !b) throw new Error("The circuit was incomplete.");
      const node = E(a, b);
      nodes[tok.i] = node;
      if (tok.pole !== undefined && nodes[tok.pole]) notePrecision(node, { kind: "pole", arg: nodes[tok.pole] });
      else if (tok.trig !== undefined && nodes[tok.trig]) notePrecision(node, { kind: "trig", arg: nodes[tok.trig] });
      else if (tok.asinh !== undefined && nodes[tok.asinh]) notePrecision(node, { kind: "asinh", arg: nodes[tok.asinh] });
      else if (tok.acosh !== undefined && nodes[tok.acosh]) notePrecision(node, { kind: "arcosh", arg: nodes[tok.acosh] });
      else if (tok.addL !== undefined && tok.addR !== undefined && nodes[tok.addL] && nodes[tok.addR]) {
        notePrecision(node, { kind: "add", left: nodes[tok.addL], right: nodes[tok.addR] });
      }
      if (tok.kr !== undefined && tok.ki !== undefined) noteApprox(node, { re: tok.kr, im: tok.ki });
      if (tok.bsH !== undefined && tok.bsO !== undefined && nodes[tok.bsH] && nodes[tok.bsO]) {
        noteBesideSum(node, nodes[tok.bsH] as Node, nodes[tok.bsO] as Node, tok.bsSub ? "sub" : "add");
      }
      if (tok.mn) {
        for (const entry of tok.mn) {
          const arg = nodes[entry[1]];
          const y = entry[2] !== undefined ? nodes[entry[2]] : undefined;
          if (arg && (entry[2] === undefined || y)) noteMeaning(node, entry[0], arg, y);
        }
      }
      unpackFacts(node, tok);
      if (tok.inv && tok.invA !== undefined && nodes[tok.invA]) noteInvMeaning(node, tok.inv, nodes[tok.invA] as Node);
      if (tok.ser && tok.serA !== undefined && nodes[tok.serA]) {
        noteSeriesMeaning(node, tok.ser, nodes[tok.serA] as Node, tok.asym === 1 ? "U" : tok.asym === -1 ? "L" : undefined, tok.ex === 1);
      }
      if (tok.sers) {
        for (const entry of tok.sers) {
          const arg = nodes[entry[1]];
          if (!arg) continue;
          const side = entry[2] === 1 ? "U" : entry[2] === -1 ? "L" : undefined;
          noteSeriesMeaning(node, entry[0], arg, side, entry[3] === 1);
        }
      }
    }
  }
  // Sum and difference notes whose operands were packed after the gate (packCircuit's note pass).
  for (const tok of tokens) {
    if (tok.k !== "E") continue;
    const node = nodes[tok.i] as Node;
    const noPrecision = tok.pole === undefined && tok.trig === undefined && tok.asinh === undefined && tok.acosh === undefined;
    if (noPrecision && tok.addL !== undefined && tok.addR !== undefined && nodes[tok.addL] && nodes[tok.addR] && !precisionNoteOf(node)) {
      notePrecision(node, { kind: "add", left: nodes[tok.addL] as Node, right: nodes[tok.addR] as Node });
    }
    if (tok.sumL !== undefined && tok.sumR !== undefined && nodes[tok.sumL] && nodes[tok.sumR]) {
      noteBuiltSum(node, nodes[tok.sumL] as Node, nodes[tok.sumR] as Node);
    }
    if (tok.subL !== undefined && tok.subR !== undefined && nodes[tok.subL] && nodes[tok.subR]) {
      noteBuiltSub(node, nodes[tok.subL] as Node, nodes[tok.subR] as Node);
    }
  }
  const node = nodes[root];
  if (!node) throw new Error("The circuit was incomplete.");
  return node;
}
