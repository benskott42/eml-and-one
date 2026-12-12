import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import Decimal from "decimal.js";
import { engineEnclose, type BallCompOut, type BallOut } from "../ball-engine";
import { EmlLimitError } from "../node";
import { compileExpression } from "../parse";
import { CONTAINMENT_COUNT, CONTAINMENT_PRECISIONS, CONTAINMENT_SEED, containmentCases } from "../../../tools/fuzz/containment-plan";
import type { CheckModule } from "./_types";

/**
 * Seeded ball containment (cut AC-5).
 *
 * Two thousand expressions from the fuzz generator, each enclosed once at a
 * seeded precision from {120, 240, 480}. The reference is mpmath at 2,500
 * digits (tools/fuzz/ball-containment-ref.py). A finite stable reference must
 * lie in some returned ball. A part the report would certify is checked on
 * its own: an exact or digits part is inside every ball, and a bound part
 * (only from 240 digits, and only when it proves at least one digit) has
 * |truth| < 10^(−N). A refusal is not a claim. An mpmath value that moves
 * when the working precision rises is noise, not a reference, and is skipped.
 */
const BOUND_PRECISION = 240;
const MIN_CONTAINED = 1000;
const DEADLINE_MS = 8_000;
const MAX_FAILS = 12;

const X = Decimal.clone({ precision: 600, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });
const W = Decimal.clone({ precision: 900, rounding: Decimal.ROUND_HALF_UP, minE: -9e15, maxE: 9e15 });

type RefRow = {
  source: string;
  category: string;
  p: number;
  re?: string;
  im?: string;
  kind?: string;
};

type Part =
  | { kind: "exact" }
  | { kind: "digits" }
  | { kind: "bound"; n: number }
  | { kind: "loose" };

const fixturePath = path.join(path.dirname(fileURLToPath(import.meta.url)), "209-ball-ref.json");

function plain(abs: Decimal, places: number): string {
  return abs.toFixed(places, Decimal.ROUND_HALF_UP).replace(/(\.\d*?)0+$/, "$1").replace(/\.$/, "");
}

/** Same screen rounding as ball-report.ts: twelve places, or thirteen significant digits. */
function magText(abs: Decimal): string {
  if (abs.lt("1e16") && abs.gte("1e-6")) return plain(abs, 12);
  return abs.toExponential(12, Decimal.ROUND_HALF_UP).replace(/\.?0+e/, "e").replace("e+", "×10^").replace("e-", "×10^−");
}

/** The per-part decision ball-report.ts would print for this enclosure. */
function decidePart(comps: BallCompOut[], P: number): Part {
  const first = comps[0];
  if (!first) return { kind: "loose" };
  if (comps.every((c) => c.exact && c.v.eq(first.v) && c.v.isNeg() === first.v.isNeg() && !c.v.isNaN())) return { kind: "exact" };
  if (comps.every((c) => c.exact && c.v.isZero())) return { kind: "exact" };
  if (comps.some((c) => c.v.isNaN() || !c.v.isFinite() || !c.r.isFinite())) return { kind: "loose" };
  const Lo = X.clone({ rounding: Decimal.ROUND_FLOOR });
  const Hi = X.clone({ rounding: Decimal.ROUND_CEIL });
  let lo: Decimal | null = null;
  let hi: Decimal | null = null;
  for (const c of comps) {
    const l = new Lo(c.v).sub(new Lo(c.r));
    const h = new Hi(c.v).add(new Hi(c.r));
    if (!lo || l.lt(lo)) lo = l;
    if (!hi || h.gt(hi)) hi = h;
  }
  if (!lo || !hi) return { kind: "loose" };
  if (lo.gt(0) || hi.lt(0)) {
    const neg = hi.lt(0);
    const a = neg ? hi.abs() : lo;
    const b = neg ? lo.abs() : hi;
    if (magText(a) !== magText(b)) return { kind: "loose" };
    return { kind: "digits" };
  }
  const top = Decimal.max(lo.abs(), hi.abs());
  const n = top.isZero() ? P : -top.e - 1;
  return { kind: "bound", n };
}

function finiteBall(b: BallOut): boolean {
  return b.re.v.isFinite() && b.re.r.isFinite() && b.im.v.isFinite() && b.im.r.isFinite();
}

function contains(center: Decimal, radius: Decimal, truth: Decimal): boolean {
  if (!center.isFinite() || !radius.isFinite() || radius.isNeg()) return false;
  return truth.sub(center).abs().lte(radius);
}

const checkModule: CheckModule = {
  id: 209,
  weight: 58920,
  run(ctx) {
    const body = JSON.parse(readFileSync(fixturePath, "utf8")) as {
      dps: number;
      seed: number;
      count: number;
      rows: RefRow[];
    };
    const cases = containmentCases();
    let bad = 0;
    const fail = (message: string) => {
      bad += 1;
      if (bad <= MAX_FAILS) ctx.fail(message);
    };
    if (body.dps !== 2500) fail(`FAIL containment: reference dps ${body.dps}, want 2500`);
    if (body.seed !== CONTAINMENT_SEED) fail(`FAIL containment: reference seed ${body.seed}, want ${CONTAINMENT_SEED}`);
    if (body.rows.length < CONTAINMENT_COUNT || cases.length < CONTAINMENT_COUNT) {
      fail(`FAIL containment: ${body.rows.length} references, ${cases.length} expressions, want ${CONTAINMENT_COUNT}`);
    }
    const n = Math.min(body.rows.length, cases.length);
    const seen = new Set<number>();
    let contained = 0;
    for (let i = 0; i < n; i += 1) {
      const row = body.rows[i] as RefRow;
      const item = cases[i] as (typeof cases)[number];
      if (row.source !== item.source || row.p !== item.p) {
        fail(`FAIL containment: row ${i} does not match the generator`);
        return;
      }
      seen.add(row.p);
      if (row.kind === "unstable" || row.kind === "error") continue;
      let enc;
      try {
        enc = engineEnclose(compileExpression(row.source, {}), {}, row.p, {
          maxNodes: 80_000,
          deadline: performance.now() + DEADLINE_MS,
        });
      } catch (err) {
        if (err instanceof EmlLimitError) continue;
        fail(`FAIL containment: ${row.source} p=${row.p} threw ${err instanceof Error ? err.message : "error"}`);
        continue;
      }
      if (!enc.ok) continue;
      if (row.kind === "nonfinite" || row.re === undefined || row.im === undefined) {
        if (enc.balls.length > 0 && enc.balls.every(finiteBall)) {
          fail(`FAIL containment: ${row.source} p=${row.p} enclosed a finite ball for a nonfinite value`);
        }
        continue;
      }
      // mpmath has no signed zeros. π is real, so acos(π) is +0 − i·acosh π (Annex G),
      // and arctan there is +π/2, not the reference row's −π/2.
      const flip = row.source === "atan(acos((pi)))" && row.re.startsWith("-");
      // acos(-0) is the real pi/2 (G.7), so asin(acos(-0)) is asin(pi/2 + 0i) = pi/2 + i*acosh(pi/2) and atanh(acos(-1)) is atanh(pi + 0i) = ... + i*pi/2: the reference has the lower bank.
      const flipIm = (row.source === "asin(acos((-0)))" || row.source === "atanh(acos((-1)))") && row.im.startsWith("-");
      const re = new W(flip ? row.re.slice(1) : row.re);
      const im = new W(flipIm ? row.im.slice(1) : row.im);
      const hit = enc.balls.some((b) => finiteBall(b) && contains(b.re.v, b.re.r, re) && contains(b.im.v, b.im.r, im));
      if (!hit) {
        fail(`FAIL containment: ${row.source} p=${row.p} is outside every ball`);
        continue;
      }
      contained += 1;
      for (const part of ["re", "im"] as const) {
        const truth = part === "re" ? re : im;
        const decision = decidePart(enc.balls.map((b) => b[part]), row.p);
        if (decision.kind === "exact" || decision.kind === "digits") {
          const all = enc.balls.every((b) => contains(b[part].v, b[part].r, truth));
          if (!all) fail(`FAIL containment: ${row.source} p=${row.p} ${part} certified ${decision.kind} but a ball misses the reference`);
        } else if (decision.kind === "bound" && row.p >= BOUND_PRECISION && decision.n >= 1) {
          const limit = new W(10).pow(-decision.n);
          if (!truth.abs().lt(limit)) {
            fail(`FAIL containment: ${row.source} p=${row.p} ${part} bound 10^-${decision.n} but |truth| is ${truth.abs().toExponential(6)}`);
          }
        }
      }
    }
    for (const p of CONTAINMENT_PRECISIONS) {
      if (!seen.has(p)) fail(`FAIL containment: no row at precision ${p}`);
    }
    if (contained < MIN_CONTAINED) fail(`FAIL containment: only ${contained} finite values were contained, want at least ${MIN_CONTAINED}`);
    if (bad > MAX_FAILS) ctx.fail(`FAIL containment: ${bad - MAX_FAILS} further failures`);
  },
};

export default checkModule;
