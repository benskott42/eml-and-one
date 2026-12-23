import { createHash } from "node:crypto";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { exactPayload, reportText } from "../report";
import { invMeaningsOf } from "../facts";
import { tArccos, tArcosh, tArcsin, tArctan, tArtanh } from "../library";
import { V, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Round 10's enclosure-fail rows that are signed zero or an inverse trig
 * (docs/design/ball-engine-round10-listing.txt). Each text is what this engine
 * prints. The scoreboard's cert_check is the oracle: a bound must contain the
 * true part, and a printed number must be within 1e-10 relative.
 *
 * Row 11 is a Hölder disc. At 120 digits its radius is about 10^(−58); the
 * report climbs while a part is still a bound, so the printed certificate is
 * the 240-digit disc, "|Re| < 10^−118" / "|Im| < 10^−118". It is not exact 0. No x/x rule.
 * acos(0) is π/2 with imaginary part +0: an exact −0 imag makes cos skip its
 * axis rule, and the row would not certify. The value is the same real.
 *
 * The five generic lowerings of a variable are pure 1/x/E words. The check
 * hashes the live word. A drift from tArcsin(V("z")) and the other four fails it.
 */
const ROWS: Array<[string, string]> = [
  ["(((-0)-(10^(-100)*i))+cos((10^(-100)*i)))", "1 − 1×10^−100i"],
  ["asin(exp((0)))", "1.570796326795"],
  ["atan(acosh((-0)))", "1.570796326795 + 0.752469267142i"],
  ["tan(((10^(-130))-tan((-0))))", "1×10^−130"],
  ["acos(exp((ln(0))))", "1.570796326795"],
  ["((-0)-((0)+(exp(-1000))))", "−5.075958897549×10^−435"],
  ["((i)-((3*pi/2)/(ln(0))))", "i"],
  ["((-1)+cos(acos((-0))))", "−1"],
  ["asin(((pi)-(-i)))", "1.248543032813 + 1.86711439316i"],
  ["(acosh(((-1)+(exp(-300))))/acos(((-1)-(-0))))", "0.999999999999999999999999999999999999999999999999999999999999999997i"],
  ["acos(((pi)/(pi)))", "|Re| < 10^−238, |Im| < 10^−238"],
];

const WORDS: Array<[(z: Node) => Node, string, number, string]> = [
  [tArcsin, "asin", 14871, "8d000299308628b74aab9429aec5ce7f270aeb410e2307b86183a8070540d6b6"],
  [tArccos, "acos", 104473, "bcd28dc16b547a220d46bf2d506731b67c19001fa16bf69f6f5ff81c14e4fe23"],
  [tArctan, "atan", 1711, "8cb52f04a96779bbaa1dda5f8016719f3a3e6dedffc32a73f13569b144bb87b7"],
  [tArcosh, "acosh", 3083, "0966ddc370fe98cf31a5fbc1f860fd647b7d65633da600e37c4d050f1cf864f8"],
  [tArtanh, "atanh", 617, "bc2e9edcbedac9a65bf3721ba0f54c79bc5aaa1746de8dd9953b42f07a0b0bea"],
];

function walk(n: Node, seen: Set<Node>, out: Node[]): void {
  if (seen.has(n)) return;
  seen.add(n);
  out.push(n);
  if (n.type === "eml") {
    walk(n.a, seen, out);
    walk(n.b, seen, out);
  }
}

const checkModule: CheckModule = {
  id: 187,
  weight: 60000,
  run(ctx) {
    for (const [source, want] of ROWS) {
      const rep = ballExactReport(compileExpression(source, {}), {}, { maxNodes: 80_000, deadline: performance.now() + 60_000 });
      const got = rep.unverified ? null : reportText(rep);
      if (got !== want) ctx.fail(`FAIL fail-class ${source}: got ${got ?? `refused ${rep.ballReason}`} want ${want}`);
      if (rep.unverified) continue;
      const packed = packCircuit(compileExpression(source, {}));
      const wired = exactPayload(reportUnpacked(packed.tokens, packed.root, 80_000, {}, undefined, "ball").report);
      if (JSON.stringify(wired) !== JSON.stringify(exactPayload(rep))) ctx.fail(`FAIL fail-class wire ${source}`);
    }
    // acos(π/3) is a real x > 1 (Im +0): Annex G takes the −i bank with exact 0 real part.
    const cut = ballExactReport(compileExpression("acos(pi/3)", {}), {}, { maxNodes: 80_000, deadline: performance.now() + 20_000 });
    if (reportText(cut) !== "−0.306042108613i") ctx.fail(`FAIL fail-class cut: acos(pi/3) got ${cut.unverified ? cut.ballReason : reportText(cut)}`);
    const z = V("z");
    for (const [fn, name, len, hash] of WORDS) {
      const root = fn(z);
      const nodes: Node[] = [];
      walk(root, new Set(), nodes);
      const marked = nodes.filter((n) => invMeaningsOf(n).some((m) => m.fn === name && m.arg === z));
      if (marked.length !== 1) ctx.fail(`FAIL fail-class word ${name}: ${marked.length} marks`);
      const word = marked[0] ? variableRpnFromNode(marked[0], 4_000_000) : null;
      const got = word ? createHash("sha256").update(word).digest("hex") : "";
      if (!word || word.length !== len || got !== hash) ctx.fail(`FAIL fail-class word ${name}: len ${word?.length ?? 0} hash ${got}`);
    }
  },
};

export default checkModule;
