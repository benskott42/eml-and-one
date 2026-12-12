import Decimal from "decimal.js";
import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { engineEnclose } from "../ball-engine";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { isolateCircuit, nodeFromRpn, type Node, V } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A sum on a carried huge integer is a sound enclosure.
 *
 * 1 − 10^400 is kept as an exact integer whose gates hold only the bare power 10^400.
 * A sum built on those gates read the power, not the integer: the ball of
 * (1−10^400)+exp(−1000) was −10^400 ± 10^(−73), with the 1 outside it, and adding
 * 10^400 back printed "0 to 72 digits" where the value is 1 + e^−1000 (every route).
 * The ball now holds the operands' own sum, and a value that was built on the bare
 * gates is refused. Each row wants the right value or a refusal, never another value.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/​/g, "");
}

function routes(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

const typed = (source: string, x: string) => routes(compileSubmission(source, x, "2", "3").node);
const literal = (source: string) => routes(compileExpression(source, {}));

function loaded(source: string, x: string): { app: string; wire: string } {
  const rpn = variableRpnFromNode(compileExpression(source, { x: V("x") }), 100_000);
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  const item = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, { x: readScalar(x, "x") });
  return routes(item.target ?? item.node);
}

/** The word alone, with none of the builders' notes: what a link or a pasted word opens. */
function fresh(source: string): { app: string; wire: string } {
  const rpn = variableRpnFromNode(compileExpression(source, {}), 100_000);
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  return routes(nodeFromRpn(Array.isArray(rpn) ? rpn : rpn.split("")));
}

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const keyed = (build: () => Entry): { app: string; wire: string } => {
  const item = isolateCircuit(build);
  return routes(item.target ?? item.node);
};
/** (1 − 10^400) + exp(−1000), pressed on the keys. */
const carriedSum = (): Entry =>
  binary("add", binary("sub", push("1"), binary("pow", push("10"), push("400"))), unary("exp", push("-1000")));

const checkModule: CheckModule = {
  id: 269,
  weight: 2500,
  run(ctx) {
    const ONE = ["1", "refused"] as const;
    const rows: Array<[string, { app: string; wire: string }, string | readonly string[]]> = [];
    const family = ["*2/2", "*i/i", "*sqrt(2)/sqrt(2)", "*sqrt(-1)/i"];
    for (const tail of family) {
      const source = `((1-10^400)+exp(-1000))${tail}+10^400`;
      rows.push([`literal ${source}`, literal(source), ONE]);
      rows.push([`typed x${tail}+10^400 at x=(1-10^400)+exp(-1000)`, typed(`x${tail}+10^400`, "(1-10^400)+exp(-1000)"), ONE]);
      rows.push([`loaded x${tail}+10^400`, loaded(`x${tail}+10^400`, "(1-10^400)+exp(-1000)"), ONE]);
      // A word this long has no wire form; "no-word" is the answer there.
      rows.push([`fresh ${source}`, fresh(source), [...ONE, "no-word"]]);
    }
    rows.push(
      ["keys ((1-10^400)+exp(-1000))*2/2+10^400", keyed(() => binary("add", binary("div", binary("mul", carriedSum(), push("2")), push("2")), binary("pow", push("10"), push("400")))), ONE],
      ["keys ((1-10^400)+exp(-1000))*i/i+10^400", keyed(() => binary("add", binary("div", binary("mul", carriedSum(), push("i")), push("i")), binary("pow", push("10"), push("400")))), ONE],
      // The same sum with another small part, another sign, and the integer on the right.
      ["literal ((1-10^400)-exp(-1000))*2/2+10^400", literal("((1-10^400)-exp(-1000))*2/2+10^400"), ONE],
      ["literal (exp(-1000)+(1-10^400))*2/2+10^400", literal("(exp(-1000)+(1-10^400))*2/2+10^400"), ONE],
      ["literal ((10^400-1)+exp(-1000))*2/2-10^400", literal("((10^400-1)+exp(-1000))*2/2-10^400"), ["−1", "refused"]],
      ["literal ((3-10^450)+exp(-700))*2/2+10^450", literal("((3-10^450)+exp(-700))*2/2+10^450"), ["3", "refused"]],
      ["literal ((10^400+1)+exp(-1000))*2/2-10^400", literal("((10^400+1)+exp(-1000))*2/2-10^400"), ONE],
      // The sum alone is a value near -10^400: its leading digits are unchanged.
      ["literal (1-10^400)+exp(-1000)", literal("(1-10^400)+exp(-1000)"), ["−1×10^400", "refused"]],
      // A root built on the sum's own gates is refused or right, not off by the integer's 1.
      ["literal sqrt((10^400-1)+2*10^-100)", literal("sqrt((10^400-1)+2*10^-100)"), ["1×10^200", "refused"]],
      ["literal sqrt((10^400-1)+2*10^-100)-10^200", literal("sqrt((10^400-1)+2*10^-100)-10^200"), ["−5×10^−201", "refused"]],

      // Integers just under 2^1024 round to Infinity as a double, so they are carried too (a reviewer found
      // the bound 2^1024 left this window open).
      ["literal ((2^1024-1)+exp(-1000))-2^1024", literal("((2^1024-1)+exp(-1000))-2^1024"), ["−1", "refused"]],
      ["literal (((1-2^1024)+exp(-1000))*2/2)+2^1024", literal("(((1-2^1024)+exp(-1000))*2/2)+2^1024"), ["1", "refused"]],
      ["literal sin((1-2^1024)+0.5)", literal("sin((1-2^1024)+0.5)"), ["0.430693307535", "refused"]],
      ["literal (((2^1024-1)+1/3)*sqrt(2)/sqrt(2))-2^1024", literal("(((2^1024-1)+1/3)*sqrt(2)/sqrt(2))-2^1024"), ["−0.666666666667", "refused"]],
      ["literal (((1-2^1024)-1/3)*2/2)+2^1024", literal("(((1-2^1024)-1/3)*2/2)+2^1024"), ["0.666666666667", "refused"]],
      ["literal ((2^1023*2-1)+exp(-1000))-2^1023*2", literal("((2^1023*2-1)+exp(-1000))-2^1023*2"), ["−1", "refused"]],
      ["literal (2^1024-2^970+exp(-1000))-2^1024", literal("(2^1024-2^970+exp(-1000))-2^1024"), ["−9.979201547674×10^291", "refused"]],
    );
    for (const [name, got, want] of rows) {
      const ok = (value: string) => (typeof want === "string" ? value === want : want.includes(value));
      if (!ok(got.app) || !ok(got.wire)) ctx.fail("FAIL check 269", name, "got", got.app, got.wire, "want", want);
    }

    // The ball itself contains the value. At 480 digits the sum is -(10^400 − 1) + e^−1000, and the
    // 1 must be inside the radius whatever the walk (words or gates) did to get there.
    const W = Decimal.clone({ precision: 900 });
    const sum = compileExpression("(1-10^400)+exp(-1000)", {});
    for (const words of [true, false]) {
      const enc = engineEnclose(sum, {}, 480, { words });
      if (!enc.ok) continue;
      for (const b of enc.balls) {
        // −(10^400 − 1) = 1 − 10^400, plus e^−1000, which is far inside the radius.
        const target = new W(1).sub(new W(10).pow(400));
        if (new W(b.re.v).sub(target).abs().gt(new W(b.re.r))) {
          ctx.fail("FAIL check 269", `ball of (1-10^400)+exp(-1000), words ${words}, does not hold 1 - 10^400`, b.re.v.toString().slice(-20), b.re.r.toString());
        }
      }
    }
  },
};

export default checkModule;
