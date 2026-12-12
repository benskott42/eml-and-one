import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { V, nodeFromRpn, type Node } from "../node";
import { reportUnpacked } from "../packed-eval";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * A product with an exact 0 factor was refused when the other factor's sign
 * was knowable: a proven integer past the float range (10^309), or a real
 * quotient whose enclosure was not stored ((3·π)/2). sign(0·a) is sign(a).
 * A product whose imaginary part is −0 stays refused: the screen would print +0.
 *
 * One sign for 0·a holds only when both factors carry their true signs. A zero
 * inside a quotient's gate walk is a limit: given one sign there, (x/0)/1 at
 * x = i certified ∞ for ∞i. A product with an infinity no limit rule decides
 * refuses: (x/0)·1 at x = i printed ∞ (before this PR too). Each row is the
 * true value or a refusal, on the typed, loaded and keys routes.
 */
function text(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}

function typed(source: string): { ball: string; wire: string } {
  const node = compileExpression(source, {});
  const packed = packCircuit(node);
  return {
    ball: text(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: text(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

type Key = { k: "x" } | { k: "num"; t: string } | { k: "bin"; n: string; l: Key; r: Key };
const X: Key = { k: "x" };
const num = (t: string): Key => ({ k: "num", t });
const bin = (n: string, l: Key, r: Key): Key => ({ k: "bin", n, l, r });

function viaKeys(key: Key, x: string): Entry {
  if (key.k === "num") return entry(readScalar(key.t, "x"), key.t, "exact");
  if (key.k === "x") return entry(nodeFromRpn(["x"]), "x", "exact", {}, { x: readScalar(x, "x") });
  const l = viaKeys(key.l, x);
  const r = viaKeys(key.r, x);
  const pressed = pressBinary(key.n, l, r);
  return entry(pressed.node, key.n, "exact", pressed.bound, pressed.boundNodes, pressed.skipAgreement, pressed.target);
}

/** typed, loaded (the exported word with the x field), and keys readings of one row. */
function routes(source: string, x: string, key: Key): Array<[string, string]> {
  const report = (node: Node) => text(ballExactReport(node, {}, { maxNodes: 80_000 }));
  const out: Array<[string, string]> = [["typed", report(compileSubmission(source, x, "0").node)]];
  const word = variableRpnFromNode(compileExpression(source, { x: V("x") as Node }), 100_000);
  if (word) {
    const rpn = Array.isArray(word) ? word.join("") : word;
    const fields: Record<string, Node> = rpn.includes("x") ? { x: readScalar(x, "x") } : {};
    const item = entry(nodeFromRpn(rpn.split("")), rpn, "exact", {}, fields);
    out.push(["loaded", report(item.target ?? item.node)]);
  } else out.push(["loaded", "no word"]);
  const keyed = viaKeys(key, x);
  out.push(["keys", report(keyed.target ?? keyed.node)]);
  return out;
}

function bound(source: string, re: number, im: number): string {
  const node = compileExpression(source, { z: V("z") as Node });
  return text(ballExactReport(node, { z: { re, im } }, { maxNodes: 80_000 }));
}

const checkModule: CheckModule = {
  id: 235,
  weight: 800,
  run(ctx) {
    const certified: Array<[string, string]> = [
      ["0*(10^309)", "0"],
      ["(10^309)*0", "0"],
      ["0*(-(10^309))", "−0"],
      ["(-(10^309))*0", "−0"],
      ["(3*pi/2)*0", "0"],
      ["0*(3*pi/2)", "0"],
      ["(-(3*pi/2))*0", "−0"],
      ["0*(-(3*pi/2))", "−0"],
      // Same overflow, not a pure power of ten.
      ["0*(10^309+1)", "0"],
      ["0*(-(10^309+1))", "−0"],
    ];
    for (const [source, want] of certified) {
      const got = typed(source);
      if (got.ball !== want || got.wire !== want) ctx.fail("FAIL check 235", source, "want", want, "ball", got.ball, "wire", got.wire);
    }

    const refused = ["(sqrt(2)^2-2)*0", "0*exp(1000)", "(1+i)*0"];
    // (−1±i)·(+0) is the real −0. The unprinted imag sign is the other part.
    const signed = ["(-1-i)*0", "(-1+i)*0"];
    for (const source of signed) {
      const got = typed(source);
      if (got.ball !== "−0" || got.wire !== "−0") ctx.fail("FAIL check 235 signed", source, got.ball, got.wire);
    }
    for (const source of refused) {
      const got = typed(source);
      if (got.ball !== "refused" || got.wire !== "refused") ctx.fail("FAIL check 235 refused", source, got.ball, got.wire);
    }

    const kept: Array<[string, string]> = [
      ["0*cos(2)", "−0"],
      ["0*(10^300)", "0"],
      ["2^(0*(-(10^309)))", "1"],
    ];
    for (const [source, want] of kept) {
      const got = typed(source);
      if (got.ball !== want || got.wire !== want) ctx.fail("FAIL check 235 kept", source, "want", want, "ball", got.ball, "wire", got.wire);
    }

    // (z)*0 at a binding. A real ±0 is that sign. An imaginary −0 is refused.
    const rows: Array<[number, number, string]> = [
      [-2, 0, "−0"],
      [2, 0, "0"],
      [-0, 0, "−0"],
      [0, 0, "0"],
      [-1, 1, "−0"],
      [1, 1, "0"],
      [1, -1, "0"],
      [-1, -1, "refused"],
    ];
    for (const [re, im, want] of rows) {
      const got = bound("(z)*0", re, im);
      if (got !== want) ctx.fail("FAIL check 235 (z)*0", re, im, "got", got, "want", want);
    }
    const other = bound("0*(z)", -2, 0);
    if (other !== "−0") ctx.fail("FAIL check 235 0*(z)", other);
    // The sign is not read: 2 to a zero power is 1, including the refused product.
    const power = bound("2^((z)*0)", -1, -1);
    if (power !== "1") ctx.fail("FAIL check 235 power", power);

    // A non-real infinity through /1, /2 or ·1. want is the true value (C7, real
    // divisor part by part); refusable rows may also refuse. A real ∞ or −∞ here
    // is the dropped imaginary infinity.
    const lead = bin("add", num("-2"), bin("mul", num("1e-20"), num("i")));
    const infRows: Array<[string, string, Key, string, boolean]> = [
      ["(x/0)/1", "i", bin("div", bin("div", X, num("0")), num("1")), "∞i", false],
      ["(x/0)/1", "-i", bin("div", bin("div", X, num("0")), num("1")), "−∞i", false],
      ["(x/0)/2", "i", bin("div", bin("div", X, num("0")), num("2")), "∞i", false],
      ["(x/0)/1", "-1-i", bin("div", bin("div", X, num("0")), num("1")), "−∞ − ∞i", true],
      ["(x/(-0))/1", "-2+1e-20*i", bin("div", bin("div", X, num("-0")), num("1")), "∞ − ∞i", true],
      ["(x/(-0))/1", "1+1e-20*i", bin("div", bin("div", X, num("-0")), num("1")), "−∞ − ∞i", true],
      ["((-2+1e-20*i)/(-0))/((-2+1e-20*i)^0)", "0", bin("div", bin("div", lead, num("-0")), bin("pow", lead, num("0"))), "∞ − ∞i", true],
      ["(x/0)*1", "i", bin("mul", bin("div", X, num("0")), num("1")), "∞i", true],
      // 0·10^400 certifies ±0 only at the root, so expressions built on it refuse
      // (or have no 1-only word when −0 is an input), rather than dropping ∞i or signs.
      ["(x/(-0*10^400))*1", "cos(2)*i", bin("mul", bin("div", X, num("-0*10^400")), num("1")), "∞i", true],
      ["(x/(0*10^400))*1", "-1/0", bin("mul", bin("div", X, num("0*10^400")), num("1")), "−∞", true],
      ["(x/1)*1", "-1/0", bin("mul", bin("div", X, num("1")), num("1")), "−∞", true],
      // −2·0 is −0, and its reciprocal power −∞. Loaded, the field −2 carries an
      // unsigned imaginary 0, so the product's sign is not known: refuse, not ∞.
      ["(x*(0*10^400))^(-1)", "-2", bin("pow", bin("mul", X, num("0*10^400")), num("-1")), "−∞", true],
      ["(x*0)^(-1)", "-10^309", bin("pow", bin("mul", X, num("0")), num("-1")), "−∞", true],
    ];
    for (const [source, x, key, want, mayRefuse] of infRows) {
      for (const [route, got] of routes(source, x, key)) {
        if (got !== want && !(mayRefuse && (got === "refused" || (route === "loaded" && got === "no word")))) {
          ctx.fail("FAIL check 235 infinity", route, source, "x =", x, "got", got, "want", want);
        }
      }
    }

    // Adding 0 to a terminal −0 is +0: (−0)+(+0) = +0. Subtracting +0 keeps −0.
    // Refusal is still allowed. Inheriting −0 onto the sum is not.
    const outer: Array<[string, string]> = [
      ["(-0*10^400)+0", "0"],
      ["((3*pi/2)*(-sin(0)))+0", "0"],
      ["(-0*10^400)-0", "−0"],
      ["(0*10^400)/1", "0"],
      ["(-0*10^400)^1", "−0"],
    ];
    for (const [src, screen] of outer) {
      const got = typed(src);
      const ok = (value: string) => value === "refused" || value === screen;
      if (!ok(got.ball) || !ok(got.wire)) ctx.fail("FAIL check 235 terminalZero outer", src, got.ball, got.wire);
    }
  },
};

export default checkModule;
