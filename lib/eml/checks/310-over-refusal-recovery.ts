import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { signStamped } from "../library";
import { isolateCircuit, nodeFromRpn, resetPrecisionRegistryForTests, type Node, V } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Over-refusal recoveries (check 310):
 * 1. Real sqrt(+∞) stays real +∞ (C99 G.7), so sqrt(inf)^2, sqrt(+inf)^2, (sqrt(1/0))^2,
 *    (-sqrt(inf))^2 and sqrt(inf)*inf certify ∞, and sqrt(inf)^(-1) / (-sqrt(inf))^(-1) certify 0 / −0,
 *    while sqrt(-inf)^2, sqrt(ln(0))^2, sqrt(inf+0*i)^2 and sqrt(ln(0))*inf stay refused.
 * 2. Stack keys for exp(800)/(+inf) and exp(800)/(-inf) certify 0 and −0 (matching typed/wire),
 *    and (1/ln(0))^2 certifies 0, while (1/0)/(1/0) and (exp(800)+i)/(-inf) stay refused.
 * 3. Finite complex numerators with both parts proved nonzero over atan(±i) ((1+i)/atan(i) = 0 − 0i,
 *    (1+i)/atan(-i) = −0 + 0i, etc.) certify their exact Annex G signed zeros, while underflowed
 *    numerators ((exp(-800)+i)/atan(i)), real numerators (1/atan(i)) and atan(i)^2 stay refused.
 * 4. Complex inverse trig/hyperbolic calls on finite x ± 0i away from their zeros track the Annex G
 *    imaginary-zero sign, so acos(acos(0+0*i)) = 1.023227478548i (lower bank), acos(acos(0-0*i)) =
 *    −1.023227478548i, asin(acos(0.5+0*i)) = 1.570796326795 − 0.306042108613i, etc., while real
 *    acos(acos(0)) stays −1.023227478548i, acosh(asin(0.5-0*i)) stays refused, and zero-valued
 *    boundary calls (asin(0-0*i), atan(0-0*i), asinh(0-0*i), atanh(0-0*i)) stay refused.
 * 5. W2 rows (6*i+(-6*i), acos(((pi)/(pi)))) stay proved bounds so no unfollowed zero sign is claimed.
 */
function cert(report: ExactReport): string {
  return report.unverified ? "refused" : reportText(report).replace(/\u200b/g, "");
}

function routes(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 80_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 80_000).report),
  };
}

const literal = (source: string): { app: string; wire: string } => routes(compileExpression(source, {}));

function loaded(source: string, fresh = false): { app: string; wire: string } {
  const rpn = isolateCircuit(() => {
    const n = compileExpression(source, { x: V("x") });
    return signStamped(n) ? null : variableRpnFromNode(n, 100_000);
  });
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  if (fresh) resetPrecisionRegistryForTests();
  return isolateCircuit(() => {
    const item = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, {});
    return routes(item.target ?? item.node);
  });
}

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const press1 = (name: string, a: Entry): Entry => {
  const r = pressUnary(name, a);
  return entry(r.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, r.target);
};
const press2 = (name: string, a: Entry, b: Entry): Entry => {
  const r = pressBinary(name, a, b);
  return entry(r.node, name, "exact", r.bound, r.boundNodes, r.skipAgreement, r.target);
};
const keysRow = (item: Entry): { app: string; wire: string } => routes(item.target ?? item.node);

const checkModule: CheckModule = {
  id: 310,
  weight: 300,
  run(ctx) {
    const R = "refused";
    const W = "no-word";
    const rows: Array<[string, { app: string; wire: string }, readonly string[]]> = [];

    // 1. Real sqrt(+inf) recoveries and negative/complex guards.
    const exactTyped: Array<[string, string]> = [
      ["sqrt(inf)^2", "∞"],
      ["sqrt(+inf)^2", "∞"],
      ["(sqrt(1/0))^2", "∞"],
      ["(-sqrt(inf))^2", "∞"],
      ["sqrt(inf)^(-1)", "0"],
      ["(-sqrt(inf))^(-1)", "−0"],
      ["sqrt(inf)^(-2)", "0"],
      ["sqrt(inf)*inf", "∞"],
      // 2. exp(800)/±inf and (1/ln(0))^2 on typed/wire.
      ["exp(800)/inf", "0"],
      ["exp(800)/(-inf)", "−0"],
      ["(1/ln(0))^2", "0"],
      // 3. Finite complex over atan(±i).
      ["(1+i)/atan(i)", "0 − 0i"],
      ["(1+i)/atan(-i)", "−0"],
      ["(-1+i)/atan(i)", "0"],
      ["(1-i)/atan(i)", "−0"],
      ["(-1-i)/atan(i)", "−0"],
      // 4. Complex inverse-trig zero-sign tracking (Annex G).
      ["acos(0+0*i)", "1.570796326795"],
      ["acos(0-0*i)", "1.570796326795"],
      ["acos(acos(0+0*i))", "1.023227478548i"],
      ["acos(acos(0-0*i))", "−1.023227478548i"],
      ["acos(acos(10^-240+0*i))", "1.023227478548i"],
      ["acos(acos(-1+0*i))", "1.811526272461i"],
      ["asin(acos(0+0*i))", "1.570796326795 − 1.023227478548i"],
      ["asin(acos(0.5+0*i))", "1.570796326795 − 0.306042108613i"],
      ["acos(acos(0.5+0*i))", "0.306042108613i"],
      ["acos(acos(0.5-0*i))", "−0.306042108613i"],
      ["acos(atan(2-0*i))", "0.45888583071i"],
      ["acos(asinh(2-0*i))", "0.910203733965i"],
      ["acos(acosh(2-0*i))", "0.776530394229i"],
      // Real operand keeps real function (G.7).
      ["acos(acos(0))", "−1.023227478548i"],
      // 5. W2 rows stay sign-safe bounds.
      ["6*i+(-6*i)", "0 to 474 digits"],
      ["acos(((pi)/(pi)))", "0 to 238 digits"],
    ];
    for (const [source, want] of exactTyped) {
      rows.push([`literal ${source}`, literal(source), [want]]);
    }

    // Loaded/fresh must agree or withhold the word (never certify a wrong bank or wrong zero sign).
    for (const [source, want] of [
      ["(sqrt(1/0))^2", ["∞"]],
      ["exp(800)/inf", ["0"]],
      ["(1/ln(0))^2", ["0"]],
      ["(1+i)/atan(i)", ["0 − 0i"]],
      ["acos(acos(0+0*i))", ["1.023227478548i", "(0 to 474 digits) + 1.023227478548i"]],
      ["asin(acos(0.5+0*i))", ["1.570796326795 − 0.306042108613i"]],
    ] as const) {
      rows.push([`loaded ${source}`, loaded(source), [...want, R, W]]);
      rows.push([`fresh ${source}`, loaded(source, true), [...want, R, W]]);
    }

    // Guards that MUST stay refused.
    const mustRefuse = [
      "sqrt(-inf)^2",
      "sqrt(ln(0))^2",
      "sqrt(inf+0*i)^2",
      "sqrt((-1)/0)^2",
      "sqrt(ln(0))*inf",
      "(exp(-800)+i)/atan(i)",
      "1/atan(i)",
      "(-3)/(i/0)",
      "atan(i)^2",
      "acosh(asin(0.5-0*i))",
      "asin(0-0*i)",
      "atan(0-0*i)",
      "asinh(0-0*i)",
      "atanh(0-0*i)",
    ];
    for (const source of mustRefuse) {
      rows.push([`refuse ${source}`, literal(source), [R]]);
    }

    // Keys: exp(800)/(±inf) recover; (1/0)/(1/0) and (exp(800)+i)/(-inf) stay refused.
    const posInf = (): Entry => press2("div", push("1"), push("0"));
    const negInf = (): Entry => press1("minus", posInf());
    const exp800 = (): Entry => press1("exp", push("800"));
    rows.push(["keys exp(800)/(+inf)", keysRow(press2("div", exp800(), posInf())), ["0"]]);
    rows.push(["keys exp(800)/(-inf)", keysRow(press2("div", exp800(), negInf())), ["−0"]]);
    rows.push(["keys (-exp(800))/(+inf)", keysRow(press2("div", press1("minus", exp800()), posInf())), ["−0", R]]);
    rows.push(["keys (-exp(800))/(-inf)", keysRow(press2("div", press1("minus", exp800()), negInf())), ["0", R]]);
    rows.push(["keys (1/0)/(1/0)", keysRow(press2("div", posInf(), posInf())), [R]]);
    rows.push(["keys (exp(800)+i)/(-inf)", keysRow(press2("div", press2("add", exp800(), push("i")), negInf())), [R]]);

    for (const [label, got, want] of rows) {
      if (!want.includes(got.app)) ctx.fail("FAIL check 310", label, "app", got.app, "want", want.join(" | "));
      if (!want.includes(got.wire)) ctx.fail("FAIL check 310", label, "wire", got.wire, "want", want.join(" | "));
    }
  },
};

export default checkModule;
