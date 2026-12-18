import { entry, type Entry } from "../../../components/calculator/entry";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { ballExactReport } from "../ball-report";
import { isolateCircuit, type Node } from "../node";
import { compileExpression } from "../parse";
import { reportUnpacked } from "../packed-eval";
import { reportText, type ExactReport } from "../report";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * asin / acos of a real far past the float64 range (fuzz seed 2008).
 * `2*asin(10^400)+1` printed `4.14159265359 − 1843.454368756356i`: the float reading of
 * 10^400 is Infinity, so no range proved it past 1, the unproved-bank arcsin formula was
 * built, and a sum that folded its gates read the other bank. Annex G puts a real past 1 on
 * Im +0, so the imaginary part of asin(x) is +acosh(x) for every real |x| > 1.
 *
 * An exact huge integer, decimal or rational now has a proved side and magnitude
 * (library.ts realBounds, minMagnitude), so these take the large-argument asymptotic with
 * its own bank check. An argument with no float, no range and no proof of its imaginary
 * sign (sqrt(10^800), 10^400/3) is refused: the bank cannot be read there. Both outcomes
 * are accepted for those controls, a wrong sign never.
 */

const R = "refused";
const LOW = "−";

function cert(report: ExactReport): string {
  return report.unverified ? R : reportText(report).replace(/​/g, "");
}

function pair(node: Node): { app: string; wire: string } {
  const packed = packCircuit(node);
  return {
    app: cert(ballExactReport(node, {}, { maxNodes: 100_000 })),
    wire: cert(reportUnpacked(packed.tokens, packed.root, 100_000).report).replace(/​/g, ""),
  };
}

const push = (text: string): Entry => entry(readScalar(text, "x"), text, "exact");
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};

type Build = () => Entry;
const P = (text: string): Build => () => push(text);
const U = (name: string, a: Build): Build => () => unary(name, a());
const B = (name: string, a: Build, b: Build): Build => () => binary(name, a(), b());

const p10 = (k: string): Build => B("pow", P("10"), P(k));
const asinOf = (k: string): Build => U("arcsin", p10(k));

const checkModule: CheckModule = {
  id: 332,
  weight: 1000,
  run(ctx) {
    const typedWire = (label: string, source: string, ok: (got: string) => boolean, want: string) => {
      const typed = isolateCircuit(() => pair(compileExpression(source, {})));
      if (!ok(typed.app)) ctx.fail("FAIL check 332 typed", label, typed.app, "want", want);
      if (!ok(typed.wire)) ctx.fail("FAIL check 332 wire", label, typed.wire, "want", want);
    };
    const exact = (label: string, source: string, want: string, keys?: Build) => {
      typedWire(label, source, (got) => got === want, want);
      if (!keys) return;
      const item = isolateCircuit(keys);
      const k = pair(item.target ?? item.node);
      if (k.app !== want) ctx.fail("FAIL check 332 keys", label, k.app, "want", want);
      if (k.wire !== want) ctx.fail("FAIL check 332 keys-wire", label, k.wire, "want", want);
    };
    // The value or a refusal, never the other bank.
    const orRefuse = (label: string, source: string, want: string) => typedWire(label, source, (got) => got === want || got === R, `${want} or ${R}`);

    // Fuzz seed 2008 and its siblings.
    exact("2*asin(10^400)+1", "2*asin(10^400)+1", "4.14159265359 + 1843.454368756356i", B("add", B("mul", P("2"), asinOf("400")), P("1")));
    exact("2*asin(10^400)-1", "2*asin(10^400)-1", "2.14159265359 + 1843.454368756356i", B("sub", B("mul", P("2"), asinOf("400")), P("1")));
    exact("2*asin(10^400)+i", "2*asin(10^400)+i", "3.14159265359 + 1844.454368756356i", B("add", B("mul", P("2"), asinOf("400")), P("i")));
    exact("3*asin(10^400)+1", "3*asin(10^400)+1", "5.712388980385 + 2765.181553134535i");
    exact("2*asin(10^330)+1", "2*asin(10^330)+1", "4.14159265359 + 1521.09245573719i", B("add", B("mul", P("2"), asinOf("330")), P("1")));
    exact("10^100*asin(10^400)+1", "10^100*asin(10^400)+1", "1.570796326795×10^100 + 9.217271843782×10^102i");
    exact("(10^300*asin(10^400))-0.1", "(((10^300)*asin((10^400)))-(0.1))", "1.570796326795×10^300 + 9.217271843782×10^302i");

    // Neighbours that were already right, and the other signs and shapes.
    exact("asin(10^400)", "asin(10^400)", "1.570796326795 + 921.727184378178i");
    exact("asin(10^400)*2+1", "asin(10^400)*2+1", "4.14159265359 + 1843.454368756356i");
    exact("2*asin(10^300)+1", "2*asin(10^300)+1", "4.14159265359 + 1382.937350157547i");
    exact("1e100*asin(1e400)+1", "1e100*asin(1e400)+1", "1.570796326795×10^100 + 9.217271843782×10^102i");
    exact("10^300*asin(10^400)-10^300", "10^300*asin(10^400)-10^300", "5.707963267949×10^299 + 9.217271843782×10^302i");
    exact("-asin(10^400)+1", "-asin(10^400)+1", `${LOW}0.570796326795 ${LOW} 921.727184378178i`);
    exact("i*asin(10^400)+1", "i*asin(10^400)+1", `${LOW}920.727184378178 + 1.570796326795i`);
    exact("2*asin(-10^400)+1", "2*asin(-10^400)+1", `${LOW}2.14159265359 + 1843.454368756356i`);
    exact("2*asin(10^400+0.5)+1", "2*asin(10^400+0.5)+1", "4.14159265359 + 1843.454368756356i");
    exact("2*asin(10^5000)+1", "2*asin(10^5000)+1", "4.14159265359 + 23027.237224301577i");
    exact("2*asin(exp(800))+1", "2*asin(exp(800))+1", "4.14159265359 + 1601.38629436112i");
    exact("2*acos(10^400)+1", "2*acos(10^400)+1", `1 ${LOW} 1843.454368756356i`);
    exact("2*acos(-10^400)+1", "2*acos(-10^400)+1", `7.28318530718 ${LOW} 1843.454368756356i`);

    // No proof of the imaginary sign (a float that overflowed): the value or a refusal.
    orRefuse("2*asin(sqrt(10^800))+1", "2*asin(sqrt(10^800))+1", "4.14159265359 + 1843.454368756356i");
    orRefuse("2*asin(10^400/3)+1", "2*asin(10^400/3)+1", "4.14159265359 + 1841.25714417902i");
    orRefuse("2*asin(exp(800)*exp(10))+1", "2*asin(exp(800)*exp(10))+1", "4.14159265359 + 1621.38629436112i");
    orRefuse("2*asin(sqrt(10^200))+1", "2*asin(sqrt(10^200))+1", "4.14159265359 + 461.903312959929i");

    // Same family: asinh, and the exact Gaussians past float range (an imaginary part that overflowed).
    exact("asinh(10^400)", "asinh(10^400)", "921.727184378178");
    exact("asinh(-10^400)", "asinh(-10^400)", `${LOW}921.727184378178`);
    exact("2*asinh(10^400)+1", "2*asinh(10^400)+1", "1844.454368756356");
    exact("asinh(exp(800))", "asinh(exp(800))", "800.69314718056");
    exact("asin(i*10^400)", "asin(i*10^400)", "921.727184378178i");
    exact("2*asin(10^400*(1+i))+1", "2*asin(10^400*(1+i))+1", "2.570796326795 + 1844.147515936916i");
    exact("2*atanh(10^400)+1", "2*atanh(10^400)+1", "1 + 3.14159265359i");
    orRefuse("asinh(10^400/3)", "asinh(10^400/3)", "920.62857208951");

    // Off the real axis past float range: the value or a refusal, never an infinity.
    orRefuse("2*asin(10^400+i)+1", "2*asin(10^400+i)+1", "4.14159265359 + 1843.454368756356i");
    orRefuse("2*asin(10^400-i)+1", "2*asin(10^400-i)+1", "4.14159265359 − 1843.454368756356i");
    orRefuse("2*asin(-10^400+i)+1", "2*asin(-10^400+i)+1", "−2.14159265359 + 1843.454368756356i");
    orRefuse("2*asin(-10^400-i)+1", "2*asin(-10^400-i)+1", "−2.14159265359 − 1843.454368756356i");
    orRefuse("2*asin(1e400+i)+1", "2*asin(1e400+i)+1", "4.14159265359 + 1843.454368756356i");
    orRefuse("2*asin(i+10^400)+1", "2*asin(i+10^400)+1", "4.14159265359 + 1843.454368756356i");
    orRefuse("2*asin(10^400+2*i)+1", "2*asin(10^400+2*i)+1", "4.14159265359 + 1843.454368756356i");
    orRefuse("2*asin(10^400+i/2)+1", "2*asin(10^400+i/2)+1", "4.14159265359 + 1843.454368756356i");
    for (const a of ["10^309+i", "10^400+10^400*i"]) typedWire(a, `2*asin(${a})+1`, (got) => !got.includes("∞"), "no infinity");
    for (const source of ["ln(asin(10^400+i))", "sqrt(asin(10^400+i))"]) typedWire(source, source, (got) => !got.includes("∞"), "no infinity");

    // Arguments that certified before this fix and still must.
    exact("asinh(pi^1000)", "asinh(pi^1000)", "1145.42303302996");
    exact("asinh(sqrt(10^800))", "asinh(sqrt(10^800))", "921.727184378178");
    exact("asin(sqrt(10^800)*i)", "asin(sqrt(10^800)*i)", "921.727184378178i");
    exact("2*acos(1/sqrt(10^800))+1", "2*acos(1/sqrt(10^800))+1", "4.14159265359");
    exact("2*asinh(1+10^400*i)+1", "2*asinh(1+10^400*i)+1", "1844.454368756356 + 3.14159265359i");
    exact("2*asinh(-1+10^400*i)+1", "2*asinh(-1+10^400*i)+1", "−1842.454368756356 + 3.14159265359i");
    exact("asin(10^400/3*i)*3", "asin(10^400/3*i)*3", "2761.88571626853i");
    exact("asin(10^400/3*i)*3 keys", "asin(10^400/3*i)*3", "2761.88571626853i", B("mul", U("arcsin", B("mul", B("div", p10("400"), P("3")), P("i"))), P("3")));

    // The same reals arriving through a field.
    for (const [source, field, want] of [
      ["-1*asin(x)--1", "sqrt(10^800)", "−0.570796326795 − 921.727184378178i"],
      ["asin(x)", "10^400/3", "1.570796326795 + 920.62857208951i"],
    ] as const) {
      const got = isolateCircuit(() => pair(compileExpression(source, { x: compileExpression(field, {}) })));
      if (got.app !== want && got.app !== R) ctx.fail("FAIL check 332 field typed", source, field, got.app, "want", want);
      if (got.wire !== want && got.wire !== R) ctx.fail("FAIL check 332 field wire", source, field, got.wire, "want", want);
    }
  },
};

export default checkModule;
