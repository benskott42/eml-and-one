import { entry, type Entry } from "../../../components/calculator/entry";
import { pressUnary } from "../../../components/calculator/operands";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import { ballExactReport } from "../ball-report";
import { variableRpnFromNode } from "../export";
import { nodeFromRpn, type Node, V } from "../node";
import { compileExpression } from "../parse";
import { pressPreviewForNode } from "../presses";
import { reportText, type ExactReport } from "../report";
import { reportUnpacked } from "../packed-eval";
import { packCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Annex G on the imaginary axis past ±i, and a finite number over ln(−0).
 *
 * arsinh is on its cut there, and casinh takes the bank from the sign of the
 * real zero: casinh(+0 − 2i) = 1.3170 − iπ/2 and casinh(−0 − 2i) = −1.3170 − iπ/2.
 * Typed i is imaginary (real part +0 when promoted), so asinh(−2·i) is
 * 1.3170 − iπ/2; 1.2.2 printed −1.3170 − iπ/2 there on every route, and
 * 1.3170 + iπ/2 for asinh(−0 + 2·i). A value whose real-zero sign no route
 * followed (a field, a stack row) refuses. ln of a positive real is real, so
 * i·ln(e^(−3)) is the imaginary −3i and asinh of it is 1.7627 − iπ/2.
 *
 * A loaded word is raw gates, which do not follow those signs: asin(x) at x = 2
 * read 1.5708 − 1.3170i, where casin(2 + 0i) is 1.5708 + 1.3170i. A word that
 * reads a cut at a value it computed from a field on an axis now refuses; a cut
 * read on the field itself (sqrt(x) at x = −4) still answers.
 *
 * x/ln(−0) is x/(−∞ + iπ): 1/ln(−0) is −0 − 0i and −1/ln(−0) is +0 + 0i. The
 * div word printed 0 and −0. A finite number over an infinity with no recorded
 * direction is refused. Each row wants the Annex G value or a refusal.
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

function typed(source: string, x: string): { app: string; wire: string } {
  return routes(compileSubmission(source, x, "2", "3").node);
}

function literal(source: string): { app: string; wire: string } {
  return routes(compileExpression(source, {}));
}

const load = (x: string): Entry => entry(nodeFromRpn(["x"]), "x", "exact", {}, { x: readScalar(x, "x") });
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};

function keysUnary(op: string, x: string): { app: string; wire: string } {
  const item = unary(op, load(x));
  return routes(item.target ?? item.node);
}

function loaded(source: string, x: string): { app: string; wire: string } {
  const rpn = variableRpnFromNode(compileExpression(source, { x: V("x") }), 100_000);
  if (rpn === null) return { app: "no-word", wire: "no-word" };
  const tokens = Array.isArray(rpn) ? rpn : rpn.split("");
  const item = entry(nodeFromRpn(tokens), tokens.join(""), "exact", {}, { x: readScalar(x, "x") });
  return routes(item.target ?? item.node);
}

const checkModule: CheckModule = {
  id: 251,
  weight: 300,
  run(ctx) {
    const R = "refused";
    const rows: Array<[string, { app: string; wire: string }, string | readonly string[]]> = [
      ["literal asinh(-2*i)", literal("asinh(-2*i)"), ["1.316957896925 − 1.570796326795i", R]],
      ["literal asinh(-i*5)", literal("asinh(-i*5)"), ["2.292431669561 − 1.570796326795i", R]],
      ["literal asinh(-(2*i))", literal("asinh(-(2*i))"), ["1.316957896925 − 1.570796326795i", R]],
      ["literal asinh((1-1)-2*i)", literal("asinh((1-1)-2*i)"), ["1.316957896925 − 1.570796326795i", R]],
      ["literal asinh(-i*sqrt(5))", literal("asinh(-i*sqrt(5))"), ["1.443635475179 − 1.570796326795i", R]],
      ["literal asinh(2*i)", literal("asinh(2*i)"), ["1.316957896925 + 1.570796326795i", R]],
      // A cancellation's float read 0.25·i as past i, and atan was moved by π.
      ["literal atan(noise 0.25i)", literal("atan(i*((pi*10^17+0.25)-10^17*pi))"), ["0.255412811883i", R]],
      ["literal atan(noise 2.5i)", literal("atan(i*((pi*10^17+2.5)-10^17*pi))"), ["1.570796326795 + 0.423648930194i", R]],
      ["literal atan(-noise 2.5i)", literal("atan(-i*((pi*10^17+2.5)-10^17*pi))"), ["1.570796326795 − 0.423648930194i", R]],
      ["literal atan(-0 - noise)", literal("atan(-0+i*(10^17*pi-(pi*10^17+0.25)))"), ["−0.255412811883i", R]],
      // −acosh of a real in [−1, 1) is −0 − yi, whose float may be NaN.
      ["literal asinh(-acosh(-0.5))", literal("asinh(-acosh(-0.5))"), ["−1.369818670222 − 1.570796326795i", R]],
      ["literal asinh(-acosh(cos(2)))", literal("asinh(-acosh(cos(2)))"), ["−1.316957896925 − 1.570796326795i", R]],
      ["literal asinh(-0-2*i)", literal("asinh(-0-2*i)"), ["−1.316957896925 − 1.570796326795i", R]],
      ["literal asinh(-(0+2*i))", literal("asinh(-(0+2*i))"), ["−1.316957896925 − 1.570796326795i", R]],
      ["literal asinh(-0+2*i)", literal("asinh(-0+2*i)"), ["−1.316957896925 + 1.570796326795i", R]],
      ["literal asinh(-(0-2*i))", literal("asinh(-(0-2*i))"), ["−1.316957896925 + 1.570796326795i", R]],
      ["literal asinh(-i-i*exp(-50))", literal("asinh(-i-i*exp(-50))"), ["1.964051856731×10^−11 − 1.570796326795i", R]],
      ["literal asinh(acos(3))", literal("asinh(acos(3))"), ["1.167638751208 − 1.570796326795i", R]],
      ["literal asinh(-acos(3))", literal("asinh(-acos(3))"), ["−1.167638751208 + 1.570796326795i", R]],
      ["literal asinh(-acosh(-0.5+0*i))", literal("asinh(-acosh(-0.5+0*i))"), ["−1.369818670222 − 1.570796326795i", R]],
      ["typed asinh(-x) at acosh(-0.5)", typed("asinh(-x)", "acosh(-0.5)"), ["−1.369818670222 − 1.570796326795i", R]],
      ["typed asinh(x) at -acosh(-0.5)", typed("asinh(x)", "-acosh(-0.5)"), ["−1.369818670222 − 1.570796326795i", R]],
      // i^2 is the square i·i, a real −1.
      ["literal sqrt(i^2*3)", literal("sqrt(i^2*3)"), "1.732050807569i"],
      ["literal ln(i^2*3)", literal("ln(i^2*3)"), "1.098612288668 + 3.14159265359i"],
      ["literal i*asin(real just past 1)+1", literal("i*asin(i*(-i)*(1+exp(-50)))+1"), ["0.99999999998 + 1.570796326795i"]],
      ["literal i*acos(real just past 1)+1", literal("i*acos((1+exp(-50))*(1+0*i))+1"), ["1.00000000002"]],
      ["literal asinh(-4*i/2)+1", literal("asinh(-4*i/2)+1"), ["2.316957896925 − 1.570796326795i", R]],
      // Wrong bank until the sign was followed through an exact cancellation, a −0 type with no float, or a square.
      ["literal sqrt(-((1-i)*(1+i)))", literal("sqrt(-((1-i)*(1+i)))"), ["−1.414213562373i", "(0 to 477 digits) − 1.414213562373i", R]],
      ["literal ln(-((2+i)*(2-i)))", literal("ln(-((2+i)*(2-i)))"), ["1.609437912434 − 3.14159265359i", R]],
      ["literal sqrt(-acos(3)*i)", literal("sqrt(-acos(3)*i)"), ["−1.3276848926i", R]],
      ["typed sqrt(x^2) at -0+2*i", typed("sqrt(x^2)", "-0+2*i"), ["−2i", R]],
      ["literal asinh((1-i)*(1-i))", literal("asinh((1-i)*(1-i))"), "1.316957896925 − 1.570796326795i"],
      ["literal asinh((-1+2*i)+1)", literal("asinh((-1+2*i)+1)"), "1.316957896925 + 1.570796326795i"],
      ["typed asin(x)+1 just past 1 with -0i", typed("asin(x)+1", "(pi+10^(-30))/pi-0*i"), ["2.570796326795 − 7.978845608029×10^−16i", R]],
      ["typed atan(-x) at a cancelled imaginary field", typed("atan(-x)", "i*((exp(40)+3)-(exp(40)+0.5))"), ["1.570796326795 − 0.423648930194i", R]],
      ["typed asinh(-x) at (acosh(-0.5)+2)-2", typed("asinh(-x)", "(acosh(-0.5)+2)-2"), ["−1.369818670222 − 1.570796326795i", R]],
      ["literal asinh(-acosh(-sqrt(2)/2))", literal("asinh(-acosh(-sqrt(2)/2))"), ["−1.501775795024 − 1.570796326795i", R]],
      ["loaded atan(x) at -2*i", loaded("atan(x)", "-2*i"), ["1.570796326795 − 0.549306144334i", R]],
      ["loaded atan(2*x) at -2*i", loaded("atan(2*x)", "-2*i"), ["1.570796326795 − 0.255412811883i", R]],
      ["loaded atan(x) at -0+2*i", loaded("atan(x)", "-0+2*i"), ["−1.570796326795 + 0.549306144334i", R]],
      ["loaded atan(x) at 2*i", loaded("atan(x)", "2*i"), "1.570796326795 + 0.549306144334i"],
      ["loaded atanh(x*1) at 2", loaded("atanh(x*1)", "2"), ["0.549306144334 + 1.570796326795i", R]],
      ["literal asinh(cancelled 1.0005)+1", literal("asinh(-i*((pi*10^17+1.0005)-10^17*pi))+1"), ["1.031621459134 − 1.570796326795i", R]],
      ["literal asinh(cancelled -i)+1", literal("asinh(-i+i*((pi-exp(-50))-pi))+1"), ["1.00000000002 − 1.570796326795i", R]],
      ["literal asinh(-i-i*exp(-50))+1", literal("asinh(-i-i*exp(-50))+1"), ["1.00000000002 − 1.570796326795i", R]],
      ["literal asinh(-i-i*exp(-50))-1", literal("asinh(-i-i*exp(-50))-1"), ["−0.99999999998 − 1.570796326795i", R]],
      ["literal asinh(i*ln(exp(-3)))", literal("asinh(i*ln(exp(-3)))"), ["1.762747174039 − 1.570796326795i", R]],
      ["typed asinh(x*i) at x=-3", typed("asinh(x*i)", "-3"), ["1.762747174039 − 1.570796326795i", R]],
      ["typed asinh(x) at x=-5*i", typed("asinh(x)", "-5*i"), ["2.292431669561 − 1.570796326795i", R]],
      ["typed asinh(x) at x=-0-5*i", typed("asinh(x)", "-0-5*i"), ["−2.292431669561 − 1.570796326795i", R]],
      ["keys asinh(x) at x=-5*i", keysUnary("arsinh", "-5*i"), ["2.292431669561 − 1.570796326795i", R]],
      ["keys asinh(x) at x=-0-5*i", keysUnary("arsinh", "-0-5*i"), ["−2.292431669561 − 1.570796326795i", R]],
      ["loaded asinh(x) at x=-5*i", loaded("asinh(x)", "-5*i"), ["2.292431669561 − 1.570796326795i", R]],
      ["loaded asinh(x) at x=-0-5*i", loaded("asinh(x)", "-0-5*i"), ["−2.292431669561 − 1.570796326795i", R]],
      ["loaded asinh(x*i) at x=-3", loaded("asinh(x*i)", "-3"), ["1.762747174039 − 1.570796326795i", R]],
      ["loaded asin(x) at x=2", loaded("asin(x)", "2"), ["1.570796326795 + 1.316957896925i", R]],
      ["loaded asin(x) at x=2-0*i", loaded("asin(x)", "2-0*i"), ["1.570796326795 − 1.316957896925i", R]],
      // A real field: 1 − x is −2 − 0i under Annex G, so atanh(3) is 0.3466 + iπ/2.
      ["loaded atanh(x) at x=3", loaded("atanh(x)", "3"), ["0.34657359028 + 1.570796326795i", R]],
      // A negative real typed with Im −0 is on the lower bank of ln, sqrt and powers.
      ["typed sqrt(-3-0*i)", typed("sqrt(-3-0*i)", "1"), ["−1.732050807569i", R]],
      ["typed ln(-3-0*i)", typed("ln(-3-0*i)", "1"), ["1.098612288668 − 3.14159265359i", R]],
      ["typed (-4-0*i)^0.5", typed("(-4-0*i)^0.5", "1"), ["−2i", R]],
      ["typed sqrt(x) at x=-3-0*i", typed("sqrt(x)", "-3-0*i"), ["−1.732050807569i", R]],
      ["loaded sqrt(x) at x=-3-0*i", loaded("sqrt(x)", "-3-0*i"), ["−1.732050807569i", R]],
      ["loaded ln(2*x) at x=-3-0*i", loaded("ln(2*x)", "-3-0*i"), ["1.791759469228 − 3.14159265359i", R]],
      ["typed (-4-0*i)^2", typed("(-4-0*i)^2", "1"), "16"],
      ["typed sqrt(4-0*i)", typed("sqrt(4-0*i)", "1"), "2"],
      ["typed sqrt(-3)", typed("sqrt(-3)", "1"), "1.732050807569i"],
      // Off the axis and off the cut: unchanged.
      ["literal asinh(-3*i+exp(-50))", literal("asinh(-3*i+exp(-50))"), "1.762747174039 − 1.570796326795i"],
      ["literal asinh(i/2)", literal("asinh(i/2)"), "0.523598775598i"],
      ["typed asin(x) at x=2", typed("asin(x)", "2"), "1.570796326795 + 1.316957896925i"],
      // A cut read on the field itself still answers.
      ["loaded sqrt(x) at x=-4", loaded("sqrt(x)", "-4"), "2i"],
      ["loaded ln(x) at x=-1", loaded("ln(x)", "-1"), "3.14159265359i"],
      ["loaded x+1 at x=2", loaded("x+1", "2"), "3"],
      // x/ln(−0) = x/(−∞ + iπ).
      ["literal 1/ln(-0)", literal("1/ln(-0)"), ["−0", R]],
      ["literal -1/ln(-0)", literal("-1/ln(-0)"), ["0", R]],
      ["literal exp(-300)/ln(-0)", literal("exp(-300)/ln(-0)"), ["−0", R]],
      ["literal 2/ln(-0)", literal("2/ln(-0)"), ["−0", R]],
      ["literal 1/ln(0)", literal("1/ln(0)"), "−0"],
      ["literal 2/(1/0)", literal("2/(1/0)"), "0"],
      ["literal 1/exp(1000)", literal("1/exp(1000)"), "5.075958897549×10^−435"],
      // Review rows: scaled ln(−0), pow call form, atan on the imaginary axis, a real
      // part not proven 0, and x·x with an unfollowed zero sign.
      ["literal 1/(2*ln(-0))", literal("1/(2*ln(-0))"), ["−0", R]],
      ["literal 1/(ln(-0)/2)", literal("1/(ln(-0)/2)"), ["−0", R]],
      ["literal 1/(2*ln(0))", literal("1/(2*ln(0))"), "−0"],
      ["literal 1/(-inf)", literal("1/(-inf)"), "−0"],
      ["literal pow(-4-0*i,0.5)", literal("pow(-4-0*i,0.5)"), ["−2i", R]],
      ["literal atan(2*i)", literal("atan(2*i)"), ["1.570796326795 + 0.549306144334i", R]],
      ["literal atan(-2*i)", literal("atan(-2*i)"), ["1.570796326795 − 0.549306144334i", R]],
      ["literal atan(-0-2*i)", literal("atan(-0-2*i)"), ["−1.570796326795 − 0.549306144334i", R]],
      ["typed atan(x) at x=-2*i", typed("atan(x)", "-2*i"), ["1.570796326795 − 0.549306144334i", R]],
      ["literal atan(i/2)", literal("atan(i/2)"), "0.549306144334i"],
      ["literal asinh((-0-3*i)/1)", literal("asinh((-0-3*i)/1)"), ["−1.762747174039 − 1.570796326795i", R]],
      ["literal asinh(acos(2)*(-3))", literal("asinh(acos(2)*(-3))"), ["−2.050668869444 + 1.570796326795i", R]],
      ["literal asinh(2*i/(-1))", literal("asinh(2*i/(-1))"), ["1.316957896925 − 1.570796326795i", R]],
      ["typed ln(x*x) at x=-0+3*i", typed("ln(x*x)", "-0+3*i"), ["2.197224577336 − 3.14159265359i", R]],
      // A loaded quotient over ln(0) = −∞: the word printed 0 for −0.
      ["loaded 1/ln(x) at x=0", loaded("1/ln(x)", "0"), ["−0", R]],
      ["loaded ln(x) at x=0", loaded("ln(x)", "0"), "−∞"],
      ["loaded -x at x=0", loaded("-x", "0"), "−0"],
      ["loaded x*0 at x=-2", loaded("x*0", "-2"), "−0"],
      // On the bank of the followed zero with no cut to read, so these answer, sums included.
      ["literal asinh(-4*i/2)", literal("asinh(-4*i/2)"), "1.316957896925 − 1.570796326795i"],
      ["literal i*asinh(-4*i/2)+1", literal("i*asinh(-4*i/2)+1"), "2.570796326795 + 1.316957896925i"],
      ["literal asinh(-3*i/2)+1", literal("asinh(-3*i/2)+1"), "1.962423650119 − 1.570796326795i"],
      ["literal asinh(1/(0.5*i))-1", literal("asinh(1/(0.5*i))-1"), "0.316957896925 − 1.570796326795i"],
      ["literal asinh(-(0+4*i)/2)+1", literal("asinh(-(0+4*i)/2)+1"), "−0.316957896925 − 1.570796326795i"],
      ["literal asinh(-i*pi)+1", literal("asinh(-i*pi)+1"), "2.811526272461 − 1.570796326795i"],
      ["literal asinh(acos(3))+1", literal("asinh(acos(3))+1"), "2.167638751208 − 1.570796326795i"],
      ["literal asinh(-i*1.0005)+1", literal("asinh(-i*1.0005)+1"), "1.031621459134 − 1.570796326795i"],
      ["literal asinh(-i*(1-exp(-50)))+1", literal("asinh(-i*(1-exp(-50)))+1"), "1 − 1.570796326775i"],
      ["literal asinh(-0-i*(1+exp(-50)))+1", literal("asinh(-0-i*(1+exp(-50)))+1"), "0.99999999998 − 1.570796326795i"],
      ["literal atan(-4*i/2)+1", literal("atan(-4*i/2)+1"), "2.570796326795 − 0.549306144334i"],
      ["literal atan(-(0+i)/2)+1", literal("atan(-(0+i)/2)+1"), "1 − 0.549306144334i"],
      ["typed atan(-x) at acosh(-0.5)", typed("atan(-x)", "acosh(-0.5)"), "−1.570796326795 − 0.51969532541i"],
      ["typed sqrt(-3-0*i)+1", typed("sqrt(-3-0*i)+1", "1"), "1 − 1.732050807569i"],
      ["typed i*ln(-3-0*i)+1", typed("i*ln(-3-0*i)+1", "1"), "4.14159265359 + 1.098612288668i"],
      ["typed (-4-0*i)^0.5+1", typed("(-4-0*i)^0.5+1", "1"), "1 − 2i"],
      // A later cut on a bank-built result is read only certified off it.
      ["literal sqrt(sqrt(-2-0*i)^2)+1", literal("sqrt(sqrt(-2-0*i)^2)+1"), ["1 − 1.414213562373i", R]],
      ["literal ln(sqrt(-4-0*i)^2)", literal("ln(sqrt(-4-0*i)^2)"), ["1.38629436112 − 3.14159265359i", R]],
      ["literal (sqrt(-1-0*i)^2)^0.5", literal("(sqrt(-1-0*i)^2)^0.5"), ["−i", R]],
      ["literal sqrt(exp(ln(-3-0*i)))", literal("sqrt(exp(ln(-3-0*i)))"), ["−1.732050807569i", R]],
      ["typed sqrt(x^2) at sqrt(-3-0*i)", typed("sqrt(x^2)", "sqrt(-3-0*i)"), ["−1.732050807569i", R]],
      ["literal ln(-1-0*i)", literal("ln(-1-0*i)"), "−3.14159265359i"],
      ["typed ln(x) at x=-3-0*i", typed("ln(x)", "-3-0*i"), "1.098612288668 − 3.14159265359i"],
      ["literal asinh(-2*i)+asinh(2*i)", literal("asinh(-2*i)+asinh(2*i)"), "2.63391579385"],
      // A float past its range says nothing about the parts: these were the other bank.
      ["literal asinh(-i*exp(800))+1", literal("asinh(-i*exp(800))+1"), "801.69314718056 − 1.570796326795i"],
      ["literal atan(-i*exp(800))+1", literal("atan(-i*exp(800))+1"), "2.570796326795 − 3.667874584178×10^−348i"],
      ["typed asinh(x*i)+1 at -exp(800)", typed("asinh(x*i)+1", "-exp(800)"), "801.69314718056 − 1.570796326795i"],
      ["literal asinh(i^3*exp(800))+1", literal("asinh(i^3*exp(800))+1"), R],
    ];
    // A zero sign held only in a parser stamp is not in the word, so no word is offered.
    // A keys result refused for an unknown zero sign is not offered either: loaded
    // fresh, asinh(−(0 + 2i)) read +1.3170 − iπ/2.
    const keyed = keysUnary("arsinh", "-(0+2*i)");
    // −(0 + 2i) is −0 − 2i, and the key press follows that sign.
    if (keyed.app !== "−1.316957896925 − 1.570796326795i") ctx.fail("FAIL check 251 keys asinh(-(0+2*i))", keyed.app);
    const keyItem = unary("arsinh", load("-(0+2*i)"));
    if (pressPreviewForNode(keyItem.node)?.copyable) ctx.fail("FAIL check 251 copyable keys asinh(-(0+2*i))");
    for (const [source, copyable] of [["sqrt(-3-0*i)", false], ["ln(-3-0*i)", false], ["asinh(-2*i)", false], ["asinh(-(0+2*i))", false], ["1/ln(-0)", false], ["sqrt(-3)", true], ["asinh(2)", true]] as const) {
      const preview = pressPreviewForNode(compileExpression(source, {}));
      if ((preview?.copyable ?? false) !== copyable) ctx.fail("FAIL check 251 copyable", source, preview?.copyable, "want", copyable);
    }
    for (const [label, got, want] of rows) {
      const ok = (value: string) => (typeof want === "string" ? value === want : want.includes(value));
      if (!ok(got.app)) ctx.fail("FAIL check 251", label, "app", got.app, "want", String(want));
      if (!ok(got.wire)) ctx.fail("FAIL check 251", label, "wire", got.wire, "want", String(want));
    }
  },
};

export default checkModule;
