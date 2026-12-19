import { spawnSync } from "node:child_process";
import { ballExactReport } from "../ball-report";
import { compileExpression } from "../parse";
import { reportText, type ExactReport } from "../report";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Asymptotic tails past decimal.js's exponent range, and cancellations rewritten
 * to a form the ball already certifies (check 335).
 *
 * 1 − tanh(x) = 2e^(−2x)/(1+e^(−2x)). Past |x| ≈ 1.036×10^16 the exponential
 * underflows a Decimal, and printing 0 would be wrong. The tail proof prints the
 * scientific value. Bare tanh(|x| > 100) stays refused: a 12-digit display of
 * that value would read ±1.
 *
 * Every certified text below was checked against 2,500-digit mpmath (or the
 * analytic tail, when mpmath's tanh has already rounded to ±1).
 */

function shown(report: ExactReport): string {
  return report.unverified ? `REFUSED:${report.ballReason ?? "?"}` : reportText(report).replace(/\u200b/g, "");
}

function both(source: string): { app: string; wire: string; report: ExactReport } {
  const node = compileExpression(source, {});
  const packed = packCircuit(node);
  const report = ballExactReport(node, {}, { maxNodes: 200_000 });
  const wire = ballExactReport(unpackCircuit(packed.tokens, packed.root), {}, { maxNodes: 200_000 });
  return { app: shown(report), wire: shown(wire), report };
}

const CERTIFIED: Array<[string, string]> = [
  ["1-tanh(10^20)", "1.189176209939×10^−86858896380650365530"],
  ["1-tanh(10^100)", "8.450995311577×10^−8685889638065036553022578378332101645887940116073331322289075663317292984177415494584498986768634967"],
  ["1-tanh(10^300)", "6.757635006911×10^−868588963806503655302257837833210164588794011607333132228907566331729298417741549458449898676863496637412213489532607467283358574317927813138442129325624531704254173137340659186741739317653376662327215476981028568869733353729317217027112296424697530687086871463450767124456279120609729330473219107876"],
  ["tanh(10^20)-1", "−1.189176209939×10^−86858896380650365530"],
  ["1+tanh(-10^100)", "8.450995311577×10^−8685889638065036553022578378332101645887940116073331322289075663317292984177415494584498986768634967"],
  ["1-tanh(10^6)", "2.173819558983×10^−868589"],
  ["exp(-10^20)", "7.710953929117×10^−43429448190325182766"],
  ["exp(-10^100)", "6.500382800873×10^−4342944819032518276511289189166050822943970058036665661144537831658646492088707747292249493384317484"],
  ["exp(-exp(800))", "4.435663828823×10^−118404943226982698607387880010172178787935794506867533270750883523048592715127015810197802568462095746139158863869074353863781751612597457401006202619817908655361439896560829873499092095261220633103128742284781590737753878468189226973617428530280381384870258787632164912520088042031726998413270462219048559113085687755413022422753318665980623958858"],
  ["1/cosh(10^50)", "4.409796518818×10^−43429448190325182765112891891660508229439700580367"],
  ["cosh(10^50)^(-1)", "4.409796518818×10^−43429448190325182765112891891660508229439700580367"],
  ["(cosh(10^50))^(-2)", "1.944630533738×10^−86858896380650365530225783783321016458879401160733"],
  ["1/cosh(10^17)", "3.434923773223×10^−43429448190325183"],
  ["1-tanh(exp(800))", "3.935022720466×10^−236809886453965397214775760020344357575871589013735066541501767046097185430254031620395605136924191492278317727738148707727563503225194914802012405239635817310722879793121659746998184190522441266206257484569563181475507756936378453947234857060560762769740517575264329825040176084063453996826540924438097118226171375510826044845506637331961247917715"],
  ["pi/2-atan(10^1000)", "1×10^−1000"],
  ["atan(10^1000)-pi/2", "−1×10^−1000"],
  ["ln(10^1000+1)-ln(10^1000)", "1×10^−1000"],
  ["ln(10^480+1)-ln(10^480)", "1×10^−480"],
  ["sqrt(10^1000+1)-sqrt(10^1000)", "5×10^−501"],
];

const REFUSED = [
  "tanh(10^20)",
  "tanh(10^300)",
  "tanh(-10^300)",
  "1-tanh(10^100+10^(-300)*i)",
  "1+exp(-10^20)",
];

const MPMATH = `
from mpmath import mp
mp.dps = 2500
rows = [
  ("1-tanh(10^100)", mp.mpf("8.450995311577e-8685889638065036553022578378332101645887940116073331322289075663317292984177415494584498986768634967"), 2 * mp.exp(-2 * mp.mpf("1e100")) / (1 + mp.exp(-2 * mp.mpf("1e100")))),
  ("1-tanh(10^20)", mp.mpf("1.189176209939e-86858896380650365530"), 2 * mp.exp(-2 * mp.mpf("1e20")) / (1 + mp.exp(-2 * mp.mpf("1e20")))),
  ("exp(-10^20)", mp.mpf("7.710953929117e-43429448190325182766"), mp.exp(-mp.mpf("1e20"))),
  ("1/cosh(10^50)", mp.mpf("4.409796518818e-43429448190325182765112891891660508229439700580367"), 1 / mp.cosh(mp.mpf("1e50"))),
  ("exp(-exp(800))", mp.mpf("4.435663828823e-118404943226982698607387880010172178787935794506867533270750883523048592715127015810197802568462095746139158863869074353863781751612597457401006202619817908655361439896560829873499092095261220633103128742284781590737753878468189226973617428530280381384870258787632164912520088042031726998413270462219048559113085687755413022422753318665980623958858"), mp.exp(-mp.exp(800))),
  ("pi/2-atan(10^1000)", mp.mpf("1e-1000"), mp.pi/2 - mp.atan(mp.mpf(10)**1000)),
  ("ln(10^1000+1)-ln(10^1000)", mp.mpf("1e-1000"), mp.log(mp.mpf(10)**1000 + 1) - mp.log(mp.mpf(10)**1000)),
  ("sqrt(10^1000+1)-sqrt(10^1000)", mp.mpf("5e-501"), mp.sqrt(mp.mpf(10)**1000 + 1) - mp.sqrt(mp.mpf(10)**1000)),
]
bad = 0
for name, got, truth in rows:
    rel = abs(got - truth) / abs(truth)
    if rel >= mp.mpf("1e-12"):
        print("BAD", name, mp.nstr(rel, 6))
        bad += 1
print("ok" if bad == 0 else "fail")
`;

const checkModule: CheckModule = {
  id: 335,
  weight: 8000,
  run(ctx) {
    for (const [source, want] of CERTIFIED) {
      const got = both(source);
      if (got.app !== want) ctx.fail(`FAIL 335 app ${source} got="${got.app}" want="${want}"`);
      if (got.wire !== want) ctx.fail(`FAIL 335 wire ${source} got="${got.wire}" want="${want}"`);
      if (got.app === "0" || got.app === "−0" || got.wire === "0" || got.wire === "−0") {
        ctx.fail(`FAIL 335 certified a nonzero tail as 0: ${source}`);
      }
      if (!got.report.unverified && got.report.beyondFloat && (!got.report.wide || got.report.wide.re === "0")) {
        ctx.fail(`FAIL 335 wide value missing or zero: ${source}`);
      }
    }
    for (const source of REFUSED) {
      const got = both(source);
      if (!got.app.startsWith("REFUSED:") || !got.wire.startsWith("REFUSED:")) {
        ctx.fail(`FAIL 335 expected refusal ${source} app="${got.app}" wire="${got.wire}"`);
      }
    }
    const probe = spawnSync("python3", ["-c", "import mpmath"], { encoding: "utf8" });
    if (probe.status === 0) {
      const run = spawnSync("python3", ["-c", MPMATH], { encoding: "utf8", timeout: 60_000 });
      if (run.status !== 0 || !run.stdout.includes("ok")) {
        ctx.fail(`FAIL 335 mpmath ${run.stdout} ${run.stderr}`);
      }
    }
  },
};

export default checkModule;
