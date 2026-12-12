import { exactReport, formatExact } from "../exact";
import { ballConfirmsValue } from "../exact-ball";
import { compileExpression } from "../parse";
import { packCircuit, unpackCircuit } from "../wire";
import type { CheckModule } from "./_types";

/**
 * Step 2: rigorous ball enclosure improvements (exact unit-circle ln, Comp.key
 * symmetry, atan2Fast, Step 1 exact facts, wire invariance, absorbed-term rescue,
 * and vanished second-order refusal).
 */
const checkModule: CheckModule = {
  id: 100,
  weight: 600,
  run(ctx) {
    // Ball directly confirms basic constants, ln(-1), cos(1), and large hypot cases
    // both in-process and after a packCircuit/unpackCircuit wire round-trip.
    const ballOk = [
      "0",
      "1",
      "-1",
      "2",
      "1/2",
      "i",
      "pi",
      "ln(-1)",
      "sin(1)",
      "cos(1)",
      "4*i+0.5*i",
      "(i*(1+10^(-110))-i)*i+i*1/2",
      "hypot(10^160, -1)",
      "hypot(10^400, 10^400)",
    ];
    for (const src of ballOk) {
      const node = compileExpression(src, {});
      const packed = packCircuit(node);
      const wireNode = unpackCircuit(packed.tokens, packed.root);
      for (const [label, target] of [
        ["direct", node],
        ["wire", wireNode],
      ] as const) {
        const rep = exactReport(target, {}, { maxNodes: 800_000 });
        if (rep.unverified || !rep.value.re.isFinite() || !rep.value.im.isFinite()) {
          ctx.fail(`FAIL ball-ok ${label} ${src} not certified finite`);
          continue;
        }
        const prec = Math.min(600, Math.max(120, rep.digits ?? 120) + 60);
        if (!ballConfirmsValue(target, {}, rep.value, prec, 24, { maxNodes: 800_000 })) {
          ctx.fail(`FAIL ball-ok ${label} ${src} ball did not confirm ${formatExact(rep.value)}`);
        }
      }
    }

    // Over-refused absorbed-term expressions rescued by the ball enclosure (direct & wire),
    // previously known-wrong cases now computed and certified accurately, plus sin(2/exp(200)).
    const certifiedRows: [string, string][] = [
      ["10^(-500) + 10^400", "1×10^400"],
      ["avg(10^(-400), 10^400)", "5×10^399"],
      ["hypot(exp(700), 10^350)", "1×10^350"],
      ["arsinh(exp(-1000) + 2)", "1.443635475179"],
      ["hypot(10^160, -1)", "1×10^160"],
      ["hypot(10^400, 10^400)", "1.414213562373×10^400"],
      ["hypot(10^(-400), 10^400)", "1×10^400"],
      ["arctan(exp(-800)) - pi/2", "−1.570796326795"],
      ["cosh(0.7 - 10^(-400))", "1.255169005631"],
      ["(exp(-300) + 10^(-20) + 10^(-400)) - exp(-300)", "1×10^−20"],
      ["(exp(800)+1)-exp(800)", "1"],
      ["tanh(10^(-122)*i) - 10^(-122)*i", "3.333333333333×10^−367i"],
      ["ln(tanh(10^(-236) + 10^(-236)*i))", "−543.063508356315 + 0.785398163397i"],
      ["sin(2/exp(200))", "2.767793053473×10^−87"],
    ];
    for (const [src, want] of certifiedRows) {
      const node = compileExpression(src, {});
      const packed = packCircuit(node);
      const wireNode = unpackCircuit(packed.tokens, packed.root);
      for (const [label, target] of [
        ["direct", node],
        ["wire", wireNode],
      ] as const) {
        const rep = exactReport(target, {}, { maxNodes: 800_000 });
        const got = formatExact(rep.value);
        if (rep.unverified || got !== want) {
          ctx.fail(`FAIL ball-rescue ${label} ${src} got=${rep.unverified ? "unverified" : got} want=${want}`);
        }
      }
    }

    // Vanished second-order cancellation must be refused rather than certified as 0,
    // and ballConfirmsValue must reject all known-wrong second-order expressions.
    const mustRefuse = [
      "exp(10^(-237)) - 1 - 10^(-237)",
      "sqrt(1 + 10^(-250)) - 1 - 10^(-250)/2",
      "exp(3*10^(-238)) - 1 - 3*10^(-238)",
      "sqrt(1 + 1.5*10^(-239)) - 1 - 1.5*10^(-239)/2",
      "(arctan(-3*10^(-122)*i) + 3*10^(-122)*i)*10^100",
      "(exp(1200)+1)-exp(1200)",
    ];
    for (const src of mustRefuse) {
      const node = compileExpression(src, {});
      const rep = exactReport(node, {}, { maxNodes: 800_000 });
      if (!rep.unverified) {
        ctx.fail(`FAIL must-refuse ${src} certified as ${formatExact(rep.value)}`);
      }
    }

    // ln(exp(x))−x is 0. 7·10^(−120) is an exact decimal, so this is that identity.
    const identities = ["ln(exp(7*10^(-120))) - 7*10^(-120)"];
    for (const src of identities) {
      const rep = exactReport(compileExpression(src, {}), {}, { maxNodes: 800_000 });
      const got = formatExact(rep.value);
      if (rep.unverified || got !== "0") ctx.fail(`FAIL identity ${src} got=${rep.unverified ? "unverified" : got} want=0`);
    }

    const ballMustReject = [
      "sqrt(1 + 10^(-250)) - 1 - 10^(-250)/2",
      "(arctan(-3*10^(-122)*i) + 3*10^(-122)*i)*10^100",
      "(exp(1200)+1)-exp(1200)",
    ];
    for (const src of ballMustReject) {
      const node = compileExpression(src, {});
      const rep = exactReport(node, {}, { maxNodes: 800_000 });
      if (rep.value.re.isFinite() && rep.value.im.isFinite()) {
        const prec = Math.min(600, Math.max(120, rep.digits ?? 120) + 60);
        if (ballConfirmsValue(node, {}, rep.value, prec, 24, { maxNodes: 800_000 })) {
          ctx.fail(`FAIL ball-reject ${src} falsely confirmed ${formatExact(rep.value)}`);
        }
      }
    }
  },
};

export default checkModule;
