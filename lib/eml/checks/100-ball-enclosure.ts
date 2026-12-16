import { engineEnclose } from "../ball-engine";
import { ballExactReport } from "../ball-report";
import { compileExpression } from "../parse";
import { reportText } from "../report";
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
        const rep = ballExactReport(target, {}, { maxNodes: 800_000 });
        if (rep.unverified || !rep.value.re.isFinite() || !rep.value.im.isFinite()) {
          ctx.fail(`FAIL ball-ok ${label} ${src} not certified finite`);
          continue;
        }
        const prec = Math.min(480, Math.max(120, rep.digits ?? 120));
        const enc = engineEnclose(target, {}, prec, { maxNodes: 800_000 });
        if (!enc.ok || enc.balls.length === 0) {
          ctx.fail(`FAIL ball-ok ${label} ${src} engineEnclose failed: ${enc.ok ? "empty" : enc.reason}`);
          continue;
        }
        const ok = enc.balls.every((b) => {
          const tolRe = b.re.r.add(rep.value.re.abs().mul("1e-35")).add("1e-35");
          const tolIm = b.im.r.add(rep.value.im.abs().mul("1e-35")).add("1e-35");
          return b.re.v.sub(rep.value.re).abs().lte(tolRe) && b.im.v.sub(rep.value.im).abs().lte(tolIm);
        });
        if (!ok) {
          ctx.fail(`FAIL ball-ok ${label} ${src} ball did not contain ${reportText(rep)}`);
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
        const rep = ballExactReport(target, {}, { maxNodes: 800_000 });
        const got = reportText(rep);
        if (rep.unverified || got !== want) {
          ctx.fail(`FAIL ball-rescue ${label} ${src} got=${rep.unverified ? "unverified" : got} want=${want}`);
        }
      }
    }

    // Second- and third-order cancellations resolved accurately by the ball engine
    // (never falsely certified as 0).
    const smallOrderRows: [string, string][] = [
      ["exp(10^(-237)) - 1 - 10^(-237)", "5×10^−475"],
      ["sqrt(1 + 10^(-250)) - 1 - 10^(-250)/2", "−1.25×10^−501"],
      ["exp(3*10^(-238)) - 1 - 3*10^(-238)", "4.5×10^−476"],
      ["sqrt(1 + 1.5*10^(-239)) - 1 - 1.5*10^(-239)/2", "−2.8125×10^−479"],
      ["(arctan(-3*10^(-122)*i) + 3*10^(-122)*i)*10^100", "−9×10^−266i"],
    ];
    for (const [src, want] of smallOrderRows) {
      const node = compileExpression(src, {});
      const rep = ballExactReport(node, {}, { maxNodes: 800_000 });
      const got = rep.unverified ? "unverified" : reportText(rep);
      if (got !== want) {
        ctx.fail(`FAIL small-order ${src} got=${got} want=${want}`);
      }
    }

    // ln(exp(x))−x is 0. 7·10^(−120) is an exact decimal, so this is that identity.
    const identities = ["ln(exp(7*10^(-120))) - 7*10^(-120)"];
    for (const src of identities) {
      const rep = ballExactReport(compileExpression(src, {}), {}, { maxNodes: 800_000 });
      const got = reportText(rep);
      if (rep.unverified || got !== "0") ctx.fail(`FAIL identity ${src} got=${rep.unverified ? "unverified" : got} want=0`);
    }

    const ballMustRejectZero = [
      "sqrt(1 + 10^(-250)) - 1 - 10^(-250)/2",
      "(arctan(-3*10^(-122)*i) + 3*10^(-122)*i)*10^100",
    ];
    for (const src of ballMustRejectZero) {
      const node = compileExpression(src, {});
      const rep = ballExactReport(node, {}, { maxNodes: 800_000 });
      if (!rep.unverified && reportText(rep) === "0") {
        ctx.fail(`FAIL ball-reject ${src} falsely certified 0`);
      }
      const enc = engineEnclose(node, {}, 480, { maxNodes: 800_000 });
      if (enc.ok && enc.balls.every((b) => b.re.v.abs().lte(b.re.r) && b.im.v.abs().lte(b.im.r) && b.re.r.isZero() && b.im.r.isZero())) {
        ctx.fail(`FAIL ball-reject ${src} enclosure collapsed to exact 0`);
      }
    }
  },
};

export default checkModule;
