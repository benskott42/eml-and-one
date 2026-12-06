import { entry, type Entry } from "../../../components/calculator/entry";
import { screenReading, type ExactEngine } from "../../../components/calculator/exactEngine";
import { pressBinary, pressUnary } from "../../../components/calculator/operands";
import { shareTarget } from "../../../components/calculator/shareUrl";
import { readScalar } from "../../../components/keyTables";
import { compileSubmission } from "../../../components/submitTurn";
import * as ball from "../ball-report";
import { isolateCircuit, nodeFromRpn, type Node } from "../node";
import { exactPayload } from "../report";
import type { CheckModule } from "./_types";

/**
 * A key result's link was built from the symbolic circuit, not the one the screen read:
 * at x = 0, keys ± then 1/x on a loaded x showed −∞ and the link opened to ∞. Presses
 * also drop what the builders noted, so a refused row could open to a value. A link is
 * now copied only when what it rebuilds reads as the screen does.
 */
const engine: ExactEngine = { ballExactReport: ball.ballExactReport, exactPayload };
const read = (node: Node) => screenReading(engine, node, "exact");

const load = (x: string): Entry => entry(nodeFromRpn(["x"]), "x", "exact", {}, { x: readScalar(x, "x") });
const unary = (name: string, a: Entry): Entry => {
  const p = pressUnary(name, a);
  return entry(p.node, name, "exact", a.bound, a.boundNodes, a.skipAgreement, p.target);
};
const binary = (name: string, a: Entry, b: Entry): Entry => {
  const p = pressBinary(name, a, b);
  return entry(p.node, name, "exact", p.bound, p.boundNodes, p.skipAgreement, p.target);
};

/** The screen's reading of `item`, and the reading its link opens to (null when no link). */
function linked(item: Entry, x: string): { screen: string; link: string | null } {
  const screen = read(item.target ?? item.node);
  const target = shareTarget(item, { x, y: "2", z: "3" }, read);
  if (!target) return { screen, link: null };
  if (target.expr !== undefined) return { screen, link: read(compileSubmission(target.expr, target.xText, target.yText, target.zText).node) };
  return { screen, link: read(isolateCircuit(() => nodeFromRpn((target.prog ?? "").split("")))) };
}

const checkModule: CheckModule = {
  id: 221,
  weight: 4000,
  run(ctx) {
    const same = (label: string, item: Entry, x: string, want?: string) => {
      const got = linked(item, x);
      if (got.link !== null && got.link !== got.screen) ctx.fail("FAIL check 221", label, "screen", got.screen, "link", got.link);
      if (want !== undefined && got.screen !== want) ctx.fail("FAIL check 221 screen", label, got.screen, "want", want);
      return got;
    };

    for (const [keys, want] of [[["minus", "inv"], "−∞"], [["minus", "inv", "exp"], "0"]] as const) {
      const item = keys.reduce((a, key) => unary(key, a), load("0"));
      const got = same(`x=0 ${keys.join(",")}`, item, "0", want);
      if (got.link === null) ctx.fail("FAIL check 221 no link", keys.join(","));
    }
    const zero = entry(readScalar("0", "x"), "0", "exact");
    same("x=-i 0 x × ln", unary("ln", binary("mul", zero, load("-i"))), "-i", "unverified");
    same("x=ln(0) sqrt sqr", unary("sqr", unary("sqrt", load("ln(0)"))), "ln(0)");
    // An ordinary key result still gets a link.
    if (same("x=2 exp", unary("exp", load("2")), "2").link === null) ctx.fail("FAIL check 221 no link", "exp");
  },
};

export default checkModule;
