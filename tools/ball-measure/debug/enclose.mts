import { engineEnclose } from "../../../lib/eml/ball-engine";
import { compileExpression } from "../../../lib/eml/parse";
import { factsOf } from "../../../lib/eml/facts";
const s = process.argv[2];
const node = compileExpression(s, {});
for (const P of [120, 240]) {
  const e = engineEnclose(node, {}, P);
  if (!e.ok) { console.log(P, e.reason); continue; }
  for (const b of e.balls) console.log(P, "re", b.re.exact, b.re.v.toSignificantDigits(30).toString(), b.re.r.toString(), "im", b.im.exact, b.im.v.toSignificantDigits(30).toString(), b.im.r.toString());
}
