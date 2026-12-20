// The circuit a stack key builds from its operands. Kept outside the component so checks press the same keys.
import { type C } from "@/lib/eml/complex";
import { applyBinaryNode, applyUnaryNode } from "@/lib/eml/library";
import { isExactUnsure, isUnverified } from "@/lib/eml/facts";
import { E, type Node, input as inputNode, isolateCircuit, substituteFields } from "@/lib/eml/node";
import { guardKey, keyArgument, keyBase, keyDivNumerator, keyTwin, keyZeroUnconfirmed, refusedKey, twinnedRow } from "@/lib/eml/parse";
import { type Entry } from "@/components/calculator/entry";

function usedVars(root: Node): Set<string> {
  const vars = new Set<string>();
  const seen = new Set<Node>();
  const stack: Node[] = [root];
  while (stack.length) {
    const n = stack.pop();
    if (!n || seen.has(n)) continue;
    seen.add(n);
    if (n.type === "var") vars.add(n.name);
    else if (n.type === "eml") {
      if (n.a) stack.push(n.a);
      if (n.b) stack.push(n.b);
    }
  }
  return vars;
}

function sameC(a: C | undefined, b: C | undefined): boolean {
  if (!a || !b) return a === b;
  return Object.is(a.re, b.re) && Object.is(a.im, b.im);
}

/**
 * Combine two stack operands without clobbering variable bindings or losing exact
 * variable circuits (`boundNodes`). When both operands refer to the same variable
 * with different bindings, each operand substitutes its own binding so both stay true.
 */
export function mergeOperands(x: Entry, y: Entry): {
  xNode: Node;
  yNode: Node;
  bound?: Record<string, C>;
  boundNodes?: Record<string, Node>;
  skipAgreement: boolean;
} {
  const xVars = usedVars(x.node);
  const yVars = usedVars(y.node);
  const bound: Record<string, C> = {};
  const boundNodes: Record<string, Node> = {};
  const subX: Record<string, Node> = {};
  const subY: Record<string, Node> = {};
  let skipAgreement = Boolean(x.skipAgreement || y.skipAgreement);

  const names = new Set<string>([
    ...xVars,
    ...yVars,
    ...Object.keys(x.bound ?? {}),
    ...Object.keys(y.bound ?? {}),
    ...Object.keys(x.boundNodes ?? {}),
    ...Object.keys(y.boundNodes ?? {}),
  ]);

  for (const name of names) {
    const xUses = xVars.has(name);
    const yUses = yVars.has(name);
    const xb = x.bound?.[name];
    const yb = y.bound?.[name];
    const xn = x.boundNodes?.[name];
    const yn = y.boundNodes?.[name];
    const differs = (xb && yb && !sameC(xb, yb)) || (xn && yn && xn !== yn);

    if (xUses && yUses) {
      if (differs) {
        if (xn) subX[name] = xn;
        else if (xb) subX[name] = inputNode(xb, name);
        if (yn) subY[name] = yn;
        else if (yb) subY[name] = inputNode(yb, name);
        skipAgreement = true;
      } else {
        if (xb ?? yb) bound[name] = (xb ?? yb) as C;
        if (xn ?? yn) boundNodes[name] = (xn ?? yn) as Node;
      }
    } else if (xUses) {
      if (xb) bound[name] = xb;
      if (xn) boundNodes[name] = xn;
      if (differs) skipAgreement = true;
    } else if (yUses) {
      if (yb) bound[name] = yb;
      if (yn) boundNodes[name] = yn;
      if (differs) skipAgreement = true;
    } else if (differs) {
      // Neither circuit uses a var leaf, but the two captions had different x/y values
      // (e.g. "x" pushed at x=2 plus "x" pushed at x=5 -> caption "x + x").
      skipAgreement = true;
    } else if (xb ?? yb) {
      bound[name] = (xb ?? yb) as C;
    }
  }

  const xNode = Object.keys(subX).length > 0 ? substituteFields(x.node, subX) : x.node;
  const yNode = Object.keys(subY).length > 0 ? substituteFields(y.node, subY) : y.node;
  return {
    xNode,
    yNode,
    bound: Object.keys(bound).length > 0 ? bound : undefined,
    boundNodes: Object.keys(boundNodes).length > 0 ? boundNodes : undefined,
    skipAgreement,
  };
}

/**
 * `node` is what the stack row shows and numbers. `target` is set when a row reads
 * a program's x, y or z: the same keys pressed on the field circuits themselves,
 * which is what gets evaluated. Substituting into `node` afterwards is too late. A
 * builder had already folded x − x to 0, and the rebuilt gates had none of the
 * notes that make an infinite sum refuse or come out with the right sign.
 */
export type Pressed = { node: Node; target?: Node };

const TWIN_REFUSES = new Set(["sqrt", "pow", "artanh", "mul", "ln"]);

function press(name: string, args: Node[]): Node {
  return isolateCircuit(() => {
    const row = pressRow(name, args.map(keyBase));
    if (!args.some((arg) => keyTwin(arg))) return row;
    // The same key on the typed twins. It never gives the value: on a key that reads a cut or a
    // zero's sign it refuses one the twin refuses.
    const twin = pressRow(name, args.map((arg) => keyTwin(arg) ?? arg));
    const refused = (node: Node) => isUnverified(node) || isExactUnsure(node);
    if (name === "mul" && keyZeroUnconfirmed(row, twin)) return refusedKey();
    if (refused(row)) return row;
    if (refused(twin)) return TWIN_REFUSES.has(name) ? refusedKey() : row;
    return twinnedRow(row, twin);
  });
}

function pressRow(name: string, args: Node[]): Node {
  const [a, b] = args as [Node, Node];
  // arcsin and arccos read the row's imaginary zero, or refuse the press (parse.ts keyArgument).
  const read = args.length === 1 ? keyArgument(name, a) : a;
  if (!read) return refusedKey();
  // A power base and both of log's operands read a −0 as the ln and √ keys do.
  const lower = (node: Node) => keyArgument("sqrt", node) ?? node;
  const built =
    name === "eml" ? E(a, b)
    : args.length === 1 ? applyUnaryNode(name, read)
    : applyBinaryNode(name, name === "pow" || name === "log" ? lower(a) : name === "div" ? keyDivNumerator(a, b) : a, name === "log" ? lower(b) : b);
  return guardKey(name, args, built);
}

export function pressUnary(name: string, arg: Pick<Entry, "node" | "target">): Pressed {
  const node = press(name, [arg.node]);
  return arg.target ? { node, target: press(name, [arg.target]) } : { node };
}

/** A binary key, or EML (name "eml"). */
export function pressBinary(name: string, x: Entry, y: Entry): Pressed & ReturnType<typeof mergeOperands> {
  const merged = mergeOperands(x, y);
  const node = press(name, [merged.xNode, merged.yNode]);
  const target = x.target || y.target ? press(name, [x.target ?? merged.xNode, y.target ?? merged.yNode]) : undefined;
  return { ...merged, node, target };
}
