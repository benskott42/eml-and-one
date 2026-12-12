import type { Entry } from "../../../components/calculator/entry";
import { buildShareUrl, parseShareParams, shareTarget, type ShareState } from "../../../components/calculator/shareUrl";
import {
  MAX_SHARE_PARAM,
  MAX_SHARE_PLAIN,
  linkProgramParam,
  packedParam,
  readLinkProgram,
} from "../../../components/calculator/sharePack";
import { variableRpnFromNode } from "../export";
import { V } from "../node";
import { compileExpression } from "../parse";
import { wordProgramError } from "../programIndex";
import type { CheckModule } from "./_types";

/**
 * A share link used to refuse a program longer than 2,000 tokens. A kept
 * `0 − b` or `b + 0` sum is that kind of word: the operand is inlined at every
 * letter of the sum. The link now packs the word. A link that already stores
 * the program as plain text still reads as that same text.
 */

const fields = { x: "1", y: "2", z: "3" };

function blank(over: Partial<ShareState> = {}): ShareState {
  return {
    xText: "0.5",
    yText: "2",
    zText: "3",
    mode: "exact",
    engine: "ball",
    inspectorOpen: false,
    ballOpen: false,
    ballPrecision: 120,
    ladderOpen: false,
    ...over,
  };
}

/** The program a copied link opens, after the URL parser has decoded the query. */
function opened(prog: string): string | null {
  const href = buildShareUrl("https://example.com/eml-and-one/", blank({ prog }));
  if (!href) return null;
  return parseShareParams(new URL(href).search).prog;
}

function paramOf(prog: string): string | null {
  const href = buildShareUrl("https://example.com/eml-and-one/", blank({ prog }));
  if (!href) return null;
  return new URL(href).searchParams.get("prog");
}

function wordOf(source: string): string | null {
  return variableRpnFromNode(compileExpression(source, { x: V("x"), y: V("y"), z: V("z") }), MAX_SHARE_PLAIN);
}

const checkModule: CheckModule = {
  id: 274,
  weight: 377,
  run(ctx) {
    const fail = (message: string, ...details: unknown[]) => ctx.fail(`FAIL check 274 ${message}`, ...details);

    // Legacy query text is the program. Nothing is expanded, including forms the
    // packer would have shortened, and including text the old 2,000 cap would not have written.
    const legacy: [string, string | null][] = [
      ["?prog=11E", "11E"],
      ["?prog=1", "1"],
      ["?prog=110", "110"],
      ["?prog=0x4e", "0x4e"],
      ["?prog=0b110", "0b110"],
      ["?prog=%23110", "#110"],
      ["?prog=x10", "x10"],
      ["?prog=1%20E", "1 E"],
      ["?prog=%20%2011E%20", "11E"],
      ["?prog=11E&x=4&mode=float&engine=point", "11E"],
      [`?prog=${"1E".repeat(1200)}`, "1E".repeat(1200)],
      ["?expr=sin(pi/6)", null],
      ["", null],
    ];
    for (const [search, want] of legacy) {
      let parsed: ReturnType<typeof parseShareParams> | null = null;
      try {
        parsed = parseShareParams(search);
      } catch (err) {
        fail("legacy threw", search.slice(0, 40), err);
        continue;
      }
      if (parsed.prog !== want) fail("legacy prog", search.slice(0, 48), parsed.prog?.slice(0, 48), "want", want?.slice(0, 48));
    }
    const legacyFull = parseShareParams("?prog=11E&x=4&mode=hardware&engine=point&inspector=1&ball=1&prec=240&ladder=1");
    if (legacyFull.prog !== "11E" || legacyFull.xText !== "4" || legacyFull.mode !== "float") fail("legacy fields", legacyFull);
    if (legacyFull.engine !== "point" || legacyFull.ballPrecision !== 240 || legacyFull.ladderOpen !== true) {
      fail("legacy fields rest", legacyFull);
    }
    const exprUrl = buildShareUrl("https://example.com/eml-and-one/", blank({ expr: "sin(pi/6)" }));
    if (exprUrl !== "https://example.com/eml-and-one/?expr=sin%28pi%2F6%29") fail("expr url", exprUrl);

    // A short program is stored as itself. Packing it would only make the link longer.
    for (const prog of ["1", "11E", "x10", "#110", "0x4e", "0b110"]) {
      const param = linkProgramParam(prog);
      if (param !== prog) fail("short program packed", prog, param);
      if (opened(prog) !== prog) fail("short round trip", prog, opened(prog));
      if (paramOf(prog) !== prog) fail("short query", prog, paramOf(prog));
    }

    // The decoder's own framing, not whatever the encoder happens to emit.
    if (readLinkProgram(packedParam(Uint8Array.from([3, 49, 49, 69]))) !== "11E") fail("manual literal");
    if (readLinkProgram(packedParam(Uint8Array.from([1, 49, 128, 0x00, 0x01]))) !== "1111") fail("manual copy");
    if (readLinkProgram(packedParam(Uint8Array.from([1, 255]))) !== "\u00ff") fail("manual high byte");
    if (readLinkProgram("~1AQA") !== "\0") fail("canonical one zero byte", JSON.stringify(readLinkProgram("~1AQA")));
    if (readLinkProgram("~1AQB") !== null) fail("non-canonical leftover accepted");

    // A value that starts with "~" cannot be stored raw: the reader would treat it as packing.
    const tilde = `~${"1E".repeat(40)}`;
    const tildeParam = linkProgramParam(tilde);
    if (!tildeParam || !tildeParam.startsWith("~1") || readLinkProgram(tildeParam) !== tilde) fail("tilde program", tildeParam);
    if (opened(tilde) !== tilde) fail("tilde url");

    const runs = ["1".repeat(4000), "1E".repeat(3000), `${"1".repeat(80)}x${"E".repeat(80)}`.repeat(40)];
    for (const prog of runs) {
      const param = paramOf(prog);
      if (!param || !param.startsWith("~1") || param.length >= prog.length) {
        fail("run not packed", prog.length, param?.length);
        continue;
      }
      if (!/^~[A-Za-z0-9_-]+$/.test(param)) fail("run alphabet", param.slice(0, 24));
      if (opened(prog) !== prog) fail("run round trip", prog.length);
    }

    // Real sums. `0 − x` still fits the old cap; `0 − sin(x)` and the rest do not.
    const sums = ["0-x", "x+0", "0-sin(x)", "sin(x)+0", "0-arctan(x)", "arctan(x)+0", "0-sin(sin(x))", "sin(sin(x))+0"];
    for (const source of sums) {
      const word = wordOf(source);
      if (!word) {
        fail("no word", source);
        continue;
      }
      const bad = wordProgramError(word);
      if (bad) fail("word", source, bad);
      const long = source !== "0-x" && source !== "x+0";
      if (long && word.length <= 2000) fail("expected a long sum", source, word.length);
      if (!long && word.length > 2000) fail("expected a short sum", source, word.length);
      const param = paramOf(word);
      if (!param || param.length > word.length || param.length > MAX_SHARE_PARAM) {
        fail("sum param", source, word.length, param?.length);
        continue;
      }
      if (long && (!param.startsWith("~1") || param.length * 4 > word.length)) fail("sum ratio", source, word.length, param.length);
      if (opened(word) !== word) fail("sum round trip", source, word.length, param.length);
      const linked = shareTarget({ source: { prog: word } } as Entry, fields, () => {
        throw new Error("a variable word is not rebuilt");
      });
      if (!linked || linked.prog !== word) fail("shareTarget dropped the word", source, linked?.prog?.length);
    }

    // Hostile and oversized payloads fail closed, and they do not throw.
    const hostile: string[] = [
      "~",
      "~1",
      "~1A",
      "~1!!!!",
      "~2AAAA",
      "~1abc*",
      `~1${"A".repeat(MAX_SHARE_PARAM)}`,
      packedParam(Uint8Array.from([0])),
      packedParam(Uint8Array.from([5, 49, 49])),
      packedParam(Uint8Array.from([128, 0x00])),
      packedParam(Uint8Array.from([1, 49, 128, 0x00, 0x00])),
      packedParam(Uint8Array.from([1, 49, 128, 0x00, 0x02])),
    ];
    const bomb = [1, 0x31];
    let produced = 1;
    const copy = 130;
    while (produced <= MAX_SHARE_PLAIN) {
      bomb.push(128 + (copy - 3), 0x00, 0x01);
      produced += copy;
    }
    hostile.push(packedParam(Uint8Array.from(bomb)));
    for (const param of hostile) {
      let got: string | null | undefined;
      try {
        got = readLinkProgram(param);
      } catch (err) {
        fail("hostile threw", param.slice(0, 24), err);
        continue;
      }
      if (got !== null) fail("hostile decoded", param.slice(0, 24), got.length);
      let parsed: ReturnType<typeof parseShareParams> | null = null;
      try {
        parsed = parseShareParams(`?prog=${encodeURIComponent(param)}`);
      } catch (err) {
        fail("hostile url threw", param.slice(0, 24), err);
        continue;
      }
      if (parsed.prog !== null) fail("hostile url kept a program", param.slice(0, 24), parsed.prog.length);
    }

    const huge = "1".repeat(MAX_SHARE_PLAIN + 1);
    if (linkProgramParam(huge) !== null) fail("plain cap", linkProgramParam(huge)?.length);
    const dropped = shareTarget({ source: { prog: huge } } as Entry, fields, () => "unused");
    if (dropped !== null) fail("shareTarget kept an oversized word");
    const hugeUrl = buildShareUrl("https://example.com/eml-and-one/", blank({ prog: huge }));
    if (new URL(hugeUrl).searchParams.get("prog") !== null) fail("url kept an oversized word");
  },
};

export default checkModule;
