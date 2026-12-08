import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import type { CheckModule } from "./_types";
import { NESTED_NOTES, NOT_OBLIGATION_FIELDS, OBLIGATION_KINDS, TOP_LEVEL_UNCLASSIFIED, UNCLASSIFIED_FIELDS } from "../fact-strip";
import { LOAD_BEARING_NOTE, OBLIGATION_COMMAND, STRIP_SET_NAME, namedStripRows } from "../../../tools/fuzz/strip-facts";

/**
 * The load-bearing report matches the harness catalog. It does not re-run the
 * matrix. A kind the harness can strip is in the report, every load-bearing
 * kind names a fixture, a kind with no stripped row is not exercised, and the
 * top-level unclassified fields are separate from the nested notes.
 */
const checkModule: CheckModule = {
  id: 228,
  weight: 50,
  run(ctx) {
    const root = join(dirname(fileURLToPath(import.meta.url)), "../../..");
    const jsonPath = join(root, "tools/fuzz/fixtures/fact-tripwires-load-bearing.json");
    const mdPath = join(root, "tools/fuzz/fact-tripwires-load-bearing.md");
    let report: {
      set?: string;
      rows?: number;
      note?: string;
      command?: string;
      kinds?: {
        id?: string;
        fact?: string;
        class?: string;
        counts?: { strippedRows?: number; different?: number };
        fixtures?: { fixtureId?: string; source?: string; fact?: string; before?: string; after?: string }[];
      }[];
      unclassified?: { field?: string; reason?: string }[];
      nestedNotes?: { field?: string; reason?: string }[];
      notObligations?: { field?: string; reason?: string }[];
    };
    let markdown = "";
    try {
      report = JSON.parse(readFileSync(jsonPath, "utf8")) as typeof report;
      markdown = readFileSync(mdPath, "utf8").replace(/\r\n/g, "\n");
    } catch (err) {
      ctx.fail("FAIL check 228 report", err instanceof Error ? err.message : String(err));
      return;
    }
    if (report.set !== STRIP_SET_NAME) ctx.fail("FAIL check 228 set", report.set);
    if (report.rows !== namedStripRows().length) ctx.fail("FAIL check 228 rows", report.rows);
    if (report.note !== LOAD_BEARING_NOTE) ctx.fail("FAIL check 228 note", report.note);
    if (report.command !== OBLIGATION_COMMAND) ctx.fail("FAIL check 228 command", report.command);
    if (!markdown.startsWith(`${OBLIGATION_COMMAND}\n`)) ctx.fail("FAIL check 228 regenerate command");
    if (!markdown.includes(LOAD_BEARING_NOTE)) ctx.fail("FAIL check 228 markdown note");
    const kinds = report.kinds ?? [];
    if (kinds.length !== OBLIGATION_KINDS.length) ctx.fail("FAIL check 228 kind count", kinds.length, OBLIGATION_KINDS.length);
    OBLIGATION_KINDS.forEach((kind, i) => {
      const row = kinds[i];
      if (!row || row.id !== kind.id || row.fact !== kind.fact) ctx.fail("FAIL check 228 kind", kind.id, row?.id);
      const strippedRows = row?.counts?.strippedRows;
      if (row?.class !== "load-bearing" && row?.class !== "not-load-bearing" && row?.class !== "not-exercised") {
        ctx.fail("FAIL check 228 class", kind.id, row?.class);
      }
      if (strippedRows === 0 && row?.class !== "not-exercised") ctx.fail("FAIL check 228 not exercised", kind.id, row?.class);
      if (row?.class === "not-exercised" && strippedRows !== 0) ctx.fail("FAIL check 228 exercised class", kind.id, strippedRows);
      if (row?.class === "not-exercised" && !markdown.includes(`| ${kind.id} |`)) ctx.fail("FAIL check 228 markdown not exercised", kind.id);
      if (row?.class !== "load-bearing") return;
      const fixture = row.fixtures?.[0];
      if (!fixture?.fixtureId || !fixture.source || fixture.fact !== kind.fact || !fixture.before || !fixture.after) {
        ctx.fail("FAIL check 228 fixture", kind.id);
      } else if (fixture.before === fixture.after || fixture.before === "refused" || fixture.after === "refused") {
        ctx.fail("FAIL check 228 fixture texts", kind.id, fixture.fixtureId);
      } else if (!markdown.includes(fixture.fixtureId)) {
        ctx.fail("FAIL check 228 markdown fixture", kind.id, fixture.fixtureId);
      }
    });
    const unclassified = report.unclassified ?? [];
    if (unclassified.length !== TOP_LEVEL_UNCLASSIFIED.length) ctx.fail("FAIL check 228 unclassified count", unclassified.length);
    TOP_LEVEL_UNCLASSIFIED.forEach((field, i) => {
      const row = unclassified[i];
      if (!row || row.field !== field.field || row.reason !== field.reason) ctx.fail("FAIL check 228 unclassified", field.field);
      if (!markdown.includes(field.field)) ctx.fail("FAIL check 228 markdown unclassified", field.field);
    });
    const nested = report.nestedNotes ?? [];
    if (nested.length !== NESTED_NOTES.length) ctx.fail("FAIL check 228 nested count", nested.length);
    NESTED_NOTES.forEach((field, i) => {
      const row = nested[i];
      if (!row || row.field !== field.field || row.reason !== field.reason) ctx.fail("FAIL check 228 nested", field.field);
      if (!markdown.includes(field.field)) ctx.fail("FAIL check 228 markdown nested", field.field);
    });
    const loadBearing = kinds.filter((kind) => kind.class === "load-bearing").length;
    const notExercised = kinds.filter((kind) => kind.class === "not-exercised").length;
    const resting = kinds.length - loadBearing - notExercised;
    const summary = `${kinds.length} kinds: ${loadBearing} load-bearing, ${resting} not load-bearing, ${notExercised} not exercised, ${unclassified.length} top-level unclassified, ${nested.length} nested notes.`;
    if (!markdown.includes(summary)) ctx.fail("FAIL check 228 summary", summary);
    if (unclassified.length + nested.length !== UNCLASSIFIED_FIELDS.length) ctx.fail("FAIL check 228 unclassified split");
    const held = report.notObligations ?? [];
    if (held.length !== NOT_OBLIGATION_FIELDS.length) ctx.fail("FAIL check 228 held count", held.length);
    NOT_OBLIGATION_FIELDS.forEach((field, i) => {
      const row = held[i];
      if (!row || row.field !== field.field || row.reason !== field.reason) ctx.fail("FAIL check 228 held", field.field);
    });
    const unclassifiedNames = new Set(UNCLASSIFIED_FIELDS.map((field) => field.field));
    for (const kind of OBLIGATION_KINDS) {
      if (unclassifiedNames.has(kind.id)) ctx.fail("FAIL check 228 kind listed unclassified", kind.id);
    }
    console.log(`check 228 load-bearing report: ${OBLIGATION_KINDS.length} kinds`);
  },
};

export default checkModule;
