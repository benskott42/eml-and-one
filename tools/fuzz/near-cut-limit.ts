import { EmlLimitError } from "../../lib/eml/node";

/** Node cap passed to the engine. Hitting it is a refusal, not a wrong certificate. */
export const MAX_NODES = 80_000;

/**
 * Deadline for one near-cut ballExactReport. Hitting it is a refusal.
 * Seven near-cut rows (nc122, nc127, nc131, nc149, nc154, nc158, nc235)
 * finish in about 3s here and inside 60s on a fast GitHub runner.
 */
export const FIXTURE_DEADLINE_MS = 120_000;

/**
 * Deadline for one fact-tripwire row read. A timeout is counted uncertified,
 * so a slow runner changes the committed snapshot.
 */
export const TRIPWIRE_DEADLINE_MS = 300_000;

/**
 * Budget for the one 960-digit walk inside a fact-tripwire read.
 * The engine caps that walk at 3s. Run 49049213330 still refused six of the
 * seven slow near-cut rows at that cap, with a 300s row deadline, and the
 * job took the same time as the 120s run (294 same / 95 uncertified).
 * Those rows certify when the walk finishes (300 / 89).
 */
export const TRIPWIRE_WIDE_MS = 60_000;

/** Deadline for one engineEnclose. Hitting it is a refusal. */
export const ENCLOSE_DEADLINE_MS = 20_000;

/**
 * The engine's names for the two stops above.
 * "Exact evaluation timed out." is FIXTURE_DEADLINE_MS or ENCLOSE_DEADLINE_MS.
 * "This circuit is too large for exact mode." is MAX_NODES.
 * Any other thrown error fails the row.
 */
const TIMEOUT = "Exact evaluation timed out.";
const TOO_LARGE = "This circuit is too large for exact mode.";

export function namedLimitRefusal(err: unknown): "timeout" | "maxNodes" | null {
  if (!(err instanceof EmlLimitError)) return null;
  if (err.message === TIMEOUT) return "timeout";
  if (err.message === TOO_LARGE) return "maxNodes";
  return null;
}
