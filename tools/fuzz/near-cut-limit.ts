import { EmlLimitError } from "../../lib/eml/node";

/** Node cap passed to the engine. Hitting it is a refusal, not a wrong certificate. */
export const MAX_NODES = 80_000;

/**
 * Deadline for one ballExactReport. Hitting it is a refusal.
 * 60s rather than 30s: seven near-cut rows (nc122, nc127, nc131, nc149,
 * nc154, nc158, nc235) finish in about 3s here and just under 30s on a fast
 * GitHub runner. A runner about 1.7× slower refuses them at 30s, and the
 * fact-tripwire snapshot then counts them uncertified. They are certified
 * when the read finishes.
 */
export const FIXTURE_DEADLINE_MS = 60_000;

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
