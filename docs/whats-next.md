# What's next — after v1.3.0 (2026-12-11)

> **Superseded (2026-12-15):** Everything listed here shipped through `v1.4.1` or is recorded in [known-limitations.md](known-limitations.md). Kept for historical reference.

History is in [CHANGELOG.md](../CHANGELOG.md). This page lists only what is open.

## Where things stand

- The ball engine is the only exact engine in the app (#162). `defaultExactEngine()` in
  `lib/eml/packed-eval.ts` returns `"ball"`. The point engine (`lib/eml/exact.ts`) is a test oracle.
  Check 216 lists the files that still import it.
- 1.3.0 follows Annex G signed zeros on branch cuts for typed input and the keypad, and refuses (or does
  not offer a word for) a loaded word that would read the other bank. A part the circuit proves is
  exactly 0 prints as `0` (check 252, `lib/eml/zero-part.ts`), except when both parts are 0, which
  stays a bound; a part that is only small stays a bound.
  A copied share link compresses a long program (`components/calculator/sharePack.ts`), so a
  word that keeps `0 − b` or `b + 0` still fits. A link that already stores the program as
  plain text opens as that same program. What is still wrong or refused is listed in
  [known-limitations.md](known-limitations.md).

## Watch

- **The nightly fuzz** (`.github/workflows/fuzz.yml`). It has found real wrong certificates that the
  fixed corpus did not contain. Before merging an engine or wire change, run several fresh seeds.

## Open work

0. **Program words at infinite fields are refused, not computed.** A word has none of the notes a typed
   sum or product gets, so exact mode says "couldn't verify" (check 220), including for words that were
   right. Giving words those notes would recover them. Loaded `x − x` at an infinite field is refused;
   a finite field still reads `0` (check 247). A `−0` field is refused the same way (check 223).
   A loaded real `0` whose sign the word can prove prints that sign; a sign no path proves is refused
   (checks 229 and 231). Loaded `arctan(x)` at `x = −i` now refuses: it no longer prints the wrong
   `∞`, while typed input and the keys print `−∞i`.
1. **Remove the legacy point engine.** Stage 1 (#197) made checks judge the ball engine.
   Stage 2 moved the callers that were only reading the shipped value onto the ball engine:
   checks 99, 101, 103, 111, 112, 114, and 116; the shared `workerReport` helper (the point-engine
   wire path now sits in the checks that still judge that engine); and the K=35 golf confirm
   (`scripts/eml-golf-slow.ts`), which checks 30 digits on the ball engine. Check 216's import
   list went from 53 files to 44, and it may only shrink. No new check: 216 already fails if a
   file joins or leaves that list. What remains imports `lib/eml/exact.ts` as an oracle (a
   reverse shadow of the point engine, or a fresh-process / measure harness):

   `lib/eml/check-certify.ts`, `lib/eml/check-properties.ts`, `lib/eml/checks/01-core-and-format.ts`,
   `lib/eml/checks/02-golf-and-programs.ts`, `lib/eml/checks/03-exact-cancellation.ts`,
   `lib/eml/checks/04-singularities-and-history.ts`, `lib/eml/checks/05-fuzz-and-isolation.ts`,
   `lib/eml/checks/07-float-bounds-and-series.ts`, `lib/eml/checks/08-underflow-and-tiny-cancel.ts`,
   `lib/eml/checks/09-infinities-and-review.ts`, `lib/eml/checks/10-release-and-repeatability.ts`,
   `lib/eml/checks/100-ball-enclosure.ts`, `lib/eml/checks/104-binary-representation.ts`,
   `lib/eml/checks/107-bug-hunt-regressions.ts`, `lib/eml/checks/108-silent-certify-and-branch-cut.ts`,
   `lib/eml/checks/109-rebuild-flags-and-479-cap.ts`, `lib/eml/checks/11-audit-regressions.ts`,
   `lib/eml/checks/110-huge-sums-and-part-accuracy.ts`, `lib/eml/checks/113-budget-never-certifies.ts`,
   `lib/eml/checks/117-signed-zero-products.ts`, `lib/eml/checks/118-x-minus-one-square.ts`,
   `lib/eml/checks/119-signed-zero-probes.ts`, `lib/eml/checks/130-arcosh-negative-real.ts`,
   `lib/eml/checks/132-pure-word-snap-infinity.ts`, `lib/eml/checks/134-wire-acos-zero.ts`,
   `lib/eml/checks/141-signed-zero-blockers.ts`, `lib/eml/checks/150-x-minus-one-exact.ts`,
   `lib/eml/checks/160-tan-near-pole.ts`, `lib/eml/checks/164-tan-real-near-pole.ts`,
   `lib/eml/checks/181-ball-engine-rows.ts`, `lib/eml/checks/182-lead-shortcut-fold.ts`,
   `lib/eml/checks/183-arcsin-tiny-series-bound.ts`, `lib/eml/checks/186-lifted-exp-raise.ts`,
   `lib/eml/checks/190-lost-square-log-digits.ts`, `lib/eml/checks/191-second-order-deeper-term.ts`,
   `lib/eml/checks/192-tiny-set-bound.ts`, `lib/eml/checks/193-needless-refusals.ts`,
   `lib/eml/checks/195-asin-cosh-imag-drop.ts`, `lib/eml/checks/196-trailing-digit-cert.ts`,
   `lib/eml/checks/199-timeouts-and-signed-zero.ts`, `lib/eml/checks/201-wire-sum-notes.ts`,
   `scripts/eml-rebuild.ts`, `scripts/fresh-exact.ts`, `tools/ball-measure/measure.ts`.

   Fifteen of those checks also pass the `"point"` engine (`PASSES_POINT` in check 216). That
   list did not change.
2. **Display wording for a tiny part.** A part that is only small prints `0 to N digits`. Whether to
   write `|Im| < 10^−N` instead is undecided (Ben's call).
3. **Where the ball engine says less.** [history/known-limitations-history.md](history/known-limitations-history.md) keeps the
   2026-12-01 listing: 3,275 rows, 1 W1, 56 W2, and 10 W3 (67 rows). That block has not been
   re-measured. v1.3.0 prints a proved exact 0 as `0` (check 252), which closed that W2 cluster
   (`4i + 0.5i` reads `4.5i`). Of the W1 and W2 sources, four still print a bound; they are named
   in that file. A refusal is not a wrong answer.

## Product and outreach (needs Ben's approval)

- Releases 1.1.0 and 1.1.1 shipped wrong certificates (#158, #160). Do not describe them as having
  had none. **Draft any post and get approval before posting.**

## Working in this repo

- A worktree links `node_modules` to the main checkout. Remove that link before
  `git worktree remove`, and never run `npm ci` in a worktree; either one empties the shared install.
