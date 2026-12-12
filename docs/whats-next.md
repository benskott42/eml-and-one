# What's next — after v1.3.0 (2026-12-11)

History is in [CHANGELOG.md](../CHANGELOG.md). This page lists only what is open.

## Where things stand

- The ball engine is the only exact engine in the app (#162). `defaultExactEngine()` in
  `lib/eml/packed-eval.ts` returns `"ball"`. The point engine (`lib/eml/exact.ts`) is a test oracle.
  Check 216 lists the files that still import it.
- 1.3.0 follows Annex G signed zeros on branch cuts for typed input and the keypad, and refuses (or does
  not offer a word for) a loaded word that would read the other bank. A part the circuit proves is
  exactly 0 prints as `0` (check 252, `lib/eml/zero-part.ts`), except when both parts are 0, which
  stays a bound; a part that is only small stays a bound.
  A copied share link holds a program of at most 2,000 tokens (`MAX_LINK_PROGRAM` in
  `components/calculator/shareUrl.ts`). What is still wrong or refused is listed in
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
   (checks 229 and 231). A word that keeps `0 − b` or `b + 0` as a sum can still be too long for a
   share link (`MAX_LINK_PROGRAM = 2000` in `components/calculator/shareUrl.ts`). Loaded `arctan(x)`
   at `x = −i` now refuses: it no longer prints the wrong `∞`, while typed input and the keys print
   `−∞i`.
1. **Remove the legacy point engine.** Stage 1 is done (#197): checks judge the ball engine, and
   check 216 lists what still imports `lib/eml/exact.ts`; that list may only shrink.
2. **Display wording for a tiny part.** A part that is only small prints `0 to N digits`. Whether to
   write `|Im| < 10^−N` instead is undecided (Ben's call).
3. **Where the ball engine says less.** [known-limitations.md](known-limitations.md) keeps the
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
