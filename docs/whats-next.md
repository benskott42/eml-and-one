# What's next — after v1.2.0 (2026-12-04)

History is in [CHANGELOG.md](../CHANGELOG.md). This page lists only what is open.

## Where things stand

- The ball engine is the only exact engine in the app (#162). The point engine is a test oracle.
- The last order-dependence bug found is fixed (#186), and the nightly now reads expressions after
  later compiles as well (#187).
- Merged branches and the old `cursor/*` branches have been cleared out.

## Watch

- **The nightly fuzz** (`.github/workflows/fuzz.yml`). It has found real wrong certificates that the
  fixed corpus did not contain. Before merging an engine or wire change, run several fresh seeds.
- **The delayed pass is a weak net for infinite sums.** Against the engine before #186 it failed on
  one seed of four, because the generator rarely builds the sums that trigger the bug. Check 212
  pins the known cases. Generating more infinite sums in that pass would strengthen it.

## Open work

1. **Remove the legacy point engine.** Nothing shipped reaches it, but checks and tools still call
   it. Map what depends on it first (`lib/eml/exact.ts`, checks, `tools/ball-measure`,
   `docs/design/ball-engine.md` §6(c)), then delete in stages. This is the largest simplification
   available.
2. **Display wording for tiny parts.** `asin(cosh(10^-200·(1+i)))` prints
   `1.570796326795 + (0 to 118 digits)i`. Whether to write `|Im| < 10^-N` instead is undecided
   (Ben's call). Related: after other keys are pressed on it, `10^(-100)*i` can show its zero real
   part as "0 to 298 digits", which is true but untidy.
3. **Where the ball engine says less.** The 108 accepted downgrades and the refusals of correct
   values are listed in [known-limitations.md](known-limitations.md). A refusal is not a wrong answer.

## Product and outreach (needs Ben's approval)

- Releases 1.1.0 and 1.1.1 shipped wrong certificates (#158, #160). Do not describe them as having
  had none. **Draft any post and get approval before posting.**

## Working in this repo

- A worktree links `node_modules` to the main checkout. Remove that link before
  `git worktree remove`, and never run `npm ci` in a worktree; either one empties the shared install.
