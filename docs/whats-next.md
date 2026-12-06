# What's next — after v1.2.1 (2026-12-05)

History is in [CHANGELOG.md](../CHANGELOG.md). This page lists only what is open.

## Where things stand

- The ball engine is the only exact engine in the app (#162). The point engine is a test oracle.
- 1.2.1 fixes wrong answers near branch cuts (#195, #200) and answers that depended on how an
  expression was entered (#199).
- Fixed on main since 1.2.1 and not yet released: program words at infinite fields (#203) and
  "Copy link" opening to another value (#204). Both are wrong answers in 1.2.1.

## Watch

- **The nightly fuzz** (`.github/workflows/fuzz.yml`). It has found real wrong certificates that the
  fixed corpus did not contain. Before merging an engine or wire change, run several fresh seeds.
- **The nightly can fail with nothing wrong.** The 480-digit retry (#198) is capped at 2 s, so a slow
  runner can read "0 to 230 digits" where a later reading shows 470. Both bounds are true; the fuzz
  compares them as text.

## Open work

0. **Program words at infinite fields are refused, not computed.** A word has none of the notes a typed
   sum or product gets, so exact mode says "couldn't verify" (check 220), including for words that were
   right. Giving words those notes would recover them. Also open from #199: a symbolic `x − x` row
   shows the program for `0` although the value is refused.
   A `−0` field is refused the same way (check 223). Still different from typing, in exact mode:
   a word with its own pole at a finite field (`arctan(x)` at `x = −i` and `ln(x)^3` at `x = 0`
   read `∞` for `−∞i` and `−∞`), and the sign of a zero result at a `+0` field (`(−x)·(−1)` at
   `x = 0` reads `−0` for `0`).
   A needless refusal: typed `cos(x)` at `x = 0` says "couldn't verify" though `cos(0)` is `1`.
1. **Remove the legacy point engine.** Stage 1 is done (#197): checks judge the ball engine, and
   check 216 lists what still imports the old one; that list may only shrink.
2. **Display wording for tiny parts.** `asin(cosh(10^-236·(1+i)))` prints
   `1.570796326795 + (0 to 118 digits)i`. Whether to write `|Im| < 10^-N` instead is undecided
   (Ben's call). Related: after other keys are pressed on it, `10^(-100)*i` can show its zero real
   part as "0 to 298 digits", which is true but untidy.
3. **Where the ball engine says less.** The 67 accepted downgrades and the refusals of correct
   values are listed in [known-limitations.md](known-limitations.md). A refusal is not a wrong answer.
   A 2026-12-05 recount, not independently checked, put the downgrades at 60. Its largest remaining
   cluster is a sum or difference losing an exactly-zero part (`4i + 0.5i`).

## Product and outreach (needs Ben's approval)

- Releases 1.1.0 and 1.1.1 shipped wrong certificates (#158, #160). Do not describe them as having
  had none. **Draft any post and get approval before posting.**

## Working in this repo

- A worktree links `node_modules` to the main checkout. Remove that link before
  `git worktree remove`, and never run `npm ci` in a worktree; either one empties the shared install.
