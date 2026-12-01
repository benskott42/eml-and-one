# What's next — after v1.1.1 (2026-11-30)

## Where things stand

- **The ball engine is the default exact engine** (v1.1.0). The legacy point engine is still available behind `EML_ENGINE=point`, `?engine=point`, or the UI toggle.
- **Independent review of `main` at e1d2033 (v1.1.1), done 2026-11-30:**
  - **Fuzz:** a fresh fuzz on seeds 9101–9103, which no earlier run used. Of 3,000 expressions, 2,577 were certified. **0 are wrong** against 2,500-digit mpmath. There were 0 errors and 0 app/wire mismatches.
  - **Suites:** `tsc`, lint, and all 8 golden shards (plain and wire) pass. Check shards 0–1 pass locally; shards 2–5 were still running when this was written. CI ran the full suite green on PRs #149, #153 and #154.
  - **The three bugs from `docs/handoff-2026-11-29.md` are fixed on both engines:**
    - near-cut wrong certificates (checks 190–191);
    - unproven trailing digits (check 196);
    - dropped imaginary part in `asin(cosh(…))` (check 195).
  - **Ball `0^i` / `(-0)^i`:** now refused (check 197).
- **Speed:** on the probes, the ball engine took about 60–260 ms per expression, and the point engine took about 2–13 s on the same inputs.

## 1. Do now: progress (2026-11-30 to 12-01)

- **Nightly fuzz:** a manual run was triggered (run 46552337927). Seed 1's 60-minute timeouts came from the old point engine. On the ball engine, seed 1 takes 90 s with 0 wrong against mpmath. It does find **one app/wire mismatch**, which fails slot 0:
  - `tan(inf/i)` is refused in-process but certified `−i` (the true value) over the worker wire.
  - Cause: the guard at `lib/eml/ball-engine.ts:1456` refuses an infinite sum operand. It depends on compile-time notes (`precisionNoteOf`, `builtSumOf`, `builtSubOf`) that the wire format does not carry, so on the wire it never fires.
  - Fixed in PR #155: the wire now carries those notes, so both paths refuse. Check 201 pins it.
  - **#155 introduced a wrong certificate, fixed in #157.** Its cycle guard could skip gates on the way to the root. The root then fell back to token 0, the constant 1: `acosh(-1+10^-120 i)/(-1-10^-120 i)` showed `1` over the wire. It was live on the site for about an hour. Nightly fuzz seed 42 found it. #157 packs the note operands after the circuit instead, and a missing root is now an error.
  - 29 other infinity sums agree on both paths and are correct.
- **The nightly fuzz also found a wrong certificate in the ball engine itself** (seed 47, live since v1.1.0), fixed in #158. The ball key for an inverse-trig value named only the argument, so `acos(z)` and `acosh(z)` shared a key: `acos(-i) - acosh(-i)` was certified `0`. Nearly every difference of two different inverse functions of one argument was wrong (204 wrong parts over 183 pairs). The key now names the function; check 202 pins it.
- **Lesson:** the "0 wrong on 3,275 rows" corpus did not cover these inputs, and two wrong answers turned up in the nightly's first two runs on the ball engine. Watch the nightly closely for a few weeks. Before merging any engine or wire change, run several fresh fuzz seeds, not only the fixed seed. A short, mixed-function corpus (pairs of different functions of one argument) would have caught #158's bug.
- **Dependabot #151 and #152:** merged. Both Pages deploys succeeded; the site upload and the new deploy-pages work.
- **Branches:** 46 stale branches with a merged or closed PR were deleted (their SHAs are recorded, and GitHub can restore any of them from its PR page). 7 with no PR are kept until someone looks at them: `cursor/saved-long-literals-a4e8`, `cursor/exact-skip-410e`, `cursor/fix-enclose-soundness`, `cursor/fix-library-series-v11`, `mathbot/r5-checkpoint`, `docs/handoff-2026-11-29` and `claude/followup-trailing-digit`.
- **node_modules hazard:** documented in the README's Develop section.

## 1. Do now (small, high value)

1. **Get the nightly fuzz green on the ball engine.** It has never completed on the new default: the last run was cancelled (11-30) and the one before failed (11-29, before the fixes). Trigger it by hand, then watch a few nights. Since the change, this is the only check that sees fresh expressions.
2. **Review Dependabot PRs #151 and #152.** They bump `upload-artifact` 4 → 7 and `deploy-pages` 4 → 5. Both are major versions, so confirm that the Pages deploy and the fuzz artifact upload still work before merging.
3. **Clean up branches.** The repo has 57 remote branches, most of them merged or stale: `cursor/*`, `fix/*`, `v1.1`, `port/*`, `sync/*`, `docs/handoff-2026-11-29` (its bugs are fixed), and `claude/followup-trailing-digit`. Delete the merged ones, and keep `research-ideas`. Do the same for the local worktrees under `.claude/worktrees/`.
4. **Fix the environment hazard.** Every local worktree links to the main checkout's `node_modules` through a junction, so `npm ci` there breaks them all. Add a line to the README or CONTRIBUTING, or stop sharing `node_modules`.

## 2. Ball engine: close the gaps where it says less than it could

These are not correctness bugs; in each case the ball engine is weaker than it could be.

- **Weaker than the point engine on tiny imaginary parts.**
  - `asin(cosh(10^-200·(1+i)))` shows `1.570796326795 + (0 to 118 digits)i`. The point engine certifies `+ 1×10^-200 i`, which is true.
  - The bound is correct but uninformative, and "0 to 118 digits" is hard to read. Consider wording such as `|Im| < 10^-118`.
  - Then measure how many corpus rows the point engine certifies but the ball engine shows less for.
- **`tan(inf/i)`:** the truth is −i. The ball engine now refuses it (an earlier branch certified −i). The point engine shows "undefined", which is wrong wording for a value that exists. Decide what both should say.
- **Open enclosure failures** (from `docs/design/ball-engine-handover.md`):
  - `acosh(-i)`, `atanh(tanh(-i))`, `cos((-1)^0.5)`;
  - the `asin(tanh(0.5))` exact-0 real part that straddles the cut;
  - 7 builder-marked unverified cases (asinh/acos with tiny arguments).
- **Series remainders:** the library should record (fn, arg, terms) on each shortcut node, so the ball engine can bound the tail instead of refusing.
- **Speed:** a failure that repeats at every precision pays for three passes. Stop the climb early when it can't succeed.

## 3. Decide the point engine's future (biggest simplification available)

The point engine is about 50× slower and carries most of the heuristic complexity (surviveLoss thresholds, dust bands, near-cut gaps, snaps). Several of its rules are empirical rather than proven, for example "surviveLoss ≥ 12 is trusted". Options:

- **Keep it as an opt-out for one or two releases,** then delete it. This needs the ball engine to have no rows where the point engine is strictly better (see §2), or an explicit decision to accept those.
- **Keep it permanently as a second opinion:** certify only when both engines agree. This is safer but doubles the work, and it means maintaining the heuristics for good.

The recommendation is the first option, with the §2 comparison as the gate. Deleting the point engine removes most of `lib/eml/exact.ts` and makes the soundness story simple: interval arithmetic with directed rounding.

## 4. Verification depth

- **Ball soundness tests:** checks 187–189 and 198 are self-tests. Add a property test that every certified ball contains the mpmath value at random precisions, not just the displayed digits.
- **Lean:** today Lean proves the words, meaning that each key computes its function. A next step that fits the ball switch: formalize the ball primitives (add, mul, exp, ln with directed rounding) and prove that the enclosures contain the true value. Even a proof for add, mul and exp alone would back the claim "every certified digit is proved".
- **Suite time:** check 189 takes about 15 minutes. Split or sample it, so that local full runs finish in a reasonable time.

## 5. Product and outreach (needs Ben's approval)

- v1.1.0 is the "ball engine is the default" story: 36× faster at p95, with 0 wrong certificates on 3,275 rows plus a fresh 3,000-expression fuzz. That is a reasonable thing to announce on @TwoButtonCalc. **Draft the text and get approval before posting.**
- Update `docs/verification.md` ("How the answers are checked") so it describes the ball engine as the default, if it still describes the point engine.

## Suggested order

1. §1 items 1–2: confirm that the nightly fuzz and the Pages deploy are healthy.
2. §2 comparison run: count the rows where the ball engine says less than the point engine.
3. Decide §3, based on the result of that run.
4. §1 cleanup and the §4 improvements, as time allows.
