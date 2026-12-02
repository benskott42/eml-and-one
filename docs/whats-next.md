# What's next — after v1.1.1 (2026-11-30, updated 2026-12-02)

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

## 1. Do now: progress (2026-11-30 to 12-02)

- **Nightly fuzz:** a manual run was triggered (run 46552337927). Seed 1's 60-minute timeouts came from the old point engine. On the ball engine, seed 1 takes 90 s with 0 wrong against mpmath. It does find **one app/wire mismatch**, which fails slot 0:
  - `tan(inf/i)` is refused in-process but certified `−i` (the true value) over the worker wire.
  - Cause: the guard at `lib/eml/ball-engine.ts:1456` refuses an infinite sum operand. It depends on compile-time notes (`precisionNoteOf`, `builtSumOf`, `builtSubOf`) that the wire format does not carry, so on the wire it never fires.
  - Fixed in PR #155: the wire now carries those notes, so both paths refuse. Check 201 pins it.
  - **#155 introduced a wrong certificate, fixed in #157.** Its cycle guard could skip gates on the way to the root. The root then fell back to token 0, the constant 1: `acosh(-1+10^-120 i)/(-1-10^-120 i)` showed `1` over the wire. It was live on the site for about an hour. Nightly fuzz seed 42 found it. #157 packs the note operands after the circuit instead, and a missing root is now an error.
  - 29 other infinity sums agree on both paths and are correct.
- **The nightly fuzz also found a wrong certificate in the ball engine itself** (seed 47, live since v1.1.0), fixed in #158. The ball key for an inverse-trig value named only the argument, so `acos(z)` and `acosh(z)` shared a key: `acos(-i) - acosh(-i)` was certified `0`. Nearly every difference of two different inverse functions of one argument was wrong (204 wrong parts over 183 pairs). The key now names the function; check 202 pins it. Seed 47 came from a local run, not a CI nightly.
- **Two more wrong certificates, live since v1.1.0, fixed in #160** (check 203). The branch-cut test rounded the lower end toward zero, so a real value just below −1 missed the cut and the imaginary part was certified 0. Seed 33, from run 46552337927: `atanh((-1)-(exp(-1000)))` dropped +π/2 i. Seed 53, from run 46657175744: `asin((-1)-(exp(-300)))` dropped about 1.01×10^−65 i.
- **The nightly has completed on the ball default.** Run 46671135680 on `d5f4072` is green, 4/4, seeds 1, 61, 62, and 63. It was a manual dispatch, and it is the first green fuzz on the ball default.
- **Lesson:** the "0 wrong on 3,275 rows" corpus did not cover these inputs. On the ball default, the CI nightlies found three wrong certificates (seeds 33, 42, and 53) and one app/wire mismatch (seed 1), and a local run found a fourth wrong certificate (seed 47). Watch the nightly. Before merging any engine or wire change, run several fresh fuzz seeds, not only the fixed seed. A short, mixed-function corpus (pairs of different functions of one argument) would have caught #158's bug.
- **Dependabot #151 and #152:** merged. Both Pages deploys succeeded; the site upload and the new deploy-pages work.
- **Branches:** 46 stale branches with a merged or closed PR were deleted (their SHAs are recorded, and GitHub can restore any of them from its PR page). 7 with no PR are kept until someone looks at them: `cursor/saved-long-literals-a4e8`, `cursor/exact-skip-410e`, `cursor/fix-enclose-soundness`, `cursor/fix-library-series-v11`, `mathbot/r5-checkpoint`, `docs/handoff-2026-11-29` and `claude/followup-trailing-digit`.
- **node_modules hazard:** documented in the README's Develop section.
- **2026-12-01 to 12-02 follow-up PRs (#163–#172):**
  - **PR #163 (`fix/oracle-branch-cut`, `4e310b3`):** `tools/fuzz/oracle.py` now detects mpmath branch-cut flips across nearby precisions (`ALT_DPS = (2501, 2507, 2513, 2521, 2531, 2543)` via `is_mpmath_cut_flip`), eliminating the false alarm on `cos(pi*(1+i))^0.5` (seed 71, run `46740690915`) while still failing if `got` misses both banks.
  - **PR #164 (`feat/lean-ball-soundness`, `9a55b8a`):** added `formal/lean/Eml/BallSoundness.lean`, formalizing midpoint-radius ball arithmetic (`RBall`, `CBall`), directed rounding, `exp`/`lowerLog` bounds (`CBall.exp_sound`, `CBall.ln_offCut_sound`, `lowerLog_im_cut_candidates`), EML gate/circuit containment (`EmlTree.eval_ball_sound`), and certified readout (`RBall.zero_bound_sound`, `RBall.monotone_rounding_sound`); 1,956 declarations audited in `AxiomCheck.lean`.
  - **PR #165 (`perf/ball-climb-early-stop`, `280bc0e`):** `lib/eml/ball-report.ts` (`isPermanentFailure`) stops the `120 → 240 → 480` precision climb early on permanent failures (`structural*`, `maxNodes`, `missingVar`, `indeterminate`, `nonfinite`, `overflow`).
  - **PR #166 (`feat/ball-series-and-exact-half`, `4dd92d3`):** closed `sinh` and `atanh` Taylor series remainders in `lib/eml/ball-series.ts`, `facts.ts`, `wire.ts`, `library.ts`, and check `185` (`185-ball-series.ts`); added exact `WORD_HALF` (`1/2-strict`) recognition in `lib/eml/ball-engine.ts` so `(-1)^0.5` → `i` and `cos((-1)^0.5)` → `1.543080634815` certify cleanly (pinned in check `181`); and fixed the check `188` (`188-ball-series-rest.ts`) self-loop `SeriesMeaning` OOM while preserving multi-meaning wire parity.
  - **PR #167 (`fix/tan-imag-inf`, `270e360`):** `lib/eml/library.ts` now simplifies `tan(inf/i)` and `tan(-inf*i)` (and `tan(inf*i)` / `tan(-inf/i)`) to `∓i` on both the ball and point engines, pinned in check `201` (`201-wire-sum-notes.ts`).
  - **PR #168 (`feat/lean-ball-elem`, `0333ed2`):** added `formal/lean/Eml/BallElemSoundness.lean`, formalizing complex `cpow`/`sqrt` off-cut ball soundness (`CBall.cpow_sound`, `CBall.sqrt_offCut_sound`), fixed-point rounding/truncation/shift error bounds, Newton `isqrt` correctness (`newtonSqrtAux_eq_sqrt`), alternating/Taylor tail bounds, Machin's `π`, `ln 2`/`ln 10` identities, and `fastExp`/`fastLn` range-reduction & rounding-amplification bounds in `lib/eml/ball-elem.ts`; 2,030 declarations audited.
  - **PR #169 (`fix/fuzz-seed101-oom`, `72de22e`):** fixed the V8 heap OOM on `fuzz.yml` seed 101 (`((10^(-130))*acosh(sqrt((1))))`, run `46774222731`) caused by `tArcosh(tSqrt(ONE))` folding onto shared `tZero()` and attaching cyclic fact links (`wouldCreateFactCycle` in `lib/eml/facts.ts`, early `tArcosh` return for exact `1` in `lib/eml/library.ts`, `visiting` guard in `lib/eml/wire.ts`, pinned by check `204` `204-wire-fact-cycles.ts`). Verified with a 4/4 green `fuzz.yml` run `46803885290` on `main`.
  - **PR #170 (`feat/lean-ball-inv`, `31bf0f0`):** added `formal/lean/Eml/BallInvSoundness.lean`, formalizing `lib/eml/ball-inv.ts` inverse trig/hyperbolic enclosures (`asin`, `acos`, `acosh`, `atanh`, and `atan` on imaginary cuts), outward-rounded `meetsCut` exclusion, branch-point Hölder disc bounds (`2·arcsin(√(R/2))`), and cut-straddling bounds (2,116 declarations audited). Formalizing `atan` surfaced a real soundness bug at `lib/eml/ball-inv.ts:208-219` (`yLo`/`yHi` used `DD`/`DU` instead of `DF`/`DC`, and `gap` used center `|y0| - 1` instead of `|y0| - ry - 1` with a `slope = 1` fallback).
  - **PR #171 (`fix/ball-inv-atan-cut-gap`, `d84c655`):** fixed the `lib/eml/ball-inv.ts` `atan` imaginary-cut bug surfaced by PR #170 using `DF`/`DC` outward endpoints, endpoint-based `gap` (falling back when `gap <= 0`), and `downAbsDiff`/`upAbsDiff` directed rounding in `distDown`/`distUp`/`touches`, pinned by check `205` (`205-ball-inv-atan-cut.ts`).
  - **PR #172 (`feat/lean-ball-series`, verified and merging):** added `formal/lean/Eml/BallSeriesSoundness.lean`, formalizing the generic `(T) + (D) + (R)` Taylor enclosure (`CBall.seriesEnclose_sound`), real/pure-imaginary exactness, termwise differentiation, all 9 coefficient sequences (`|c_n| ≤ 1`) and exact series identities/corollaries (`sin`, `sinh`, `cosm1`, `negcosm1`, `atanh`, `arctan`, `arcsin`, `tan`, `tanh`), and `asinAsym` (Theorem A) tail bounds for `|z| ≥ 2`; **2,210 declarations** audited in `AxiomCheck.lean`.

## 1. Do now (small, high value)

1. **Watch the nightly on the ball engine.** After PR #163 (oracle cut-flip detection) and PR #169 (seed 101 OOM fix), `fuzz.yml` run `46803885290` on `main` (`72de22e`) passed 4/4. Before that, earlier ball-default runs hit seed 33 and the seed 1 mismatch on `46552337927` (#160 and #155), seed 42 on `46572056519` (#157), seed 53 on `46657175744` (#160), seed 71 cut-flip false alarm on `46740690915` (#163), and seed 101 OOM on `46774222731` (#169). Seed 47's #158 bug was a local run. PR #162 (ball-primary cut) remains open waiting on a 7-consecutive-green scheduled nightly streak (and needs its `204-ball-containment.ts` / `205-golf-record-acceptance.ts` check IDs renumbered away from #169's `204-wire-fact-cycles.ts` and #171's `205-ball-inv-atan-cut.ts`).
2. **Dependabot #151 and #152 are merged.** They bumped `upload-artifact` 4.6.2 → 7.0.2 and `deploy-pages` 4.0.5 → 5.0.1. Both Pages deploys succeeded.
3. **Merged-branch cleanup is done.** The progress section above records it: merged branches were deleted, and the seven named branches with no PR were kept.
4. **The shared `node_modules` hazard is documented** in the README's Develop section (PR #156). A worktree links `node_modules` at the main checkout, so `npm ci` there deletes the packages every worktree uses.

## 2. Ball engine: close the gaps where it says less than it could

Most of the original §2 gaps are now closed; only the display-wording decision and the PR #162 ball-primary cut remain:

- **Now closed:**
  - **`tan(inf/i)` and `tan(-inf*i)`:** PR #167 certifies `−i` on both the ball and point engines (check `201`).
  - **Series remainders (`sinh`/`atanh`):** PR #166 added `sinh` and `atanh` Taylor remainders so all 14 `markSeries` sites carry remainder bounds (checks `185`, `188`).
  - **Open enclosure failures:** `cos((-1)^0.5)` is closed via exact `WORD_HALF` (`1/2-strict`) recognition (PR #166, check `181`); `acosh(-i)` and `atanh(tanh(-i))` are closed via `OP_WORDS` / inverse-trig enclosures (check `181`); `asin(tanh(0.5))` and the 7 tiny-argument builder-marked cases (`asinh`/`acos` via `arcsinSeries` tail tracking, check `183`) certify cleanly.
  - **Precision-climb speed:** PR #165 (`isPermanentFailure` in `lib/eml/ball-report.ts`) stops the `120 → 240 → 480` climb early on precision-independent failures.
- **What remains:**
  - **Tiny imaginary parts & display wording (deferred):** `asin(cosh(10^-200·(1+i)))` still prints `1.570796326795 + (0 to 118 digits)i` (whereas the legacy point engine printed `+ 1×10^-200 i`). Deciding whether to replace the `0 to N digits` display wording with `|Im| < 10^-N` is deferred.
  - **Ball-primary cut (PR #162):** the 3,275-row baseline comparison against the point engine is complete (0 ball genuine wrong, 0 ball-refuses/point-right, 137 ball-certifies/point-refuses, 108 accepted downgrades W1=42 / W2=56 / W3=10). PR #162 is waiting on the 7-nightly green streak and needs check IDs `204` (`204-ball-containment.ts`) and `205` (`205-golf-record-acceptance.ts`) renumbered because #169 took `204` and #171 took `205`.

## 3. Decide the point engine's future (biggest simplification available)

The point engine is about 50× slower and carries most of the heuristic complexity (surviveLoss thresholds, dust bands, near-cut gaps, snaps). Several of its rules are empirical rather than proven, for example "surviveLoss ≥ 12 is trusted". Options:

- **Keep it as an opt-out for one or two releases,** then delete it. This needs the ball engine to have no rows where the point engine is strictly better (see §2), or an explicit decision to accept those.
- **Keep it permanently as a second opinion:** certify only when both engines agree. This is safer but doubles the work, and it means maintaining the heuristics for good.

The recommendation is the first option, with the §2 comparison as the gate. Deleting the point engine removes most of `lib/eml/exact.ts` and makes the soundness story simple: interval arithmetic with directed rounding.

## 4. Verification depth

- **Ball soundness tests:** checks 187–189 and 198 are self-tests (PR #162 also proposes `tools/fuzz/ball-containment-ref.py` / a containment check). A random-precision property test against mpmath across full circuits remains open.
- **Lean (ball-engine soundness formalized in PRs #164, #168, #170, #172):** in addition to proving the EML words and certificate checker, Lean 4 + Mathlib now proves the ball engine's mathematical soundness across four new modules (zero `sorry`, zero warnings, **2,210 declarations** audited in `AxiomCheck.lean`):
  - `Eml.BallSoundness` (PR #164): directed-rounding `RBall`/`CBall` arithmetic, complex `exp` and `lowerLog` (off-cut MVT + cut-straddling candidates), EML gate/circuit containment, and certified digit/zero-bound readout.
  - `Eml.BallElemSoundness` (PR #168): complex `cpow`/`sqrt` off-cut balls and `lib/eml/ball-elem.ts` fixed-point rounding, `isqrt`, Taylor tails, Machin's `π`, `ln 2`/`ln 10`, and `fastExp`/`fastLn` error bounds.
  - `Eml.BallInvSoundness` (PR #170): `lib/eml/ball-inv.ts` inverse trig/hyperbolic enclosures, outward-rounded `meetsCut` exclusion, and Hölder disc bounds — which directly caught the `atan` imaginary-cut rounding/gap bug fixed in PR #171.
  - `Eml.BallSeriesSoundness` (PR #172): `lib/eml/ball-series.ts` `(T)+(D)+(R)` Taylor enclosure across all 9 elementary series on `‖z‖ ≤ 1/2` plus `asinAsym` (Theorem A) tails for `|z| ≥ 2`.
- **Suite time:** check 189 (`189-ball-soundness-selftest.ts`) takes about 15 minutes. Split or sample it, so that local full runs finish in a reasonable time.

## 5. Product and outreach (needs Ben's approval)

- v1.1.0 is the "ball engine is the default" story: 36× faster at p95 on the 3,275-row corpus. v1.1.0 and v1.1.1 shipped wrong certificates that corpus did not contain (the #158 inverse-trig key bug and the #160 branch-cut bug, both fixed since). Do not announce those releases as having had 0 wrong certificates. **Draft any post and get approval before posting.**
- `docs/verification.md` describes the ball engine as the default, and names the check suite, the golden runs (in-process and `--wire`), the nightly fuzz, and the mpmath oracle.

## Suggested order

1. §1 item 1: watch for the 7-consecutive-green scheduled nightly streak and renumber PR #162's colliding check IDs (`204` / `205`) before merge.
2. §2 & §3: resolve the deferred `0 to N digits` vs `|Im| < 10^-N` display-wording decision and complete the PR #162 ball-primary cut.
3. §4: add a random-precision property test against mpmath across full circuits and split/sample the ~15-minute check `189`.
