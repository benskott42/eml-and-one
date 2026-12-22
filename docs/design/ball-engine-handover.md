<!-- Copied from the session notes folder at handoff (2026-11-29). Paths under .scratch/ in this note now live in tools/ball-measure/debug/. -->
# Ball engine session: hand-over notes

## Final state at handoff (last commit 4483c5e)

b6fee92 is builder-only, like 84467fa: the arcsin tiny bound plus check 183. It is unscored, but the probes certify 5 of the 7 unverified rows. Next: score round 10, fix the undecided gate shapes, then merge ball-speed. The full summary was sent to the review session.

## Status 2026-11-29: stage 0 done, flag in, 4 scoreboard rounds

Branch `claude/ball-engine` (worktree `.claude/worktrees/ball-engine`). Commits d026de0..HEAD, not pushed.
- Engine: `lib/eml/ball-engine.ts`, `lib/eml/ball-report.ts` (`ballExactReport`). Flag: `EML_ENGINE=ball` in `reportNode` / `reportUnpacked`, `engine` on the worker request, `?engine=ball` on the screen. Default unchanged.
- Checks: 180 (open items, pinned in `180-ball-open-items.json`) and 181 (design rows plus the flag). Both pass.
- Golden: all shards pass, with and without `--wire`. Check shards 1, 4 and 5 fail identically on base 861573b (z parser message; tan-pole rows); verified with a base worktree run.
- Scoreboard (`tools/ball-measure/run-engine.sh` + `scoreboard.py`), round 4 over 3,275 rows: 0 genuine ball wrong certificates (4 oracle artifacts: `ln(-0)` x2, `(ln(0)*i)^3`, `((i*(-inf)))^3`). The ball fixes today's 1 wrong value. Gap: 224 refused-but-today-right (fail 111, series shortcut 76, timeouts 18, undecided 14, unverified 5). Report: `docs/design/ball-measure.md`, "The flagged ball engine". Full listing: `ball-engine-round3-listing.txt` here.

Round 6 (HEAD after "Report: scoreboard rounds 5 and 6"): still 0 genuine wrong. Gap 179: shortcut 76, fail 72, timeouts 13, undecided 13, unverified 5. q is now an exact rational, carried through exp(ln Z + Σ c ln r) = Z·R; only sharpened parts replace the generic exp's parts, so part keys survive. Listing: `ball-engine-round6-listing.txt`.

Round 7 (99898e3, report 79081cf): series remainders from seriesErrorExp, plus the leading-term |x|³ rule. The builder fix 84467fa (tinyRealArgument records 3d+3; check 182) is separate for cherry-pick. 0 genuine wrong; gap 143 (fail 78, shortcut 35, undecided 13, timeouts 10, unverified 7). Listing: ball-engine-round7-listing.txt.
The fail class is NOT a closed-rule gap: acosh(-i) needs an identity (a gate's Im = π/2 by an atan sum). It closes only by recognizing the acos/acosh/atanh/asin lowerings as templates with an argument hole and enclosing the function directly. That is design work. Recorded in the report.

Round 9 (b2dcbcb; report 4e03f40 and the following commit): the operation words (APP_WORDS/APP_SUB_WORD, proved in Lean) are recognized by structural id and applied directly, and the plain gate walk is the second enclosure. 0 genuine wrong; gap 95 (shortcut 35, timeouts 29, undecided 13, fail 11, unverified 7); the ball certifies 142 that today refuses. Listing: ball-engine-round9-listing.txt.
Undecided trace: asin(tanh(0.5)) loses an exact-0 real part early (gate node 255), then via iπ·(−4πi) gets an Im ball around 0 on a negative real, so ln straddles the cut. Debug recipe: .scratch/patch_dbg2.py in the worktree prints the first gate or op whose result Im contains 0 when no input's does (back up and restore ball-engine.ts around it).
Unverified (7): builder marks (asinh/acos tiny args, |z| < 1e-60 → markUnverified). Needs builder bounds, as for the series fix.

Next stage, in order (older):
1. The rest of the enclosure fails: `acosh(-i)`, `atanh(tanh(-i))`, `cos((-1)^0.5)`. To trace one, add a temporary console.error in the cut-straddle branch of lnBalls and at each gate whose result Im is a ball near ±π or near 0 that its children don't have.
2. Series remainders (76 rows): the library must record (fn, arg, terms) on the shortcut node.
3. Speed: a fail that repeats at every precision pays three passes.

Debug aid: `BALL_DEBUG=1` prints the stack of a BallFail.

## Original notes (2026-11-28)

Worktree: `C:\Users\bskot\eml-branchcut\.claude\worktrees\ball-engine`, branch `claude/ball-engine` (from `fixes/open-items` 861573b).
Done so far: cherry-picked cabe569 (ball-measure harness, `tools/ball-measure/`, `docs/design/ball-measure.md`). node_modules is a junction to the main checkout's. `.scratch/` (git-excluded) holds `q.mts`, a quick today-engine probe: `npx tsx .scratch/q.mts "expr" ...`.
No engine code written yet. Nothing else committed.

## First milestone (requested by the starting session)

Stage 0, gated on **0 ball wrong certificates on the full corpus**:
- Shortcut circuits get a remainder ball or a structural refusal.
- `exactFromFacts` is replaced by closed rules, plus honoring marked ints and besideSum.
- The R2 infinity fix: no exp(+∞+iθ) snap.

Before the stage-0 run, rerun the missing shards: fuzz seed 1 shard 1/3, half of pure golden, and pure fuzz shard 1/4. Only after the gate holds: F3 per-part display, closed rules 5–8 and B4 for the 168 fails, and the §5 cache for the 60 timeouts.

## What I learned (do not re-derive)

- Measurement on 3,025 rows: as-is `ballEnclose` gives 13 wrong certificates. Two causes: (a) series-shortcut circuits (`isSeriesShortcut`) are not the function, so refuse them structurally; with that, 0 wrong. (b) `exactFromFacts` (provenInteger/decimal/rational/angle/imaginaryUnit) plus the 1e-15 snap in exp(+∞+iθ) (`exact-ball.ts` ~476-480) produced `ln(0)-1` → −∞i and `(0.5*10^300)+3*10^400` → exact 0.
- **The circuit is not always the expression.** Today's walk (`exact.ts` ~2729-2800) honors: `isMarkedExactInt(n)` → value `provenInteger(n)` (the gates/`input int:` leaf are lossy carriers, `lowering.ts carryHugeInt`); `besideSumOf(n)` → evaluate `huge op other`, not the gates (`rememberHugeReal`, the `beside:` input). The ball must honor both. Structural refusals: `isSeriesShortcut`, `isUnverified`, `dependsOnUnverified`, `isExactUnsure`, input labels `unverified:`/NaN, a `beside:` leaf reached with no besideSum record (wire path). Ignore `isProvenReal` (it snaps im to 0) and the other facts.
- Do not edit `lib/eml/exact-ball.ts` (today's engine uses it as a tie-breaker). Fork it into a new file.

## Plan for the code

New `lib/eml/ball-engine.ts`, forked from `exact-ball.ts`, with these changes:
1. Drop `exactFromFacts`. Add marked-int leaves, besideSum add/sub, and a structural pre-scan.
2. exp(+∞+iθ): exact axis only via `axisTrig`. Otherwise each part is ±∞ if its interval excludes 0, else fail. No snap.
3. atan2: use `L.atan2` rounded to B. Drop `atan2FastCore` (the design excludes it).
4. cos/sin when |θ| ≥ 1: reduce with π at P+15+θ.e digits, and fail on decimal.js's precision limit. Drop the 1e12 fallback.
5. Keep the key cancellation (it is sound under gate semantics) and IEEE signed zeros (matches check.ts: `ln(-0)` and friends).

`ballExactReport(root, env, budget)`:
- Precisions 120, 240, 480.
- Retry on `!ok` at a higher precision.
- Keep doubling while any part is loose or contains 0 and is not exact.
- Per part, take the union over candidates of [lo, hi], with lo/hi from a high-precision clone using FLOOR/CEIL.
- A part is decided only if its text from lo equals its text from hi (rounding is monotone). Contains 0 and not exact → `zeroBound` N = floor(−log10(|v|+r)).
- `formatExact` has heuristics (dust band, a full-integer print), so add a clean `text` field. Integers print in full only for exact parts. Reveal a hidden tail when the T value is not inside [lo, hi]. A bound shows as "|Re| < 10^−N / |Im| < 10^−N" when both parts are bounds; otherwise it goes in a note.
- Infinite part → `singular: "uses ln 0 = −∞"` (today's SINGULAR_LN0 text). Set `touchedLn0`.

Flag:
- `reportNode` in `lib/eml/packed-eval.ts` dispatches on `process.env.EML_ENGINE === "ball"`.
- Add an `engine` field to the worker request (`lib/eml/exact.worker.ts`, `useExactJobs.ts:340`). Add a screen flag (localStorage or the query `eml-engine=ball`).
- `components/calculator/exactEngine.ts` fallback path.
- Add `reportText(report)` = `report.text ?? formatExact(value)`. Use it in screen.ts, the worker and useExactJobs.

Then:
- Check module `lib/eml/checks/180-ball-open-items.ts`, using the cases from `tools/ball-measure/corpus.ts openCases`.
- Add `--ball engine` to measure.ts and run `run-all.sh`, plus `compare.py` with the 4 numbers.
- Write the report section in `docs/design/ball-measure.md`. Run tests sharded. Commit.

The measurement's raw rows are in `ball-measure/final-rows.json` in this notes folder.
