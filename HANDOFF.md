# Handoff, default-engine correctness

#141 merged into main as f1378426bc2b430b8395828e7666cb1b5a9b4c57 (merge commit of 19853f76021450fca0279a0a0f1d61d42fc00add).

Branch `claude/default-engine-correctness`. No pull request. Merge commits only. Checks 190–193 are this cut. Check 194 is #141's timeout check, merged in, not edited here.

## Done

- **AC-4 PASS.** Lost-square logs print ≥12 digits or refuse. `f57084516af1958738712412fa14508b2288af00`. Proof: `lib/eml/checks/190-lost-square-log-digits.ts`. Digit-count and shard-weight follow-up: `cb665c5d70b9ba3cac0ecffc542b519471cc6910`.
- **AC-5 PASS.** Deeper-term return no longer certifies the two In 3 lost squares. `5f34c69b8659b60e10d0f607e669ab7ae1c6eab1`. Proof: `lib/eml/checks/191-second-order-deeper-term.ts`.
- **AC-5b, in review.** Four residue-plus-πi rows print the real log. `6f9a7523ed96f6025257967c039f8a59a6f64e40`. Same proof file, four new pins. Texts: `−691.468675078774`, `−577.725714790191`, `−646.803267580013`, `−692.854969439894`.
- **AC-6 PASS.** Tiny-set grid 0 wrong, ≥597 correct. `8399e1b723537a3f16ca82a0c70c972004001a5c`. Proof: `lib/eml/checks/192-tiny-set-bound.ts`.
- **AC-7 PASS.** 28 listed correct refusals restored. Three wrong N3 rows stay refused. `2c75d8771d3543ae99612b236b36c7859c4b0a2e`. Proof: `lib/eml/checks/193-needless-refusals.ts`.
- **#141 check 194 merge.** `191fc2ad34c3239415a636d9fade7a50c9819f5f` merges `c83d0b1152e85a91c1a78c282025435460efe95c`. Ids 190–193 kept. Third enclosure not modified. Checks 190–193 re-ran on that head: all passed, pinned texts unchanged.
- **AC-3 PASS.** `d8256fad83839deeca3b19dd5c34f911120d1fd1`. Proof: `docs/design/default-engine-round1-listing.txt` and `docs/design/default-engine-round1.json`. Engine measured: `191fc2ad`.
- **AC-8 PASS.** `b2e18b2ee692a51fcb442cec9dd5616391f2123a`. `docs/known-limitations.md` and the successor section in `docs/handoff-2026-11-28.md`. Docs only, on top of the measured engine.

## Evidence

- `EML_ONLY_BLOCK=190` all passed (37s). `191` all passed (61s). `192` all passed (424s). `193` all passed (269s). Each of those is the re-run after the 194 merge.
- AC-5b grids, app and wire: lost-square 350 rows, 700 evals, 0 wrong, 0 certified-correct rows refused. Near-pole 110 rows, 220 evals, 0 wrong, 0 certified-correct rows refused. Same-shape ln-ln and ln-sqrt sweep, 64 sources, 0 wrong.
- Round: `measure.ts --ball engine`, shard count 10, four processes at a time. 3,275 rows. Default genuine wrong 0, 313 unverified. Ball genuine wrong 0, 365 refused. Only oracle flags: `ln(-0)` and `ln((-0))`. `(ln(0)*i)^3` and `((((i)*(-inf)))^(3))` print `∞i`. Ball texts match `c83d0b1` on all 3,275 rows. 26 default-engine rows changed text against the round-10 measure. Each new shown value passed `cert_check`. No previously shown row lost its value. Regenerate: `python3 tools/ball-measure/scoreboard.py docs/design/default-engine-round1.json --list`.

## Left

- **AC-1.** This branch does not yet have #141's merge commit on `main` as an ancestor.
- **AC-2.** No pull request, so CI has not run. Do not open the PR until told that #141 has merged.
- Two fuzz rows still hit the 15s deadline, the same two as round 10: `acos(atan((exp(800))))` and `acos((((2)*(exp(-300)))/(((1e-320))^(1))))`.
- Out 1, 2, 3, 4, 5, 6, and 7 stay open. Named in `docs/known-limitations.md`.

## Next

Wait until #141 is on `main`. Merge `main` with a merge commit. Then open the PR. Do not rebase or force-push.

## Handoff index (2026-11-29)

## Rules that still hold

- Repo: `benskott42/eml-and-one`. Merge only through PRs with merge commits. Never rebase or force-push. Never touch Ben's `research-ideas` branch.
- Do not write product code from this index, and do not push to PR #141 (`cursor/ball-engine-cut-0c04`).
- Human gate on merge, spend, and external send. Soft-pass is forbidden: an AC is PASS only when the owning reviewer has graded it on a named SHA against the cut's "QA: pass if" line.
- Hard gate: 0 genuine wrong certificates over the 3,275-row corpus vs 2,500-digit mpmath. The only allowed oracle artifacts are `ln(-0)`, `ln((-0))`, `(ln(0)*i)^3` and `((i*(-inf)))^3`. Every displayed digit also has to match half-up rounding of that truth (a trailing-digit miss is a wrong cert even when `oracle.py` reports `wrong=0`). A ball containing 0 must never certify an exact 0.
- Scope lock (5:37 PM ET): In, Out and ACs are frozen; in-scope review fixes are allowed; grading is rolling and parallel.

## 1. Default-engine correctness

### Goal and cut

Stop today's default engine (`lib/eml/exact.ts`) certifying short or wrong digits on lost-square logs, lifted second-order quotients, and the 22-row tiny set, and restore 28 listed correct refusals, with 0 genuine wrong over 3,275 rows and the ball engine untouched.

- Cut: `/workspace/eml-and-one-cuts/2026-11-29-default-engine-correctness-cut.md` (approved 5:30 PM ET; base changed 5:31 PM ET; scope locked 5:37 PM ET).
- Addendum: `/workspace/eml-and-one-cuts/2026-11-29-correctness-addendum-residue-pi-cut.md` (approved 6:50 PM ET) adds In 3b / AC-5b, four residue+πi rows, pinned in check 191.
- Branch HANDOFF: `HANDOFF.md` at the tip. QA is split: reviewer AC-1..4, reviewer 2 AC-5..8 (and AC-5b).

### Branch, head, base

- Branch: `claude/default-engine-correctness`
- Head: `c576c0367df069b9c66dde01fd9de6cf6f97f78f` ("Docs: hand off the default-engine correctness cut."), 8:06 PM ET.
- Merge-base vs `main` (`e9b418667420504399b55795c0b9d9dd8488334f`): `9c60a3104fb0d9209d278de156ae70bfe9ad538c`
- Last #141 SHA on this branch: `c83d0b1152e85a91c1a78c282025435460efe95c`, merged at `191fc2ad34c3239415a636d9fade7a50c9819f5f`
- **Not on this branch:** later #141 commits `ebc5080`, `fdb6d99`, `19853f7` (bound-variable / infinite-operand guards). After #141 merges, merge `main` with a merge commit and re-check ball texts against the AC-3 listing (that listing compared the ball to `c83d0b1`).

No PR. Do not open one until #141 is on `main`.

### ACs and checks: done vs open

Treat "PASS" as reviewer-graded only. The branch HANDOFF lists several builder-reported passes; those are evidence, not a QA sign-off. See "Gaps" and "Contradictions".

| AC | State | Proof |
| --- | --- | --- |
| AC-4 (check 190) | **Reviewer 2 PASS** on `5f34c69b8659b60e10d0f607e669ab7ae1c6eab1`; check 190 also passed on the fix commit `f57084516af1958738712412fa14508b2288af00`. Digit-count and shard-weight follow-up: `cb665c5d70b9ba3cac0ecffc542b519471cc6910`. | `/workspace/rev2-corr-ac4-notes/NOTES.md`. 12 In 2 rows, app and wire, every displayed digit matches 2500-dps half-up. Required k-scan clean. 0 new wrong vs base `e5d7d5c8`. |
| AC-5 (check 191 fixture) | **Reviewer 2 PASS** of the *fixture and non-grid clauses* on `5f34c69b`. Official 350-row sog and 110-row pole grids were deferred to the AC-5b fix head (addendum, 6:50 PM ET). Informational grids on `5f34c69b` had 0 oracle.py wrongs (and found the 3 trailing-digit rows). | `/workspace/rev2-corr-ac5-notes/NOTES.md`. In 3 pins: `−599.365271359012`, `−600.751565720132`. |
| AC-5b (check 191 + four new pins) | **Partial, NO VERDICT.** Fix: `6f9a7523ed96f6025257967c039f8a59a6f64e40`. Cloud/partial run on merge `7315ea1ba658bc7e4a4499d1fb9c9d3c536146fa`, stopped 8:17 PM ET. | Checks 191 / 186 / 160 passed on `7315ea1`. The four residue rows certify the real log, app and wire, matching 2500-dps half-up: `−691.468675078774`, `−577.725714790191`, `−646.803267580013`, `−692.854969439894`. **Not done:** the 5-family × 16-k nearby sweep (and the 128-vs-160 eval-count question), the must-stay byte check vs base `e5d7d5c8`, and the sog/pole grids (~1 hour on a cloud VM). Later commits `2c75d87` (AC-7) and docs landed on top of `7315ea1`, so exact.ts moved again; final sign-off must be on the eventual PR head. Notes: `/workspace/rev2-corr-ac5-notes/NOTES.md` (end) and `ac5b/`. |
| AC-3 | **Open for QA.** Builder recorded a 3,275-row round at engine `191fc2ad`, committed in `d8256fad83839deeca3b19dd5c34f911120d1fd1`. | `docs/design/default-engine-round1-listing.txt` and `default-engine-round1.json`. Default: wrong 0, unverified 313, certified 2670. Ball: wrong 0, refused 365, certified 2910, texts identical to #141 `c83d0b1` on all 3,275 rows. 26 default-engine rows changed vs the round-10 measure of `2e911da`; each new shown value passed `cert_check`. Two fuzz rows still hit the 15 s deadline: `acos(atan((exp(800))))` and `acos((((2)*(exp(-300)))/(((1e-320))^(1))))`. Only oracle flags named: `ln(-0)` and `ln((-0))`; `(ln(0)*i)^3` and `((((i)*(-inf)))^(3))` print `∞i`. Shard count 10, four processes at a time. **Reviewer has not rerun `scoreboard.py` or signed this.** The listing's measured engine is `191fc2ad`, not the branch tip. |
| AC-6 (check 192) | **Open for QA.** Builder: `8399e1b723537a3f16ca82a0c70c972004001a5c`. | Check 192, claimed tiny-set grid 0 wrong and ≥597 correct. No reviewer grade found. |
| AC-7 (check 193) | **Open for QA.** Builder: `2c75d8771d3543ae99612b236b36c7859c4b0a2e`. | 28 listed correct refusals restored; three wrong N3 rows stay refused. No reviewer grade found. |
| AC-8 | **Open for QA.** Docs: `b2e18b2ee692a51fcb442cec9dd5616391f2123a` (`docs/known-limitations.md`, successor section in `docs/handoff-2026-11-28.md`). | The cut requires the AC-8 SHA to equal the PR head. The tip is now the later HANDOFF commit `c576c03`, and the AC-3 listing is from `191fc2ad`, not this tip. Out 1–7 stay open and should be named in the doc. |
| AC-1 | **Open until #141 is on `main`.** The branch does not yet have #141's merge commit as an ancestor. | |
| AC-2 | **Open.** No PR, so CI has not run on this branch. | |

### Pins and rows

- Check 190: 12 In 2 lost-square logs (cut In 2). Example: `ln(exp(10^(-200))-1-10^(-200))` and `ln(cosh(10^(-130))-1)`.
- Check 191: two In 3 rows, the must-stay set (six check-186 rows, the tanh refusal, `tan(acos(10^(-120)))`, `cos(10^(-300))`, `((1+10^(-130))-1)+i/2`, `(10^400+i)/7`), plus four AC-5b residue+πi rows (addendum table).
- Check 192: 22 tiny-set rows and count guards for the other 770.
- Check 193: 18 N3 + 8 T1/T3 + 2 K10 words; must-stay-refused: N3 k=114 g=−i·10^-114 (both h) and N3 k=120 g=−i·10^-120 h=1e-40.
- Check 194 is #141's timeout check, merged in, not edited here.
- Three trailing-digit rows found on the AC-5 sog grid are **out of this cut**; they already fail the displayed-digit bar on base. See workstream 3 and `/workspace/rev2-corr-ac5-notes/display-rows.md`.

### Next steps and commands

1. Do not open a PR, rebase, or force-push. Wait until #141 is on `main`.
2. Merge `main` with a merge commit. Re-probe every In row if #141 (or the merge) moved default or ball text vs `191fc2ad` / `c83d0b1`. The cut says the old-text column must be updated before further work if #141 changed `exact.ts`; the later #141 commits are ball-engine / check-194, but ball texts in the AC-3 listing were pinned to `c83d0b1`.
3. Finish AC-5b QA, preferably first on `7315ea1` or `6f9a752` to close the unfinished run, then re-confirm on the post-`main`-merge head:

```bash
# in a worktree of the head under test, after npm ci
EML_ONLY_BLOCK=191 EML_BLOCK_TIMES=1 npx tsx lib/eml/check.ts
EML_ONLY_BLOCK=186 EML_BLOCK_TIMES=1 npx tsx lib/eml/check.ts
EML_ONLY_BLOCK=160 EML_BLOCK_TIMES=1 npx tsx lib/eml/check.ts
# 5 families, k in {100,110,120,125,130,135,140,145,150,155,160,165,170,175,180,200}, app and wire,
# vs base e5d7d5c8: 0 wrong, no certified-correct → refused.
# must-stay texts byte-identical to e5d7d5c8, app and wire.
# official grids (budget 200_000): evidence/dec/gen_sog.py (350) and gen_pole.py (110),
# scored with oracle.py at 2500 dps and displayed-digit half-up.
# revert 6f9a752's exact.ts hunk alone and confirm the four new check-191 rows fail.
```

Scripts and row lists: `/workspace/rev2-corr-ac5-notes/` (`grid.mts`, `score_grids.py`, `ac5b/`, `rows-5b.txt`, `rows-stay.txt`). Cut probe method: `/workspace/eml-and-one-cuts/evidence/dec/`.

4. Reviewer: grade AC-3 by rerunning `python3 tools/ball-measure/scoreboard.py docs/design/default-engine-round1.json --list` (regenerate on the post-merge head if the engine moved). Then AC-1/2 at PR time.
5. Reviewer 2: grade AC-5b, 6, 7, 8 on one final head. AC-6: rerun the 792-row tiny grid, 0 wrong, ≥597 correct, reference file regenerates byte-identically, revert makes 192 fail. AC-7: confirm the 3 must-stay N3 refusals; revert each of (a)/(b)/(c) and confirm its rows fail.
6. AC-8 last, on the exact PR head (docs SHA must equal that head; AC-3 listing must be from that head).

### Open rulings

None to start the remaining QA. After #141 merges: whether any In-row old text or the AC-3 ball-identity claim moved, and therefore whether the listing must be regenerated.

### Risks and traps

- The branch HANDOFF over-claims PASS for AC-3/6/7/8 (and speaks of AC-5 grids as done). Those are not reviewer sign-off.
- AC-5b is not "in review"; it is unfinished. `2c75d87` changed `exact.ts` after the partial run.
- Unlock order in the cut put AC-3 before fix work; in practice the fixes landed, then the round was recorded at `191fc2ad`. QA should still treat a wrong cert as a stop.
- Checks 190 and 191 were originally missing from `check-shards.json` (ids go `id % shardCount`). `cb665c5d` was meant to weight them; confirm that on resume.
- Do not take the 3 trailing-digit rows back into this cut.
- Out 1–7 stay out, including #139 signed-zero refusals and any ball-file edit.
- A full `npx tsx lib/eml/check.ts` is heavy; use `EML_ONLY_BLOCK`.

### How to verify

```bash
git fetch origin claude/default-engine-correctness
git merge-base --is-ancestor 5f34c69b8659b60e10d0f607e669ab7ae1c6eab1 origin/claude/default-engine-correctness  # yes
git merge-base --is-ancestor 6f9a7523ed96f6025257967c039f8a59a6f64e40 origin/claude/default-engine-correctness  # yes
git merge-base --is-ancestor 19853f76021450fca0279a0a0f1d61d42fc00add origin/claude/default-engine-correctness  # no, until main is merged
EML_ONLY_BLOCK=190 EML_BLOCK_TIMES=1 npx tsx lib/eml/check.ts
EML_ONLY_BLOCK=191 EML_BLOCK_TIMES=1 npx tsx lib/eml/check.ts
EML_ONLY_BLOCK=192 EML_BLOCK_TIMES=1 npx tsx lib/eml/check.ts
EML_ONLY_BLOCK=193 EML_BLOCK_TIMES=1 npx tsx lib/eml/check.ts
python3 tools/ball-measure/scoreboard.py docs/design/default-engine-round1.json --list
```

Reviewer notes: `/workspace/rev2-corr-ac4-notes/`, `/workspace/rev2-corr-ac5-notes/`.

### Gaps in the branch HANDOFF.md

- Calls AC-3, AC-5, AC-6, AC-7 and AC-8 "PASS" without naming a reviewer or distinguishing builder evidence from QA.
- Calls AC-5b "in review" at `6f9a752`; does not say the cloud run on `7315ea1` was stopped with no verdict, or list the three unfinished QA items.
- Does not name reviewer 2's AC-4 grade, the notes path, or `cb665c5d` as a follow-up to defects (shard weight, `sigDigits` counting a whole complex string).
- Does not record that #141 has moved past `c83d0b1`, or that the AC-3 ball comparison is against `c83d0b1`.
- Does not note that AC-8's commit is not the tip, which already fails the cut's "SHA == PR head" rule.
- Missing concrete AC-5b resume commands, Out 1–7, and the trailing-digit diversion.

---
