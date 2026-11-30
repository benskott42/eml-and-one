# AC-5 handoff

#141 merged into main as f1378426bc2b430b8395828e7666cb1b5a9b4c57 (merge commit of 19853f76021450fca0279a0a0f1d61d42fc00add).

AC-5 is out of #141 and stays a follow-up. The 14 rows stay refused. This branch was not merged into `cursor/ball-engine-cut-0c04`.

## Done

- Meaning plumbing, `f5e72efecc183366191ba8187d08b69a3709fed8`. Merged into #141 as `afa85d6c30d912dc0edaadc76d07b80e188550e1`. Decides no rows.
- (b1) `ln(±∞ + iψ)`, `9c8a6c5b8b087222619920d346ba23261f69b95a`. Exact real ±∞, finite imag. `+∞` gives imag 0 (both signs when ψ is on neither side). `−∞` gives `+iπ` or `−iπ` by the strict side test, and refuses when ψ is on neither side. Exact ±0 imag stays on the old branch. A product or square root of an exact real ±∞ is decided on the word, because the gate walk was certifying the wrong sign.
- (b1) decides none of the 14 AC-5 rows. It does certify five rows that were `refused fail` in `docs/design/ball-engine-round10.json` at `2e911dac`: `asin(exp((0)))`, `(((-0)-(10^(-100)*i))+cos((10^(-100)*i)))`, `tan(((10^(-130))-tan((-0))))`, `((-0)-((0)+(exp(-1000))))`, `((i)-((3*pi/2)/(ln(0))))`. `cert_check` against mpmath found no genuine wrong on those, or on the other round-10 rows this change newly certifies. 135 already-certified infinity rows kept their text.

## Left

R, I, S, SR (and the ±0 subtraction), then the climb for rows 11 and 12. Row 9 still needs S on top of (b1).

## Evidence

- `EML_ONLY_BLOCK=181 npm run eml:check` after (b1): all passed. `tsc --noEmit` and `eslint --max-warnings=0 lib/eml/ball-engine.ts`: clean.
- The earlier `check_ac5.py` “0 false zeros” was the interval model, not the engine.
- Real engine, seed 1, `python3 /cursor/stores/bot/ac5/check_ac5.py --seed 1 --n 400`: 17012 cases, 503 exact-zero claims, 565 refusals, 0 timeouts, 0 errors, 0 false zeros. `RESULT: PASS`. Claims from `ballExactReport`.
- Seed 7 was stopped at wrap-up during wave 1 of 4. No false-zero count.

## Open

- C3c (asin) is on paper only. C3a is Probe13. Probe15 (`add_correct_toC'`, `sub_correct_toC'`) is not in this repo’s Lean.
- A few newly certified rows are mpmath `nan` or a division by zero (`unchecked` or oracle unavailable under the scoreboard). They are not counted as genuine wrongs. Examples: `((-0))^i` certifies ∞, `tan(inf/i)` certifies −i, `(ln(0)/0)*(inf+π/2)` certifies −∞.

## Next

Follow-up cut, rule R. Do not merge this branch into #141.

## Handoff index (2026-11-29)

## Rules that still hold

- Repo: `benskott42/eml-and-one`. Merge only through PRs with merge commits. Never rebase or force-push. Never touch Ben's `research-ideas` branch.
- Do not write product code from this index, and do not push to PR #141 (`cursor/ball-engine-cut-0c04`).
- Human gate on merge, spend, and external send. Soft-pass is forbidden: an AC is PASS only when the owning reviewer has graded it on a named SHA against the cut's "QA: pass if" line.
- Hard gate: 0 genuine wrong certificates over the 3,275-row corpus vs 2,500-digit mpmath. The only allowed oracle artifacts are `ln(-0)`, `ln((-0))`, `(ln(0)*i)^3` and `((i*(-inf)))^3`. Every displayed digit also has to match half-up rounding of that truth (a trailing-digit miss is a wrong cert even when `oracle.py` reports `wrong=0`). A ball containing 0 must never certify an exact 0.
- Scope lock (5:37 PM ET): In, Out and ACs are frozen; in-scope review fixes are allowed; grading is rolling and parallel.

## 4. #141 AC-5 follow-up (14 undecided rows)

### Goal and cut

This is stage-1 AC-5, removed from #141 at wrap-up (8:04 PM ET). The 14 undecided rows stay refused, which is sound. They should later certify through closed rules (R, I, S, SR, and a precision climb), with no snap, scrub, or "ball contains 0 ⇒ exact 0". After those rules land, the 9 AC-6 branch-refusal rows are re-tested; any that still refuse go to a further follow-up (Out 4, lowering templates). Dropping a bank or snapping is never allowed.

There is no separate dated follow-up cut yet (only the stage-1 cut's 8:04 PM ET change-control entry, plus this branch). Do not merge this branch into #141.

Theory: `/workspace/eml-and-one-cuts/ac5-identity-notes.md`, `/workspace/eml-and-one-cuts/2026-11-29-ball-engine-cut.md` (AC-5 / 7:02 and 8:04 entries), `/workspace/eml-and-one-cuts/check_ac5.py`.

### Branch, head, base

- Branch: `claude/141-ac5`
- Head: `426503cfebdc666a274d81cc2da3d64a35626421` ("Record the AC-5 handoff."), 8:06 PM ET.
- Meaning plumbing: `f5e72efecc183366191ba8187d08b69a3709fed8`, already merged into #141 as `afa85d6c30d912dc0edaadc76d07b80e188550e1`. Decides no rows.
- (b1): `9c8a6c5b8b087222619920d346ba23261f69b95a` ("Take the log of an exact real infinity with a finite imaginary part."), **only on this branch**, not on #141.
- Merge-base vs current #141: `afa85d6c`. vs `main`: `9c60a31`.

### ACs and checks: done vs open

- Plumbing: done, in #141.
- (b1): done on this branch only. Exact real ±∞, finite imag: `+∞` gives imag 0 (both signs when ψ is on neither side); `−∞` gives `+iπ` or `−iπ` by a strict side test, and refuses when ψ is on neither side. Exact ±0 imag stays on the old branch. A product or square root of an exact real ±∞ is decided on the word (the gate walk was certifying the wrong sign).
- (b1) **by itself certifies none of the 14 AC-5 rows.** Row 9 still needs S on top of (b1). It does certify five rows that were `refused fail` in `docs/design/ball-engine-round10.json` at `2e911dac`: `asin(exp((0)))`, `(((-0)-(10^(-100)*i))+cos((10^(-100)*i)))`, `tan(((10^(-130))-tan((-0))))`, `((-0)-((0)+(exp(-1000))))`, `((i)-((3*pi/2)/(ln(0))))`. `cert_check` found no genuine wrong on those or on other newly certified round-10 rows. 135 already-certified infinity rows kept their text.
- R, I, S, SR (and the ±0 subtraction): **not started.** Then the climb for rows 11 and 12.
- Suggested check id **195** — also suggested for the trailing-digit follow-up; pick a free id after rechecking every branch.
- False-zero: seed 1, `python3 /workspace/eml-and-one-cuts/check_ac5.py --seed 1 --n 400`: 17,012 cases, 503 exact-zero claims, 565 refusals, 0 timeouts, 0 errors, 0 false zeros. Claims from `ballExactReport`. Seed 7 was stopped during wave 1 of 4; no count. The earlier "0 false zeros" from the interval model is not an engine result.
- `EML_ONLY_BLOCK=181` after (b1): all passed. `tsc --noEmit` and eslint on `ball-engine.ts`: clean.
- Open theory: C3c (asin) is on paper only. C3a is Probe13. Probe15 (`add_correct_toC'`, `sub_correct_toC'`) is not in this repo's Lean.
- A few newly certified rows are mpmath `nan` or division by zero (scoreboard `unchecked`). Examples: `((-0))^i` certifies ∞, `tan(inf/i)` certifies −i, `(ln(0)/0)*(inf+π/2)` certifies −∞. Not counted as genuine wrongs; watch them.

### Pins and rows

13 unique expressions, 14 listing entries (the bare `(-5-10^(-300)*i)^0.5` form is duplicated in the listing). From `ac5-identity-notes.md` / `check_ac5.py`:

| # | source | rule still needed | prototype / truth |
| --- | --- | --- | --- |
| 1 | `asin(tanh((0.5)))` | S(asin) + R(asin) | `0.4803810791337294486`, Im exact 0 |
| 2 | `asin(tanh((e)))` | S(asin) | `1.4390113159636751272` |
| 3 | `sqrt(tan((3)))` | R(tan) | Re exact 0, Im `0.37755336453841568871` |
| 4 | `atanh(tan((1)))` | R(tan) | `0.76172622178133676045 − 1.5707963267948966192i` |
| 5 | `asin((((0.3))^(0.5)))` | S(asin) | `0.57963974036370429992` |
| 6 | `asin(ln((pi/2)))` | S(asin) | `0.46853842174450388305` |
| 7 | `asin((((0.2))^(1)))` | S(asin) | `0.20135792079033079146` |
| 8 | `((asin(((0.3)/(-1))))^(-1))` | S(asin) at the inner node | `−3.2819957646549149953`, Im exact 0 |
| 9 | `asin((((-1))^(-1)))` | (b1) done + S(asin) at t=−1 | `−1.5707963267948966192`, Im exact 0 |
| 10 | `asinh(atanh((-i)))` | I(atanh) then S(asin) | Re exact 0, Im `−0.90333911076651284736` |
| 11 | `(((-5-10^(-300)*i))^(0.5))` (×2 in the listing) | precision climb to 480 | `2.236…×10^{-301} − 2.236…i` |
| 12 | `(((((-5-10^(-300)*i))^(1)))^(0.5))` | same climb | same |
| 13 | `((((10^400))^(1))-asin((exp(-300))))` | SR + ±0 sub word | `1×10^400`, Im exact 0 |

The 9 AC-6 accepted refusals to re-test at the end (pinned spellings and reasons from `lib/eml/checks/194-ball-timeout-rows.ts` on #141):

1. `acos(sqrt((pi/6)))` — both log banks, θ and π−θ
2. `tanh(sqrt(tan((e))))` — log rectangle contains 0; also exceeds the branch cap
3. `acos(tanh((3)))` — both log banks, θ and π−θ
4. `acos(tanh((pi/2)))` — both log banks, θ and π−θ
5. `acosh(asinh(acosh((1e-50))))` — both enclosures exceed the branch cap
6. `acosh(tan((0.2)))` — both log banks, ±1.366671702818i
7. `acosh(tan((2)))` — both log banks, all four signs of ±1.41774970591 ± πi
8. `acos(atanh((0.5)))` — both log banks, θ and π−θ
9. `((10^(-130))+acosh(asinh((0.1))))` — both log banks, ±1.470795661217i; `10^(-130)` sits inside the real radius

Pins accept a later correct certificate as well as the refusal.

### Next steps and commands

```bash
# do not merge this branch into cursor/ball-engine-cut-0c04
git fetch origin claude/141-ac5
# start from 9c8a6c5 / this tip, after a follow-up cut names rule R as In
# implement R, then I, S, SR, then the climb
# false-zero, engine not the interval model:
python3 /workspace/eml-and-one-cuts/check_ac5.py --seed 1 --n 400
python3 /workspace/eml-and-one-cuts/check_ac5.py --seed 7 --n 400   # did not finish
python3 /workspace/eml-and-one-cuts/check_ac5.py --mutant          # must produce false zeros
EML_ONLY_BLOCK=181 EML_BLOCK_TIMES=1 npx tsx lib/eml/check.ts
# after the rules land, re-test the 9 refusals on that head (check 194).
```

The branch HANDOFF cites `/cursor/stores/bot/ac5/check_ac5.py`; that path is gone. Use `/workspace/eml-and-one-cuts/check_ac5.py`.

### Open rulings

- Check id (195 contested with trailing-digit).
- Confirm the standing order: do not merge this branch into #141.
- A dated follow-up cut for R/I/S/SR/climb (the 8:04 entry moved AC-5 out; it did not write the successor cut).

### Risks and traps

- Hard rule: never set an exact 0 because a ball contains 0. Exact 0 comes from a theorem on exact flags and strict inclusions.
- (b1) alone does not close the 14 rows. Do not treat the five newly certified fail-class rows as AC-5 progress.
- Newly certified nan / div-by-zero rows need an explicit policy when scoring.
- After #141 merges at `19853f7` or later, rebase is forbidden; merge `main` (and the later guard commits) in with a merge commit. The last #141 guard will interact with infinite operands; re-run the bound-variable batteries.

### How to verify

The 14 rows must still refuse on #141's head and on this branch until R/I/S/SR/climb land. After a rule lands: prototype values in the table must match 2500-dps mpmath on every displayed digit, false-zero seeds 1 and 7 stay at 0, the mutant still catches planted zeros, and check 181 / the 3,275-row ball gate stay at 0 genuine wrong.

Theorist results to read first: `/workspace/eml-and-one-cuts/ac5-conformance/results/fdb6d991/SUMMARY.md` and `c83d0b11/SUMMARY.md`.

### Gaps in the branch HANDOFF.md

- Does not put branch / head / merge-bases in the opening lines.
- Does not list the 14 rows, or point at `ac5-identity-notes.md` for R/I/S/SR.
- Does not mention the required re-test of the 9 AC-6 refusals.
- Check-script path is stale (`/cursor/stores/bot/ac5/…`).
- Does not flag the 195 collision, or the post-#141 leftover rows (determinate ∞, coverage lost at `x=−0`).

---
