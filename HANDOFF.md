# AC-5 handoff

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
