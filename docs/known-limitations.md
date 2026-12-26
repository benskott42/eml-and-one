# Known limitations

This is the final list for v1. The long history of fixes, refusals that were later recovered, and
measurement listings is in [history/known-limitations-history.md](history/known-limitations-history.md).
For a plain-language account of what the answers mean, see [what-is-certified.md](what-is-certified.md).

## What the calculator guarantees

- **Exact mode is built so that a certified value is never wrong.** That is the target and the
  design rule, and it is tested, not proved: the weekly fuzz compares every certified finite value
  with 2,500-digit mpmath, and the last recorded release gate (v1.8.0, `33dd5647`, pre-release
  fuzz on `4e232270`) found 0 wrong certified values. Lean proves the algorithms and the circuits, not the
  TypeScript code ([verification.md](verification.md)).
- **A refusal is never a wrong answer.** When exact mode cannot prove a value it prints
  "couldn't verify" and no number. A refusal can be too strict (a correct value left unprinted);
  that is a limitation, not an error.
- **A part that cannot be told from 0 is shown as a bound** (`|Re| < 10^−N` or
  `|Im| < 10^−N`, meaning |part| < 10^(−N)), never as a bare `0`, unless the circuit proves it is exactly 0.
- **Only the ball engine exists.** Exact mode runs one engine (`lib/eml/ball-report.ts`). The
  legacy point engine was removed and check 216 fails if it returns.

## Float mode is not certified

Float is a hardware (IEEE double) view of the same gates. It is not patched toward the exact
value, and nothing in it is certified.

- It compares each component with the exact value at the 12 digits on screen and flags a
  disagreement. The threshold is a relative error of about 5×10^(−12) (`lib/eml/float-bound.ts`);
  a smaller error is not flagged. A float that drops a component the exact value has is flagged.
- Doubles overflow near 10^308 and underflow below about 10^(−324). `-5e-801` is `−0` in float and
  `−5×10^−801` in exact (golden corpus row `-5e-801`, noted `underflowed,differs-from-exact`).
- When the two disagree, the float stays on screen and the exact value is shown beside it; the
  exact one is the answer.

## Refused on purpose

Each class below says "couldn't verify" (the examples were each run on this release).

- **Indeterminate values:** `inf-inf`, `0*ln(0)`, `0^i`. A NaN-valued result is never certified.
- **A pole or an infinity with no followed direction:** `tan(pi/2)`, `1/(i-i)`,
  `exp(ln(-inf))`, `(2+0*i)/atan(-exp(800))`.
- **Overflow past the number range:** `exp(1e1000)`, `10^(1e20)`.
- **A saturated `tanh` whose 12-digit display would be ±1:** `tanh(10^20)`,
  `tanh(10^300)`. The value is not ±1, so printing 1 would be wrong. The tails
  `1-tanh(10^100)`, `tanh(10^20)-1`, `exp(-10^20)` and `1/cosh(10^50)` are
  certified scientific values (check 335), never 0.
- **A sign of zero that the calculator does not follow.** Typed input follows C99 Annex G where
  it can (`sqrt(-4-0*i)` is `−2i`; `acos(acos(0))` is `−1.023227478548i`, `acos(acos(0+0*i))`
  is `+1.023227478548i`; checks 265, 283, 310, 313). Where a route would need a zero sign it does
  not keep (for example a power whose exponent only reads as a whole number, `(0*i)^2.0`), it
  refuses instead of guessing.
- **A word that would read the other bank of a cut.** A pasted or loaded word is its gates, and
  the gates take the principal `ln` of an exact value. The calculator withholds the copy of a word
  (and a share link) where its gates would read a different bank, or a different value, from the
  typed circuit: results that rest on a series shortcut, on a zero sign only the typed circuit
  knows, or on an overflowed value past float range (check 268 for the series case).
- **A read that runs out of budget or time** is refused, never certified from a partial result
  (check 113).

## Inherent limits

- **Digits.** Exact mode works at 120, 240, then 480 digits, plus one wider read at 960
  (`BALL_LADDER` and `WIDE_PRECISION` in `lib/eml/ball-report.ts`). Its exact Gaussian-rational
  lane handles up to 1200 digits in a part (`GAUSSIAN_DIGITS_MAX`, `lib/eml/facts.ts`). A cancellation
  that exposes digits past those limits is a bound or a refusal.
- **Tiny series.** Near-zero results such as `cos(10^(−3000)) − 1` are certified from a Taylor series
  with a proved remainder (checks 266, 308). A further cancellation that exposes a term the series
  does not keep reads a bound or is refused.
- **Minimality is not provable for most records.** 0, −1, 2, +iπ (on the lower cut), −2, ln 2, −e,
  1/e, e + 1, and e² are proved minimal ([minimality.md](minimality.md)); every other length in the
  README is the shortest known, not a proved minimum. Two K 25 programs for −2 without ln 0
  stay undecided because no enclosure reaches their phase. The computer-assisted minimality
  proofs are machine-checked in Lean only for the cases listed in
  [verification.md](verification.md).
- **Signed zeros are not followed everywhere.** An imaginary zero over an infinity, a quotient by
  `i-i`, and several loaded-word cuts are refused rather than given a sign.
- **The search is partial.** The constant search does not merge circuits by value; the fast suite
  stops at K 21 (K 23 without ln 0); `npm run eml:golf` runs K 35 ([golf-k35.md](golf-k35.md)).
  Longer words come from `tools/emlsearch` ([search-k41.md](search-k41.md)).

## Inverse functions on a real cut

For a real argument outside the real domain, typed input follows C99 Annex G with a `+0`
imaginary part: `arccos(2)` is `−1.316957896925i`, `arcsin(2)` is `1.570796326795 + 1.316957896925i`,
and `atanh(2)` is `0.549306144334 + 1.570796326795i`. mpmath (1.4.1) takes the other bank for all
three (`acos(2)` is `+1.317i`, `asin(2)` is `1.5708 − 1.317i`, `atanh(2)` is `0.5493 − 1.5708i`), so a
side-by-side with mpmath on those cuts differs by the bank, not by a wrong value. With an explicit
`−0*i`, `atanh(2-0*i)` reads the lower bank (`0.549306144334 − 1.570796326795i`).
