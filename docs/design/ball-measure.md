# Measurement: ball arithmetic alone vs today's exact engine

Status: measurement only. The engine is unchanged. The harness is in [`tools/ball-measure/`](../../tools/ball-measure/). Base: `main` at `e4ed3da`. Run date: 2026-11-28.

**Recommendation: migrate in stages, but not yet.** The ball fixes every wrong certificate today's engine gave in this run (3 of 3), and it certifies 237 expressions that today refuses. As shipped in `lib/eml/exact-ball.ts`, though, it also certifies 13 false values. Today gave 3. Those 13 come from two holes, and both are already named in `ball-engine.md`. Close them first (stage 0 below), then run the §6 shadow.

## What was measured

For each expression, two runs:

- **Today:** `exactReport(compileExpression(src, {}))`, 80,000 nodes, 15 s deadline. "Certified" means not unverified and `singular === null`. A singular row, such as `ln(sin(1e-100)-1e-100)` shown as −∞, counts as not certified.
- **Ball, as is:** `ballEnclose` from `lib/eml/exact-ball.ts` at 120, then 240, then 480 digits. At each step the harness applies `provedByBalls`, copied verbatim from `exact.ts` because it is not exported; the only change is that the digit cap is the enclosure precision. The loop stops once every candidate proves the same value with at least 12 digits. Otherwise it doubles, and at 480 it refuses. If the candidates prove different values, it refuses at once. No snap, scrub or re-read was added.
- **Ball, pure:** the same, using a generated copy of `exact-ball.ts` in which `exactFromFacts()` is never called (`tools/ball-measure/pure.ts`). See finding 2 for why this variant exists.

The oracle is 2,500-digit mpmath, using `eval_mp` from `tools/fuzz/oracle.py` and its wrong-certificate rule: relative error above 1e-10, a part certified as 0 while the true part is above 1e-470 of the value, or a part off by more than 1e-10 of itself. Infinite parts must match in sign. Ball rows get a stricter extra test: the true value must lie inside one of the candidate rectangles (containment). mpmath has no −0. Rows with a literal `-0` are flagged, and each oracle disagreement on them was checked by hand.

### Corpora and coverage

| Corpus | As-is ball + today | Pure ball |
| --- | --- | --- |
| golden (`lib/eml/golden/golden.txt`) | 203 / 203 | 102 / 203 (shard 0 of 2 only) |
| fuzz (`tools/fuzz/generate.ts`, seeds 1–4, 750 each) | **2,750 / 3,000**: seed 1, shard 1/3 (250 rows) missing | about 2,206 / 3,000: shard 1/4 missing |
| open items (`tools/ball-measure/corpus.ts`: signed zeros, near-pole tan, x−1 square, `exp(x)−1−x`, `ln(sin(x)−x)`) | 72 / 72 | 72 / 72 |

The missing shards died when a session process ended, and there was no time to rerun them. The open-items doc was not found in the tree, so the 72 cases were written from the family names in the brief, plus the probe cases from the signed-zero branch.

## Counts

All rows, as-is ball against today:

| Corpus | Rows | Today certifies | Ball certifies | Both certify | …both correct | Ball refuses, today certifies (correct / wrong) | Ball certifies, today refuses | Neither | Today wrong certs | Ball wrong certs (genuine) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| golden | 203 | 150 | 178 | 139 | 138 | 11 (11 / 0) | 39 | 14 | 0 | 7 |
| fuzz | 2,750 | 2,137 | 1,991 | 1,804 | 1,803 | 333 (333 / 0) | 187 | 426 | 0 | 5 |
| open | 72 | 34 | 38 | 27 | 24 | 7 (7 / 0) | 11 | 27 | 3 | 1 |
| **all** | **3,025** | **2,321** | **2,207** | **1,970** | **1,965** | **351 (351 / 0)** | **237** | **467** | **3** | **13** |

"Ball certifies, today refuses" includes 77 rows today marks singular. Two open-item rows were "short": proved, but with fewer than 12 digits at 480 (`exp(1e-237)-1-1e-237`, which is `5×10^−475` to 2 digits). The 5 "both certify, not both correct" rows are today's 3 wrong certificates plus 2 the oracle cannot evaluate (a division by 0 and a NaN).

Pure ball against today, on the rows the pure run covered:

| Corpus | Rows | Today certifies | Pure certifies | Pure refuses, today certifies (all correct) | Pure certifies, today refuses | Pure wrong certs (genuine) |
| --- | --- | --- | --- | --- | --- | --- |
| golden (half) | 102 | — | 45 | 48 | 12 | 4 |
| fuzz (3/4) | 2,206 | — | 1,257 | 669 | 111 | 2 |
| open | 72 | 34 | 38 | 7 | 11 | 1 |
| all | 2,380 | 1,930 | 1,340 | 724 | 134 | 7 (all series shortcut) |

### Timing (ms per expression, compile excluded)

| Corpus | Today median | Today p95 | Ball median | Ball p95 | Pure median | Pure p95 |
| --- | --- | --- | --- | --- | --- | --- |
| golden | 1,278 | 8,928 | 669 | 2,722 | 1,888 | 9,521 |
| fuzz | 185 | 15,149 | 152 | 14,461 | 386 | 8,661 |
| open | 1,236 | 15,220 | 1,512 | 7,510 | 1,573 | 7,943 |
| all | 211 | 15,121 | 172 | 13,359 | 435 | 8,661 |

All three ran 7 to 14 processes in parallel on one 16-core machine, so the absolute times are inflated. Compare the columns with each other, not with the app. Both p95 values sit at the 15 s deadline: today timed out on 174 rows and the as-is ball on 60. The pure ball is 2–3× slower at the median because it rebuilds every literal from its gates.

## Finding 1: today's wrong certificates. The ball got all three right

- `((10^200+i)/(10^200-i)-1)*i`: today `−2×10^−200`, which drops the imaginary part `−2×10^−400`. The ball certifies `−2×10^−200 − 2×10^−400i`. This is the x−1 square; branch `x-minus-one-square` fixes it in today's engine.
- `10^200*(exp(1e-200)-1-1e-200)`: today `1×10^−120`, which is noise; the true value is `5×10^−201`. The ball certifies `5×10^−201`. It also certifies `10^400*(…)` = `0.5` and `10^399*(…)` = `0.05`, both refused today.
- `ln(exp(1e-200)-1-1e-200)`: today `−921.7272`, wrong in the 8th digit (true `−921.727184378178`). The ball is right.

Today also shows wrong digits that the 1e-10 oracle cannot see. `10^200*(exp(1e-100)-1-1e-100)` prints 86 digits, `0.4999…99667`, while the true value is `0.5000…0167`. The ball prints `0.5`.

The singular `ln(sin(x)−x)` family (today shows −∞) certifies correctly under the ball: `ln(sin(1e-100)-1e-100)` = `−692.567287367442 + 3.14159265359i`, and the same holds for `1e-160`, for `ln(1e-100-sin(1e-100))` and for `ln(tan(1e-100)-1e-100)`. `sin(1e-100)-1e-100` and `(sin(1e-100)-1e-100)*1e300`, refused today, are certified correctly.

## Finding 2: ball wrong certificates (every one)

Oracle artifacts, checked by hand and not counted: `ln(-0)` twice (−∞ + iπ is today's value too, and mpmath drops the sign of 0), `(ln(0)*i)^3` = `∞i` (mpmath returns 0 for `(−∞i)^3`; today shows the same `∞i`), and `sqrt(cos(3*pi/2))` = 0, where mpmath's own residue of the exact 0 is about `1e-1251`.

The genuine ones fall into two classes.

### 2a. Series shortcuts have no remainder (10 in the corpus; the 7 of them the pure run covered also fail there)

For a small argument, `library.ts` builds `sinh`, `sin`, `tan`, `artanh`, `arcsin` and others as a truncated series: for `sinh`, just `z` when `|z| < 1e-6`. The only record of this is the `seriesShortcut` side-table mark. `exact-ball.ts` reads no such mark, so it encloses the polynomial and not the function. The keys then cancel `sinh(z) − z` to an exact 0.

| Expression | Ball | True |
| --- | --- | --- |
| `sinh(1e-7)-1e-7` | `0` | `1.67×10^−22` |
| `sinh(5e-7)-5e-7` | `0` | `2.08×10^−20` |
| `sinh(1e-7*i)-1e-7*i` | `0` | `−1.67×10^−22 i` |
| `artanh(1e-7)-1e-7` | `0` | `3.33×10^−22` |
| `sin(1e-300)-1e-300` | `0` | `−1.67×10^−901` |
| `arcsin(1e-300)-1e-300` | `0` | `1.67×10^−901` |
| `ln(sinh(1e-100)-1e-100)` | `−∞` | `−692.567287367442` |
| `((10^400/10^400)*1e-320)/sinh(1e-50)` | `1×10^−270`, radius about 10^−390 | text right, rectangle misses the true value |
| `sinh(1e-50)^i` | text right | rectangle misses |
| `atanh(sqrt(1e-50))` | `1×10^−25` | rectangle misses |

Probes outside the corpus show the same class: `sinh(1e-7)` comes out as `1e-7 ± 3×10^−124` (true `1e-7 + 1.7×10^−22`), and `ln(sin(1e-250)-1e-250)` comes out as an exact `−∞`. This is ball-engine.md §3, "Series (B1/B2)": a shortcut must become a Taylor polynomial plus a signed remainder ball. Until it does, a ball must refuse any circuit that contains a shortcut node. With that structural refusal (the "shortcut refused" variant in `compare.py`, using the marks from `flags.ts`), the as-is ball has **0 genuine wrong certificates** and loses 105 certificates (2,102 left).

### 2b. Trusted builder facts and infinities (3 in the corpus, none in pure)

`exactFromFacts` (`exact-ball.ts:737-773`) turns `provenInteger`, `exactDecimalOf`, `exactRationalOf`, `angle` and `imaginaryUnit` into exact points at working precision. The design forbids exactly this (§2, `int` row: "a builder mark is not a rule"). A decimal fact is parsed at P = 120 and stays marked exact after rounding.

| Expression | Ball | True |
| --- | --- | --- |
| `asinh(acos(exp(-300)))+((0.5*10^300)+3*10^400)` | `0` | `3×10^400` |
| `ln(0)-(3*pi/2)` | `+∞` | `−∞` |
| `ln(0)-1` | `−∞i` | `−∞` (the live R2 bug; today refuses) |

Probes: `(0.5*10^300)+3*10^400` comes out as exactly `3e400` with radius 0. `1+((0.5*10^300)+3*10^400)` comes out as exact `0`. `ln(0)-3` and `ln(0)+1` come out as `−∞i`. The pure variant certifies none of these.

## Finding 3: what ball-only cannot decide, mapped to the closed rules

There are 351 rows where the as-is ball refuses and today certifies, and today's value is right on all 351. The reason is taken at the last precision tried:

| Class | Rows | Examples (today's value) | Closes with (ball-engine.md) |
| --- | --- | --- | --- |
| **One part is an exact 0.** A real result's imaginary ball, or an imaginary result's real ball, contains 0 | 118 (88 real results, 30 imaginary) | `tan(pi/3)` = 1.7320508…, `atan(9)`, `asinh(sqrt(pi))`; `sinh(-i)` = −0.8414709…i, `(-1)^0.5` = `i`, `tanh(i)` | **F3, per part**: the other part prints its digits and this part shows "|Re| < 10^−N" / "|Im| < 10^−N" (N is about 470). The real digits and the imaginary digits of these rows are not in doubt. That is a display rule, not a heuristic. An exact `+0` for that part needs rule 9 (table) or C2 |
| **Ball fails.** A log of a rectangle that contains 0 or meets the cut, an overflow, or an `acos`/`acosh` path through the cut | 168 | `acos(3*pi/2)` = 2.2318893i, `acosh(-i)`, `atanh(tanh(-i))`, `cos(sinh(exp(-300)))` = `1`, `(acosh(pi/4))^0.5` | **Rule 5** (`ln(+0) = −∞` only for the exact point), **rules 6–7** (exp and real infinities), **rule 8 / B4** (gate log of an exact negative real on the lower bank). Where the circuit's `ln 0` or cut is structural (every `acos`/`acosh` lowering), only the closed rules certify it |
| **Candidates differ.** The rectangle straddles the negative real axis, so the two log branches prove different values | 5 | `acosh(-2)` = 1.3169579 + 3.1415927i, `ln(-2-10^(-130)*i)`, `ln(-1+10^(-120)*i)+ln(-2+10^(-20)*i)`, `(-5-10^(-300)*i)^i` | **B4 / rule 8**. A point exactly on the cut (`acosh(-2)`) needs rule 8. A point `10^(−130)` below the cut needs more digits than 480 or the decade hint (§2, `decades`), not a rule |
| **Timed out** at 15 s | 60 | `acos(0.2)`, `acos(pi/6)`, `cosh(sin(i))`, `acosh(0.1)` | Speed, not soundness. The ball re-walks `acos`/`acosh` words three times. The §5 cache (node, precision, bindings, facts) and the decade hint address this |

**Integers.** No row needed an integer claim to print its 12 digits: `cos(sinh(exp(-300)))` = `1` fails through the cut, not through integrality. A ball never proves "= 1". The whole-number claims (`1+1`, `2*3`) are the C2/R1 table rows. Under the pure variant the same holds more sharply. 724 rows where today certifies are refused: 338 one-part-zero (F3), 277 fails (most are literals and `i` words that pass through `ln 0` and the cut), 87 imaginary-part-zero, 10 candidates-differ, both parts `exact0`, and 5 timeouts. Without `exactFromFacts`, every negative literal and every `i·c` must come from rules 2, 5–8 and the R1 table. That is why the pure ball certifies only 69% of what today certifies, against 95% for the as-is ball.

## Recommendation: migrate in stages, not yet

Ball arithmetic is the right core. On 3,025 expressions it agreed with today on 1,965 correct certificates. It fixed every wrong certificate today gave, without a single special case, and it certifies 237 values today refuses. Its median time is the same or better. It is not ready to switch, for two reasons:

1. **Soundness first (stage 0).** Before any shadow:
   - Give series-shortcut nodes a remainder ball (B1/B2, `ball-soundness.md` §5), or have the ball refuse any circuit that contains one. The refusal is one structural check and leaves 0 wrong certificates in this corpus.
   - Remove `exactFromFacts`, or restrict it to the closed rules of §3 recognized by shape.
   - Fix the infinity subtraction (R2): `ln(0) ± finite` must not produce `−∞i` or `+∞`.

   After stage 0, re-run `tools/ball-measure` with the missing shards. The bar is 0 genuine wrong certificates.
2. **Coverage needs the exact layer and F3 (stage 1).** The F3 per-part label recovers the 118 one-part-zero rows, and those rows are a display decision. The 168 fail rows and the pure variant's 277 need rules 2 and 5–8 and the R1 table. Ship those with the §6(a) shadow, and switch (§6(b)) only once the shadow certifies at least what today certifies on golden, minus the listed downgrades.

Today's engine is overcomplicated in the sense the user meant. Its 3 wrong certificates here, and each one the earlier rounds found, are heuristic snaps. The ball had no such failure in this run. Its failures are 2 missing pieces the design already specifies.

## Reproduce

```sh
sh tools/ball-measure/run-all.sh out        # as-is ball + today, all corpora (14 processes)
npx tsx tools/ball-measure/measure.ts --corpus golden --ball pure --no-today --json out/pure-golden.json
npx tsx tools/ball-measure/flags.ts --json out/flags.json
python tools/ball-measure/compare.py out/*.json --flags out/flags.json --pure out/pure-golden.json --md tables.md
```

`compare.py` needs `mpmath`. Set `PYTHONIOENCODING=utf-8` on Windows. It prints every table above and lists every row in each class.

## The flagged ball engine (2026-11-29)

Branch `claude/ball-engine`, base `fixes/open-items` at `861573b`. The engine is `lib/eml/ball-engine.ts` (the enclosure) and `lib/eml/ball-report.ts` (`ballExactReport`, which returns the `ExactReport` shape). `EML_ENGINE=ball` selects it in `reportNode` and `reportUnpacked`, so the checks, the golden harness and the wire child can run it. The worker request carries `engine`. On the screen the "Ball engine" switch beside the mode buttons selects it, per viewer in localStorage, default off; `?engine=ball` and `?engine=point` set the same switch. The default is still today's engine.

What the engine does, against `exact-ball.ts`, which today's engine still uses unchanged as a tie-breaker:

- **Stage 0, (2a):** a circuit holding a series shortcut, an unverified or exact-unsure node, or a NaN placeholder is refused by structure before any arithmetic. Series shortcuts get no remainder ball yet.
- **Stage 0, (2b):** `exactFromFacts` is gone. Two facts are read, because they say what the circuit stands for rather than claim a value: a marked exact integer, whose gates or `int:` leaf are a lossy carrier, and a remembered beside-sum, whose gates hold only the huge operand. Today's walk reads both the same way. The exp(+∞ + iθ) 10^(−15) snap is gone: a part is an exact 0 only on an exact axis angle, ±∞ only when its interval excludes 0, and is otherwise refused. That closes `ln(0)-1` → −∞i and `ln(0)-(3*pi/2)` → +∞.
- **Exact points, by closed rules only:**
  - The literal `inf` is the exact real infinity (rule 7).
  - The i, π and iπ words of `best-known.json` are recognized token by token. Their values are proved in `formal/lean/Eml/AppAsin.lean` (`pushes_i`, `pushes_pi`, `pushes_ipi`). This is the structural recognition §6 allows.
  - Two exact finite points subtract exactly when the result fits in P digits (rule 9).
  - A key that is an integer combination of leaf atoms only is that exact number. Keys are sound, so `e − (e − 2)` with key 2·[1] is 2.
- **Other changes from the as-is ball:**
  - atan2 is decimal.js's at 12 guard digits; the float-seeded path is excluded (B6).
  - Large trig angles reduce with π carried past the angle's integer digits.
  - The principal-strip test (`κ = 0`) compares at working precision. A 20-digit lower bound of π refused π − 10^(−120), which lost every exact 0 behind the cut.
- **Decision:**
  - Precisions 120, 240 and 480.
  - A part is printed only when both ends of the union of the candidates' intervals print the same text. Rounding is monotone, so every point in between prints it too.
  - A part that contains 0 is held for one doubling, then shown as "|Re| < 10^−N" / "|Im| < 10^−N", with N read from the exponent of the upper bound. It is never a bare 0. A float log10 overstated N by one: `asinh(atan(10^(-100)*i))` claimed `< 10^−100` for 1.0…05×10^−100, and that is fixed.
  - No snaps, scrubs, gap retries or re-reads.

### Scoreboard, round 3

Today's engine at `861573b`; the ball at `c7e5151` plus the scoreboard fixes. Corpus: golden (203), fuzz seeds 1–4 × 750 (3,000; nothing missing this time), open items (72). Oracle: 2,500-digit mpmath via `tools/fuzz/oracle.py`. Today's "undefined" is its refusal of an indeterminate form, not a value, and is not counted as a certificate. 16 processes ran in parallel on one machine, so the times are inflated. Compare the columns with each other.

| Corpus | Rows | Ball wrong | Today wrong | …ball fixes | Ball refuses, today right | Ball certifies, today refuses | Today median / p95 ms | Ball median / p95 ms |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| golden | 203 | **0** | 0 | — | 11 | 10 | 1245 / 12971 | 678 / 2252 |
| fuzz | 3000 | **0** | 0 | — | 211 | 99 | 68 / 7368 | 172 / 6868 |
| open | 72 | **0** | 1 | 1 | 0 | 7 | 372 / 14479 | 953 / 5482 |
| all | 3275 | **0** | 1 | 1 | 222 | 116 | 80 / 8578 | 181 / 6407 |

The oracle flags 4 ball rows. All are oracle artifacts, checked by hand:

- `ln(-0)` and `ln((-0))` are −∞ + iπ. mpmath has no −0, and `check.ts` locks this value for today.
- `(ln(0)*i)^3` and `((i*(-inf)))^3` are ∞i. mpmath returns 0, and today prints ∞i too.

Today's one wrong value, `ln(exp(1e-200)-1-1e-200)` (−921.7272, wrong in the 8th digit), is right under the ball. The two rows from the first measurement that `fixes/open-items` fixed (the x−1 square and `10^200*(exp(1e-200)-1-1e-200)`) are right under both engines.

Rounds, all corpora:

| Round | Change | Ball wrong | Ball refuses, today right | Ball median / p95 ms |
| --- | --- | --- | --- | --- |
| 1 | stage 0 alone | 0 (1 false alarm: a true bound) | 1,094 | 953 / 11,715 (heavy load, today ran beside it) |
| 2 | i, π, iπ words; bounds from 240 digits | 1 (the log10 bound, fixed) | 448 | 183 / 7,441 |
| 3 | inf literal; working-precision strip; exact sums; leaf keys | 0 | 222 | 181 / 6,407 |
| 4 | exact products and quotients of exact points | 0 | 224 (fail 111, timeouts 18) | 221 / 8,350 |
| 5 | exact rational π coefficients; exp(ln Z + Σ cₖ ln rₖ) = Z·R | 0 | 204 (fail 93) | 212 / 5,997 |
| 6 | Z·R only sharpens parts of the generic exp (its part keys survive) | 0 | 179 (fail 72) | 204 / 5,794 |
| 7 | series shortcuts as remainder balls; the leading-term fold fix | 0 | 143 (shortcut 35, fail 78) | 188 / 5,024 |
| 8 | the compiler's operation words applied directly (Lean-proved) | 0 | 128 (fail 16, timeouts 54) | 535 / 8,826 |
| 9 | structural-id matching; the plain gate walk as a second enclosure | 0 | 95 (fail 11, timeouts 29) | 254 / 6,519 |
| 10 | merged helpers, then the non-finite operand guard on `fdb6d991` | 0 | 40 (undecided 22, fail 10, series 6, nonfinite 2) | 37 / 128 |
| 12 | both engines, 3,275 rows, on `d5f4072` (engine tree identical at `ec1fb9c`) | 0 | 0 | 40 / 145 |

Round 10 is `docs/design/ball-engine-round10-listing.txt`, from `docs/design/ball-engine-round10.json` (3,275 rows, none missing), measured on this commit: `fdb6d991` plus the non-finite operand guard. The paragraph and the shadow below are that run. They are historical: the default exact engine has been the ball since PR #149 (v1.1.0). On the round-10 commit, ball genuine wrong was 0. The only oracle-flagged ball rows were the four artifacts `ln(-0)`, `ln((-0))`, `(ln(0)*i)^3` and `((i*(-inf)))^3`. Today's one wrong certificate on that commit was `ln(exp(1e-200)-1-1e-200)`. The run was eight fuzz shards of 375, four at a time, plus golden and open, both engines, 15 s inside one process. This machine has 4 CPUs. A 16-way run on it manufactured timeouts, so `run-engine.sh`'s 16 processes were not used, and the round-1 today JSON is not in the repo.

### Shadow run (AC-8)

Historical, the same run as the round-10 listing above. At `fdb6d991`, `defaultExactEngine()` still returned `"point"`.

One run of both engines over golden, fuzz and open.

| | |
| --- | --- |
| Ball genuine wrong | 0 (only the four artifacts above are oracle-flagged) |
| Ball refuses, today right | 40, 1.2% of 3,275 |
| Ball certifies, today refuses | 129 |
| Today median / p95 ms | 27 / 2,748 |
| Ball median / p95 ms | 37 / 128 |

### The remaining refusal gap, by class

Counts are from round 3, with round 6 in parentheses where it differs. Round 6's total is 179 rows (5.5%): series shortcut 76, enclosure fail 72, timed out 13, undecided 13, unverified 5. Round 6's wrong-certificate count is still 0; the oracle flags the same four artifacts listed above.

| Class | Rows | Examples (today's value, all correct) | Closes with |
| --- | --- | --- | --- |
| Enclosure fail: a log of a rectangle that contains 0 | 120 (11 in round 9) | `acos(3*pi/2)`, `acosh(-i)`, `acosh(pi/4)^0.5`, `atanh(tanh(-i))` | Mostly acos/acosh lowerings. Round 4's exact products closed 9. In the rest (traced on `acosh(pi/6)`), the ln of a negative real whose imaginary part is a ball around 0, not an exact 0, straddles the cut. Its two candidates lose their keys, and a later cancellation the circuit means to be exactly 0 can no longer be proved. That imaginary part is an angle that should be an exact multiple of π: π comes in as `q = 1`, but `pi/6` and `i·pi/6` go through the product path, which does not carry `q`. Rounds 5 and 6 carry `q` (now an exact rational) and exact zeros through exp(ln Z + Σ cₖ ln rₖ) = Z·R. That is how sqrt of a negative real lowers, so `acosh(pi/6)`, `acos(3*pi/2)` and `acosh(0.1)` now certify. Still open: `acosh(-i)`, `atanh(tanh(-i))`, `cos((-1)^0.5)`, `acosh(asinh(pi))`. Traced on `acosh(-i)`: one gate's imaginary part is π/2 only through a transcendental identity (an arctangent sum), which keys cannot see. Its cos is then a ball around 0, and a later ln fails. The failing gates sit inside the arithmetic words (add, sub, mul, div, sqrt), which route through ln 0 and exp(±∞).

Rounds 8 and 9 recognize those words by shape and apply the operation directly to the operands' balls; the words' own gates are not walked. The words are `APP_WORDS` and `APP_SUB_WORD` from `lib/eml/export.ts`, which `scripts/lean-bridge-check.ts` pins token for token to the Lean lists. Lean proves what each computes for finite operands, in `AppOps.lean` and `AppSub.lean`:

- add, sub, sq, sqrt (principal), mulTwo, divTwo and twoMul are exact.
- mul, div (divisor ≠ 0), neg and inv (operand ≠ 0) are exact up to the sign of a zero, so an exact-0 part is carried as both +0 and −0.
- ln is left to its gates, whose keys the product rules read.

Matching uses interned structural ids, so it is exact and costs O(1) on each word's hole-free subtrees. Some circuits still need the keys the gate walk builds inside the words, so the report tries that walk second. The class went from 78 to 11. |
| Series shortcut | 76 (35) | `sin(1e-320)`, `sinh(1e-240)`, `tanh(1e-400)`, `atanh(exp(-1000))`, `cos(sinh(exp(-300)))` | Round 7 reads the builder's `seriesErrorExp` as a remainder. The builder carries it through sums, products, quotients and folds, and each site sets it from ⌈3·log10|z|⌉ (odd series, tail under \|z\|³/3·1/(1−\|z\|²)) or 2d+2 (exp−1, ln(1+x), √(1+x)−1). A node with that mark is widened by 10^(e+1) and gets a fresh key. The leading-term shortcut (\|x\| ≤ 10^(−241), the node is its own argument) widens by \|x\|³. Still refused: POLY, WIDE, cos−1, the arcsin polynomial, and the large-argument asymptotic, which carry no bound. While doing this I found a builder hole in both engines: `(sin(1e-300)+1)-(1e-300+1)`, and the same with tan and atan, folded to a literal 0 and printed an exact 0 for −1.67×10^−901. `84467fa` records the leading-term tail on the shortcut, so the fold keeps it; check 182 covers this. |
| Undecided: candidates differ, or loose at 480 | 14 (13) | `asin(0.3^0.5)`, `asin(tanh(e))`, `(-5-10^(-300)*i)^0.5` | B4. An asin lowering whose log meets the cut, and a point 10^(−300) below the cut, which needs more than 480 digits. Traced on `asin(tanh(0.5))` (round 9): a real part that is exactly 0 by construction is already a ball several gates up (node 255, a generic gate). Through a product with iπ (node 263), it leaves an imaginary ball around 0 on −109.8, so the log takes both banks and the result has candidates ±0.48. Closing it means finding the first gate that loses that exact 0 in each lowering (tanh, asin), and giving that gate's shape a rule. |
| Timed out (15 s, under load) | 7 (29 in round 9: two enclosures on a refusal) | acos/acosh words | The §5 cache, and the speed of the 480 pass. |
| Unverified mark | 5 (7 in round 9) | `asinh(exp(-1000))`, `acos(exp(-1000))` | Builder marks: arcsin of \|z\| < 10^(−60) (asinh and acos go through it). The commit after round 9 records the dropped tail of `arcsinSeries` (under 2·\|z\|^(2·terms+3)) as a series error instead; check 183 covers it. Probes: `asinh(exp(-1000))`, `asinh(1e-240)`, `asinh(1e-290)`, `acos(exp(-1000))` and the `acos(10^-236·(1+i))` product now certify with today's values. Not yet scored in a full round. |

### Per-part display (round 7, 2026-11-29)

Branch `claude/ball-display-dc7847` on round 6. No engine change: the report now carries each part (`parts`), the text puts a bound beside digits in its place in the sum, the worker and the in-process fallback post one `exactPayload`, and the screen has the switch. Same corpus and oracle; 16 processes in parallel.

| Corpus | Rows | Ball wrong | Ball refuses, today right | Ball certifies, today refuses | One part digits, other "|Re| < 10^−N" / "|Im| < 10^−N" | Whole value "|Re| < 10^−N" / "|Im| < 10^−N" |
| --- | --- | --- | --- | --- | --- | --- |
| golden | 203 | 0 (1 artifact) | 8 | 31 | 9 | 0 |
| fuzz | 3000 | 0 (2 artifacts) | 171 | 117 | 250 | 7 |
| open | 72 | 0 (1 artifact) | 0 | 10 | 10 | 0 |
| all | 3275 | **0** | 179 | 158 | **269** (186 real results with an imaginary bound, 83 imaginary results with a real bound) | 7 |

The four flagged rows are the oracle artifacts listed under round 3 (`ln(-0)`, `ln((-0))`, `(ln(0)*i)^3`, `((i*(-inf)))^3`). No bound missed its true part, and no bound printed as a bare 0. The 269 rows are the one-part-zero class (118 under the as-is ball, more now that rounds 2–6 decide more rows): a whole-value rule would refuse every one of them, and before this round their text dropped the bound part, so `sinh(-i)` read as a bare imaginary number.

### Recommendation: when the default can switch

This was the bar before the flip. Round 11, below, is the run that met it, and the default exact engine has been the ball since v1.1.0 (PR #149, `ca2c921`). The list is the record of what the flip required. It is not a recommendation to wait.

At the time of this section the ball engine was an opt-in (`?engine=ball`, `EML_ENGINE=ball`) and a CI shadow. Over the 3,275-row corpus it made 0 wrong certificates on that measurement and fixed today's one wrong value. Today's engine on this base also made 0 genuine wrong certificates here, since `fixes/open-items` closed the earlier three. The default was to switch when all of these held:

1. **The gap is closed or listed.** After round 9 the ball refuses 95 rows today certifies correctly (2.9%): series shortcuts with no bound 35, timeouts 29, undecided 13, enclosure fails 11, unverified 7. The ball also certifies 142 rows today refuses. When "ball refuses, today right" is under about 1% of the corpus and every remaining row is a §6 listed downgrade, the screen loses nothing it should keep.
2. **Shadow in CI.** Run `EML_ENGINE=ball` over the golden harness, in process and `--wire`, with check 180 (open items) and check 181 (design rows) as gates. Then run the fuzz scoreboard each release, with 0 ball wrong certificates as the bar.
3. **Display for bounds.** Done for the opt-in. The report carries each part (`parts`: digits, an exact point, or a bound; `lib/eml/exact-parts.ts`), the worker posts the same `exactPayload` the in-process fallback builds, and the screen shows a bound beside digits in its place in the sum: `tan(pi/3)` is `1.732050807569 + (|Im| < 10^−232)`, `sinh(-i)` is `(|Re| < 10^−236) − 0.841470984808i`. The note adds `|Im| < 10^−232, not proved 0`, the inspector lists each part with a Copy value button, and a float reading inside the bound is not flagged as differing. §6(b)'s README rewording ships with the default switch.
4. **Speed.** The ball's median is about twice today's, because a real result whose imaginary part is a ball pays a 240-digit pass, but its p95 is lower. That is acceptable for the worker. The 480 pass on acos/acosh words is where the §5 cache pays.

### Round 11 (2026-11-30, `main` @ `2f4d5ae`, pre-flip gate)

Full 3,275-row pre-flip gate (`golden` 203 + `fuzz` 3,000 + `open` 72) immediately prior to switching `defaultExactEngine()` to `"ball"` in `v1.1.0`:

| | |
| --- | --- |
| Ball genuine wrong | **0** (only the 4 known mpmath oracle artifacts: `ln(-0)`, `ln((-0))`, `(ln(0)*i)^3`, `((i*(-inf)))^3`) |
| Ball refuses, today right | **2** / 3,275 (0.06%): `((inf)-(ln(0)))` and `(((i)+(pi/2))/((inf)-(ln(0))))` (closed post-v1.1.0 in check 200) |
| Ball certifies, today refuses | **143** |
| Ball timeouts (15 s) | **0** |
| Today median / p95 ms | 49 / 5,133 |
| Ball median / p95 ms | **41 / 140** |

The default exact engine switched to `"ball"` in `v1.1.0` (`ca2c921`).

### Round 12 (2026-12-01, engine `925187c`)

Both engines, 3,275 rows (golden 203 + fuzz seeds 1–4 × 750 + open 72), none missing. Remeasured on `925187c3cb0ddecadcf79a5ffc3159c975091e1b` for AC-8: 16 shards of `measure.ts --ball engine`, 4 at a time (4 CPUs). Listing: `docs/design/ball-engine-round12-listing.txt`. JSON: `docs/design/ball-engine-round12.json`.

| | |
| --- | --- |
| Ball genuine wrong | **0** (literal −0 column: `ln(-0)`, `ln((-0))`. `(ln(0)*i)^3` and `((((i)*(-inf)))^(3))` are unchecked under mpmath 1.4.1, which returns nan; an older mpmath returned 0 and counted them in the Ball wrong column. The four are the allowed artifacts either way.) |
| Ball refuses, point right | **0** |
| Ball certifies, point refuses | **137** |
| Point median / p95 ms | 31 / 3,291 |
| Ball median / p95 ms | 34 / 119 |

Ball says less than point, both certified:

| Class | Rows | What the ball prints |
| --- | --- | --- |
| W1 | 42 | a `|Re| < 10^−N` / `|Im| < 10^−N` bound where point prints a nonzero digit |
| W2 | 56 | a bound whose 2,500-digit oracle value is at most 10^−1000 (`ZERO_ABS`), not point's printed 0 |
| W3 | 10 | 1–3 fewer printed digits of a long expansion. Both engines certify and the ball has no bound |

W1 ∩ W2 = 0. `tools/ball-measure/gap.py` (mpmath 1.4.1) prints these three counts on the round-12 JSON. W2 uses the 2,500-digit oracle: a bound part whose absolute value is at most `ZERO_ABS` (10^−1000), not point's printed 0. The 10 W3 rows are named in the listing; `sinh` and `cosh` of `ln(-2±10^−20 i)` are the two that are 3 digits shorter.

```sh
# 16 shards, concurrency 4. Engine SHA 925187c3cb0ddecadcf79a5ffc3159c975091e1b.
{
echo "--corpus open --json $O/open.json"
for k in 0 1 2; do echo "--corpus golden --shard $k/3 --json $O/golden-$k.json"; done
for s in 1 2 3 4; do for k in 0 1 2; do echo "--corpus fuzz --seeds $s --count 750 --shard $k/3 --json $O/fuzz-s$s-$k.json"; done; done
} | xargs -P 4 -L 1 sh -c 'npx tsx tools/ball-measure/measure.ts --ball engine "$@" > "$(echo "$@" | sed "s/.*--json //").log" 2>&1' _
# mpmath==1.4.1
PYTHONIOENCODING=utf-8 python3 tools/ball-measure/scoreboard.py docs/design/ball-engine-round12.json --list
python3 tools/ball-measure/gap.py docs/design/ball-engine-round12.json
```

Remeasured on `957d4f7` (ball column only; the point column and the listing are the 2026-12-01 run): W1 0, W2 2, W3 10 on `docs/design/ball-engine-round12.json`. On the 1.3.0 head the same remeasure was W1 1, W2 2, W3 10; W1 closed when `((1+10^-500)-1)+i/2` certified the exact decimal (check 270). The table above is the original 2026-12-01 result.

### Reproduce

```sh
sh tools/ball-measure/run-engine.sh out                 # today + ball engine, all corpora, 16 processes
sh tools/ball-measure/run-engine.sh out2 --no-today     # ball only
PYTHONIOENCODING=utf-8 python tools/ball-measure/scoreboard.py out2/*.json --today "$(ls out/*.json | paste -sd,)" --list
```
