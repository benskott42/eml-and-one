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
| **One part is an exact 0.** A real result's imaginary ball, or an imaginary result's real ball, contains 0 | 118 (88 real results, 30 imaginary) | `tan(pi/3)` = 1.7320508…, `atan(9)`, `asinh(sqrt(pi))`; `sinh(-i)` = −0.8414709…i, `(-1)^0.5` = `i`, `tanh(i)` | **F3, per part**: the other part prints its digits and this part shows "0 to N digits" (N is about 470). The real digits and the imaginary digits of these rows are not in doubt. That is a display rule, not a heuristic. An exact `+0` for that part needs rule 9 (table) or C2 |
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
