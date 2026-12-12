# Known limitations

This is the v1 list of what is unfinished. None of it blocks the calculator. 0 at K 7, −1 at K 15 (using ln 0) and at K 17 (without ln 0), 2 at K 19, +iπ at K 21 (K 23 without ln 0), and −2 at K 25 (using ln 0) are proved minimal. Without ln 0, every K 25 program but two is excluded as −2. ln 2 at K 25, −e at K 17 (K 23 without ln 0), 1/e at K 17 (K 19 without ln 0), e + 1 at K 19 (K 21 without ln 0), and e² at K 21 are proved minimal as well. The last K 23 word for ln 2 is excluded by the phase deep.py computes in that same `decide.py --word` run. The proof is computer-assisted and is summarized in [docs/minimality.md](minimality.md). Every other length here is shortest known. A record that uses ln 0 = −∞ says so. No claim in this release depends on Schanuel's conjecture. A later identity that does will say so in the same place as the claim.

## Records

−iπ at K 45, 4, 2/3, −1/3, −3, and both 1/3 words are stored in `best-known.json`. −iπ at K 45 is not the K 21 word: that word is +iπ on this cut and −iπ under the principal log. −iπ at K 47 does not use ln 0. −iπ at K 45 and 1/3 at K 35 use ln 0 = −∞. 1/3 at K 37 does not. None of those lengths is proven minimal.

Scaled variable subtraction is K 565 and scaled variable addition is K 655. Both are the current constructions, shortest known, and both depend on ln 0 = −∞. Neither is proven minimal. +iπ at K 21, and at K 23 without ln 0, is proved minimal (tools/minimality/decide.py --open). −2 at K 25 with ln 0 is proved minimal (decide.py --open --deep: the tower programs that turn on a phase take tools/minimality/deep.py, runs of up to 5.5 million bits, the whole run takes about 80 minutes). CI re-checks that claim as `decide.py --word 111111E1EEEE11E1E1EEE11EE --upto 23 --expect -2`. Without ln 0, −2 at K 27 is shortest known, and that K 25 scan is not a CI step: 2 K 25 programs remain undecided, exp(exp(exp(T4/z))) and exp(exp(T5/z)) (words `11E1E1111E1E1EEEE1E1E1E1E` and `11E1E1E1111E1E1EEEE1E1E1E`). Each is −2 only if the phase of a tower of towers, such as Im exp(T4/z) mod 2π, is within 10^(−1000) of ±π/2, and no enclosure reaches that phase. The other 16 that were undecided are excluded.

Phase-free infinities do not make subtraction or addition work at b = 0. sub(5, 0) and add(5, 0) are NaN in that model. b = 0 needs a directed infinity. artanh of a real greater than 1 follows C99 catanh with a +0 imaginary part: ½ ln|(1+x)/(1−x)| + iπ/2 (mpmath's atanh takes the other bank).

## Float

Float is a hardware view of the same gates. It is not patched toward the exact value. The screen compares the real and imaginary parts separately. With 12 digits shown, a relative error of about 5×10^(−12) or larger on either component is flagged, and so is a component that float dropped. Within one working precision, a residual smaller than about 10^(−(digits−8)) relative to its operands is treated as 0. That precision starts at 120 digits and rises, up to 480, when the rounding would hide a value. It is not a fixed snap at 10^(−112). A power of ten with a proven integer exponent, 10^(−k), records its decade at any depth (and its exact decimal up to k = 1000), the same facts the literal 1e-k stores, so 10^(−433), 10^(−5000), 0−10^(−500), ln(1+10^(−400)), ln(1−10^(−500)), and (1+10^(−500))−1 print the small term, and division carries that decade, so 0−1/10^400 keeps it too (check 266). A logarithm the circuit collapses, such as ln(1±exp(−1000)), prints its tiny value. An exact 0 times a finite factor stays a certified 0. A finite result far below a value past float range is refused unless an enclosure of the circuit confirms it: ln(10^400), ln(10^(−400)), √(4×10^(−400)), hypot(−10^(−200), 3×10^(−200)), hypot(10^160, −1), hypot(10^400, 10^400), hypot(10^(−400), 10^400), and (exp(800)+1)−exp(800) are certified. A read the 480-digit walk cannot decide gets one more walk at 960 digits, so (exp(1200)+1)−exp(1200) and (exp(2000)+1)−exp(2000) read 1; (exp(5000)+1)−exp(5000) needs more than 960 digits and stays refused. A sum, difference, product, quotient, or small integer power of decimal and integer literals that comes to 0, such as 0.1 + 0.2 − 0.3, 1/10 + 2/10 − 3/10, 0.1·3 − 0.3, 0.5² − 0.25, 1/3 + 2/3 − 1, or (2/3)² − 4/9, is tracked as an exact rational in `facts.ts` and resolves to an exact 0 (up to 200-digit numerators and denominators). Deep towers whose extra term is absorbed past working precision (e.g. `111E1E1E1EE11EE`, which differs from −1 by about 10^(−1656520), or `1111EE1E1E1EE11EE`, which differs by about 4.4×10^(−116)) or whose intermediate exponential overflows/underflows the decimal range (e.g. `111E1E1E1E1EE1E`) are refused ("could not verify") rather than certified as exact integers. Words whose displayed imaginary part comes from the lower-cut convention on the negative real axis (e.g. `111111E1EEEE11E1E1EEE` and `ln(−1)`) carry the "on or very near the branch cut" note in exact mode as well as float mode. A compare that hits the node limit says the same, and a too-large circuit does not also say it left the finite numbers. A zero that a series shortcut produced is not certified. A program word loaded or typed as words is not certified when an x, y or z field it reads is infinite or undefined, or may be, even where its gates give the right value, such as e^x at x = ∞; typing the expression still reads it. An infinity whose finite partner a gate drops, such as ln(ln(0))·i (−π + i∞) or exp of it (no limit), is not certified; so is any value computed from one, finite or not, even where it is right, such as 1/(ln(ln(0))·i).

These float results stay wrong, and the flag is what publishes that. There is no second float formula for them:

- A variable just off the cut, with |x| > 1 and |eps/x| ≤ 10^(−15), at 17 points of arcsin, arccos, and arsinh.
- A dropped component, including exp(10^(−9) i) − 1 and 10^300 + i. Scaling keeps (10^(−90) i) − 2×10^(−90) within the displayed digits.
- tan(50000), whose float and the exact value differ in the later of the 12 displayed digits, and exp(10^(−6)) − 1.
- A series shortcut keeps a leading term only when the next term is past the cap (|x| ≤ 10^(−241) for sin, tan, tanh, arctan, and cos(x)−1; decade ≤ −479, i.e. |x| < 10^(−478), for ln(1+x), exp(x)−1, and sqrt(1+x)−1, with the dropped x² error scale tracked so cancellations stay refused). Sin keeps odd powers for |x| ≤ 10^(−61). tan, tanh, and arctan keep odd powers, and cos(x)−1 keeps even powers, for |x| ≤ 10^(−20), until the next term is past the cap. A larger argument stays on the real circuit. tan(10^(−20)) is that series, so float and exact agree on the displayed digits. A one-digit literal such as tan(1e-5000) or exp(1e-1000)−1 prints that value, because the significand is 1 and the exponent is stored. The power spellings tan(10^(−5000)) and exp(10^(−1000))−1 read as the literals do (check 266). cos(10^(−200))−1 keeps the even powers that start with −x²/2. Float still underflows that square, so the flag stays.
- Variable asinh of ±10^(−12), which leaves a float residual of about 10^(−15). Below about 10^(−12) the low-precision flag is also set.
- tan(π/2) and tan(3π/2), labelled near a pole in both modes. The digits of a near-pole float still depend on the engine.
- sin, cos, and tan of a real at least 10^6, because float π cannot reduce them.
- A real part around 1.3×10^154 or larger, where the shared scale overflows and x − y is undefined.
- ln(−2 − 10^(−20) i) and ln(−2 − 10^(−35) i), which show +iπ in float and −iπ in exact and are flagged as near the cut.

What the flag does not catch:

- A relative error at or below about 5×10^(−12) on a component. That is one digit past the 12 on screen. A few ulps, and 0.1 + 0.2 − 0.3, sit in this band.
- 0 minus the smallest positive float, 5×10^(−324). Float keeps a signed zero and exact keeps 0. The comparison treats those magnitudes as equal.
- 1 − 10^400 is NaN in float. That is overflow, not a value the flag replaces.
- A cancellation whose size is not visible in a known leaf and not visible as a residual at 120 digits can still agree with float. The reference does not search every expression for a hidden scale.

## Exact mode: wrong values still certified, and refusals that are too strict

A fuzz of about 7,800 expressions against mpmath on 2026-11-25, plus an additional 2,628 consecutive certified fuzz expressions across Seeds 1–8 against 2,500-digit mpmath (in-process and through the worker wire), found no wrong certified value on the point engine. The six wrong values listed for 1.0.3 are fixed or refused, the second-order and tiny-argument cases from 1.0.4 are fixed or refused (`tanh(10^(−122) i) − 10^(−122) i` and `ln(tanh(10^(−236) + 10^(−236) i))` certify accurately; `(arctan(−3×10^(−122) i) + 3×10^(−122) i)·10^100`, `sqrt(1 + 10^(−250)) − 1 − 10^(−250)/2`, and `exp(10^(−237)) − 1 − 10^(−237)` are refused), and `v1.0.9`–`v1.0.10` closed `atan(±i)` pole checks beyond pointer identity (`1 + exp(−atan(√−1))`), O(n²) BigInt compilation hangs on `1e-999999`, and series-shortcut error propagation across cancellations and amplification (`userSum`, `tMul`, `tDiv`, `expGates`, `tLn`, `tPow`, `tArcsin`). That sweep does not describe the ball engine.

Fuzz on 2026-11-30 and 2026-12-01, after the ball engine became the default, found four wrong certificates and one app/wire mismatch. All five are fixed:

- Seed 33, a wrong certificate: `atanh((-1)-(exp(-1000)))` dropped its imaginary part (+π/2). The branch-cut test rounded a negative end toward zero and missed the cut. Fixed in PR #160.
- Seed 53, a wrong certificate: `asin((-1)-(exp(-300)))` dropped an imaginary part of about 1.01×10^(−65). The same rounding bug. Fixed in PR #160 (check 203).
- Seed 47, a wrong certificate, from a local run and not a CI nightly: an inverse-trig ball was keyed by its argument only, so `acos(-i) − acosh(-i)` certified `0`. Fixed in PR #158 (check 202).
- Seed 42, a wrong certificate on the wire, introduced by PR #155: `acosh((-1+10^(−120)*i))/(-1-10^(−120)*i)` certified `1`. The note packer skipped gates, and the missing root became the constant 1. Fixed in PR #157.
- Seed 1, an app/wire mismatch, not a wrong certificate: `tan(inf/i)` was refused in-process and certified `−i` over the wire. `−i` is the true value. Fixed in PR #155 (check 201); both paths now refuse.

Of the expressions that became refused under the stricter absorbed-term checks, all 10 — `10^(−500) + 10^400`, `hypot(10^400, 10^400)`, `hypot(10^(−400), 10^400)`, `avg(10^(−400), 10^400)`, `hypot(exp(700), 10^350)`, `arsinh(exp(−1000) + 2)`, `arctan(exp(−800)) − π/2`, `cosh(0.7 − 10^(−400))`, `(exp(−300) + 10^(−20) + 10^(−400)) − exp(−300)`, and `exp(3.5×10^(−479)) − 1` — are now certified again (via the ball enclosure and the extended leading-term series shortcut with exact-decimal decade tracking; cancellations exposing the dropped x² term stay refused; the power spelling `exp(3.5·10^(−479)) − 1` reads like the literal, check 266). A refusal is not a wrong answer.

## Default engine, 2026-11-30

The default-engine correctness cut stops a lost square from being certified as a short or wrong value. The round is `docs/design/default-engine-round1-listing.txt`, measured at `191fc2ad`.

What that cut fixes:

- A lost-square logarithm prints at least 12 significant digits or stays unverified. `ln(exp(1e-200)-1-1e-200)` was `−921.7272` and is now `−921.727184378178`. Check 190.
- A deeper-term gap on the cut raises instead of certifying the residue plus πi, including `ln(-(ln(1+10^(−150))−10^(−150)))` and the three sqrt squares at `10^(−125)`, `10^(−140)`, and `10^(−150)`. Check 191.
- The 22 tiny-set bound-variable wrongs (T4, T8, T9, T10) no longer certify a wrong value. On the 792-row grid, certified-wrong is 0. Check 192.
- Twenty-eight listed refusals of a correct value certify again: 18 N3 rows, T1 and T3 at `±i·10^(−200)` and `±i·10^(−300)`, and the words `1111E1111EE1EEEE11EEE` and `1111E1EE11111EE1EEEEE` (certified ∞). N3 at k=114 with g=`−i` (both h) and at k=120 with g=`−i`, h=`10^(−40)` stay refused, because that refused value is wrong. Check 193.
- Follow-ups merged in PRs #142–#144:
  - `holdDustBand` and `refusedResult` verify stability ±48 digits away instead of trusting `surviveLoss >= 12` unconditionally, and `proveDustSnap` restricts its unproved `+∞` fallback to `absorb2 === 0 && absorbRe === 0` (check 191).
  - Unit-cancellation `absorb2Exposed` refuses dropped imaginary parts such as `asin(cosh((10^(−236)+10^(−236)*i)))` while keeping `k = 100, 200` and tiny `sin`/`acos` certified (check 195).
  - `verifyDisplayTail` checks any revealed tail past 12 significant digits against a `PRECISION_CAP` ball enclosure before certifying, fixing `10^400*(cosh(10^(−200))−1)` (`0.5`), `10^400*(1−exp(−10^(−200))−10^(−200))` (`−0.5`), and `10^400*(1−exp(−10^(−160))−10^(−160))` (`−5×10^79`) while keeping `10^300*(exp(1e-100)−1−1e-100)` intact (check 196).
  - The ball engine preserves `a.key` on `0 − 0` and handles `−∞` exp args so `0^(±i)`, `0^(±2i)`, `(-0)^i`, and `((-0))^i` refuse as `indeterminate` instead of certifying `∞` (check 197), and `nodeSid` uses read-only `lookupSid` to stop unbounded `sidTable` growth.
- Follow-ups merged in PRs #146–#148 and the ball-engine default flip:
  - PR #146 (stage-2 ball engine): expanded exact-layer and interval coverage across the golden and benchmark suites.
  - PR #147 (AC-5): implemented closed rules (R, I, S, SR) and 480-digit precision climb in the ball engine (check 181/198).
  - PR #148: fixed two 15 s `acos` timeout rows and pinned the #139 signed-zero refusals (check 199).
  - Default engine flip (`feat/ball-default-engine`): exact mode, `exact.worker.ts`, `defaultExactEngine()`, golden snapshots, and the fuzz harness now default to the **ball engine**; the legacy point engine was kept at the time as an opt-out. That opt-out is gone: the screen ignores a `?engine=` query (an old link still opens, on the ball engine), the UI toggle is removed, and `EML_ENGINE=point` does not change the default (check 181). The point engine is a test oracle only (Out 3).

What stays open:

- Out 1. **Done, as a root answer**: the #139 signed-zero rows `cos(2)*((i*0)/1)`, `(0*cos(2))/i`, `cos(2)*(i*0)`, `(0*cos(2))*i` and `i*(0*cos(2))` read `0` on typed, wire and keys (check 265). By Annex G a real times an imaginary is imaginary with no promotion, so each is the imaginary zero the Typed lattice follows (`cos(2)·(i·0)` is `−0i`, `(0·cos(2))/i` is `+0i`), whatever the grouping. A result built on such a zero is still refused (`cos(2)*(i*0) + 1`, `ln(cos(2)*(i*0))`, `1/(cos(2)*(i*0))`): the later calls and powers do not follow its imaginary sign. The float and point readings of the same circuit still refuse.
- Out 2. **Done**: `ln(-0)`, `ln((-0))` and `ln(0*(-1))` read `−∞ + 3.14159265359i` (`clog(−0 + 0i)`) on typed, wire and keys, and the four oracle artifacts read `∞i` for `(ln(0)*i)^3` and `((i*(-inf)))^3` and `−∞ + 3.14159265359i` for `ln(-0)` and `ln((-0))`; the Annex G oracle agrees. Check 265.
- Out 3. **Done**: the ball engine is the only shipped exact engine. The point engine is a test oracle only; there is no user opt-out. Legacy point-engine cleanup follows `docs/design/ball-engine.md` §6(c).
- Out 4. **Done**: `holdDustBand` in legacy `exact.ts` now requires `proved.digits >= 12` and relative 12-digit agreement on the non-dropped component before accepting `droppedComponent`, and uses strictly relative per-component comparison instead of `exactClose`'s `10^(−12)` floor.
- Out 5. Other refusals of correct values. A refusal is never a wrong answer. Measured on 3,243 expressions (power spellings `10^(−k)`, literals, quotients, imaginary and complex multiples, cancellations; k from 20 to 100000) against 2,500-digit mpmath (11,000 digits past k = 2000): 606 were refused on v1.3.0 and 222 are now (check 266), and none of the certified values is wrong. Still refused: a series shortcut that cancels against its own argument (`tan(10^(−300)) − 10^(−300)`, `(sin(10^(−300)) − 10^(−300))·10^900`, `(exp(10^(−479)) − 1)·10^479`), because the builder replaced the circuit by a zero and the ball has no remainder for it (`tan(10^(−479)) − 10^(−479)` read a true but empty "0 to 476 digits" on v1.3.0 and is refused now); `cosh(x) − 1` for |x| ≤ 10^(−478), and `cos`, `exp`, `sin`, `tanh` or `sqrt(1+x) − 1` of a complex or imaginary multiple of such an x; a decade past 10^(−1000) that is multiplied, divided by a non-decimal, or taken `^1` (`exp(3.5·10^(−1000)) − 1`, `sin(1/10^1200)`, `sin(10^(−5000)·i)`), because the result has no recorded decade or exact decimal; `1 − tanh(10^100)`; `(1+10^(−1000))^(10^1000)`; and cancellations that need more than 960 digits (`(exp(5000)+1) − exp(5000)`).
- Out 6. **Done for a pure Gaussian-rational circuit** (check 270): the ball engine certifies the exact rational value of the circuit itself, up to 1200 digits in each part (`GAUSSIAN_DIGITS_MAX`; an intermediate past 4800 digits is refused). The value is read from the circuit's own add, subtract, multiply, divide, negation, reciprocal, square, and doubling, not from the parser's Gaussian record. A nonzero part that is an exact terminating decimal within the working digits is exact; any other nonzero part is a one-ulp ball at the rung that decided it. A power of ten with a recorded decimal is included, so `(10^233+10^(−233)·i)/10^233−1` is `1×10^−466 i` and a cancellation the gates only bounded is exact: `((1+10^(−500))−1)+i/2` is `1×10^−500 + 0.5i`, and `(10^(−600)+i)+i` is `1×10^−600 + 2i`. The lane stays off, and the row is whatever the ball engine already said, when any node is not a Gaussian rational: a square root of a non-rational, an absolute value, π, a series, a variable, a division by an exact 0, a part past 1200 digits, or a magnitude with no recorded decimal (`1e-1100+i`, `1e1100+i`). `sqrt(−1)` is the imaginary-unit word, so `10^233/(10^233+sqrt(−1))−1` is the rational `−1×10^−466 − 1×10^−233 i`. A root that is exactly 0+0i is left to the engine, so the lane never gives an exact 0 a sign (`(1+i)*(1−i)−2` stays refused, `6*i+(−6*i)` stays a bound). The point engine's Gaussian record, which still agrees only to 1 part in 10^6, is a test oracle.
- Out 7. Float-mode display, the `x²` word, Lean, research-ideas, new corpus rows, performance, `WIRE_VERSION`, and a version bump.

## Ball says less than the retired point engine, 2026-12-01

Accepted downgrades for v1.2.0 (D2 = accept, cut dated 2026-12-01). Since then a bound accepted at 240 digits is tried again at 480 (check 215), and the ball entries of the rows that change moved with it: W1 fell from 42 to 1, and the W2 bounds carry a larger N. The point engine remains a test oracle. These are the sources in `docs/design/ball-engine-round12.json` where the ball says less than the point engine, classified by `tools/ball-measure/gap.py` under mpmath 1.4.1. W1 is a bound whose printed point part is a finite nonzero. W2 is a bound whose 2,500-digit oracle part has absolute value at most 10^−1000 (`ZERO_ABS`). W3 is a certified expansion with no bound whose longest printed mantissa is 1, 2, or 3 digits shorter. Counts are unique sources. Within each class the order is first occurrence in the JSON. Each data line is the class, the source, the point text, and the ball text. The block is the output of `python3 tools/ball-measure/gap.py --rows docs/design/ball-engine-round12.json`.

The block is re-measured on `957d4f7` (PR #252, the Gaussian-rational lane): the ball column of the JSON was regenerated (`measure.ts --ball engine --no-today`, all 3,275 rows, 16 shards, 4 at a time); the point column is the 2026-12-01 run. Since the 2026-12-01 measurement most W2 rows have closed: a part the circuit proves is exactly 0 now prints as 0, so `4*i+0.5*i` reads `4.5i` (check 252, `lib/eml/zero-part.ts`; `atanh((10^(-100)*i))` had closed earlier, check 213), and `ln((((-i))^(0.5)))` now reads `−0.785398163397i` (check 264: a point on the unit circle has a logarithm with real part 0, proved from cos² + sin² = 1). Of the W2 sources, `6*i+(-6*i)` and `acos(((pi)/(pi)))` still print a bound (0 in both parts, where printing `0` would claim a sign the proof does not follow: `acos(1)` is `+0 − 0i`). `((1+10^-500)-1)+i/2` certifies `1×10^−500 + 0.5i` (check 270): the cancelled real part is the exact decimal 10^−500, so that row is no longer a bound and W1 is 0. The gap block below is this measurement.

```gap-rows
mpmath 1.4.1
rows 3275
W1 0
W2 2
W3 10
class	source	point	ball
W2	6*i+(-6*i)	0	0 to 474 digits
W2	acos(((pi)/(pi)))	0	0 to 238 digits
W3	((2)/(-2+10^(-20)*i))	−0.999999999999999999999999999999999999999975 − 5×10^−21i	−0.99999999999999999999999999999999999999998 − 5×10^−21i
W3	sinh(ln((-2-10^(-20)*i)))	−0.75000000000000000000000000000000000000000625 − 6.25×10^−21i	−0.75000000000000000000000000000000000000001 − 6.25×10^−21i
W3	(((-2+10^(-20)*i))^(3))	−7.9999999999999999999999999999999999999994 + 1.2×10^−19i	−7.999999999999999999999999999999999999999 + 1.2×10^−19i
W3	cosh(ln((-2+10^(-20)*i)))	−1.24999999999999999999999999999999999999999375 + 3.75×10^−21i	−1.24999999999999999999999999999999999999999 + 3.75×10^−21i
W3	(((0.3)+(-2-10^(-20)*i))*(1+10^(-16)))	−1.70000000000000017 − 1×10^−20i	−1.7000000000000002 − 1×10^−20i
W3	(((-2-10^(-20)*i))^(-1))	−0.4999999999999999999999999999999999999999875 + 2.5×10^−21i	−0.49999999999999999999999999999999999999999 + 2.5×10^−21i
W3	(((0.1)/(-2+10^(-20)*i))-(1))	−1.04999999999999999999999999999999999999999875 − 2.5×10^−22i	−1.049999999999999999999999999999999999999999 − 2.5×10^−22i
W3	tanh(((2)/(0.1)))	0.9999999999999999915	0.99999999999999999
W3	(acosh(((-1)+(exp(-300))))/acos(((-1)-(-0))))	0.99999999999999999999999999999999999999999999999999999999999999999677i	0.999999999999999999999999999999999999999999999999999999999999999997i
W3	(((1)*(-1-10^(-120)*i))/((-2-10^(-20)*i)*(-5-10^(-300)*i)))	−0.0999999999999999999999999999999999999999975 + 5×10^−22i	−0.099999999999999999999999999999999999999998 + 5×10^−22i
```

From the repo root, this diff is empty:

```sh
python3 tools/ball-measure/gap.py --rows docs/design/ball-engine-round12.json | diff - <(sed -n '/^```gap-rows$/,/^```$/p' docs/known-limitations.md | sed '1d;$d')
```

## Branch cuts and signed zeros, 1.3.0

Annex G (C99/C11) is the reference: on a branch cut the sign of a zero part picks the bank. Typed input follows it. Where a route cannot follow that sign it refuses ("couldn't verify"); a refusal is not a wrong answer.

Refused on purpose (the value is right on another route, or would need a sign the route does not keep):

- `asinh` and `atan` on the imaginary axis past ±i where the real zero's sign is not followed: for example a stack row built from other rows, or `asinh(i^3·e^800)`.
- A loaded word that reads a branch cut at a value it computed from a field on the real or imaginary axis, for example loaded `asin(x)` at `x = 3`, `atanh(x)` at `x = 3`, `sqrt(-x)` at `x = 3`, `sqrt(x·1)` at `x = −1`. A cut read on the field itself (`sqrt(x)`, `ln(x)` at `x = −4`) still answers. These stay refused even for a plain real field, where `sqrt(−x)` at `x = 3` is `1.732…i` in the gates: the word cannot tell `sqrt(−x)` from `sqrt(−x − 0·i)`, whose copied word is the same 73 gates and whose typed value at `x = 3` is `−1.732…i`, and the gates of `asin(x)` and `atanh(x)` at `x = 3` read the other bank.
- A loaded `arctan` of a computed value on the imaginary axis below −i (`atan(x)` at `x = −2·i`).
- A loaded word that reads a cut at a value computed from a field whose own sum cancelled past float precision.
- A loaded word whose own constant is the field's circuit that reads a cut at a value computed from the field (loaded `asin(x·1)` and `asin(x·2)` at `x = 2`). The walk cannot tell the constant from the field, so the word is read again with the field set apart; that second reading also refuses a few correct values that were not refused before (loaded `−x + 1` at `x = 10`, `ln(−x)` at `x = 2`, `sqrt(x·1)` at `x = −1`), as it already did for the same words at `x = 2`.
- A cut on an integer power of a value with a `±0i` part: `ln((−e^(−50) − 0·i)^3)` followed the upper bank before. The power is followed one factor at a time and the cut reads the sign that gives (a cube of `−0i` is `−0i`, a square is `+0i`); where that does not settle it, the press is refused.
- `log(b, −3 − 0·i)`, and a lower-bank value whose size has no certified range (`−acos(3)·i`, `−e^800`).
- A later cut on a value that was itself read off the lower bank, unless the value is certified off that cut (`sqrt(sqrt(−2 − 0·i)²)`).
- A negative infinity with `−0i` (`ln(−∞ − 0·i)`, whose value is `∞ − πi`, and `sqrt(−∞ − 0·i)`), and a cut on a value built on a quotient by `i·∞` (`sqrt(1/(i·∞) − 4)`, whose value is `−2i`): the lower bank is not built for an infinity, so they say "couldn't verify".
- A finite number over a complex infinity with no recorded direction (`1/ln(−0)`, `1/ln(−sqrt(0))`).
- A finite non-real number over an infinity, where the quotient is a zero (`(0 − i)/ln(0)`, `(1 + i)/(i·∞)`, `(acosh(π/2)/(1 + i))/atan(i)`): Annex G gives each part of the zero its own sign (`−0 + 0i`, `−0 − 0i`), which the parser's types do not follow. A real numerator, or a complex one with both parts nonzero, over a real infinity is followed (`(3π/2)/(−∞)` is `−0`). Check 280.
- A loaded word that divides a finite number by `−∞` or a complex infinity (`1/ln(x)` at `x = 0`).
- A real or exact numerator over an imaginary infinity (`(3π/2)/(−√ln 0)`, `0.1/(−√ln 0)`, `exp(800)/((1 − i)·ln 0)`): the quotient is an imaginary zero whose real part is not a `+0` the route follows, so it is refused on typed, wire, loaded and key routes (check 280). A real over a real infinity is still followed (`(3π/2)/(−ln 0)` is `0`).
- An infinity beside a finite number with an imaginary part, read through gates: `ln(ln(0) + i)` (∞ + πi), `ln(2/(−0)) + 0.2` as a copied word, `ln(ln(0)) + 0.2` loaded fresh, and `(i + π/4)·ln(−∞)` (∞ + ∞i). The gates take `ln` of the infinity and `exp` of the result, and the finite part is gone; they printed `∞` for each. They say "couldn't verify" now on every route. A loaded `ln(0) − (π + (−i))` reads `−∞ + i`, a finite number beside `∞i` keeps its part (`1 + ∞i`), and `sqrt` of a quotient by 0 of a complex number reads `∞ + ∞i`. Some right values that rested on the same gates refuse as well (`(ln(ln(0)))/(3 − 2i)`, `∞ + ∞i`; loaded `ln(1/0 − (π + (−i)))`, `∞`).
- An infinity added to, subtracted from or multiplied by a finite complex number is refused when the result goes on through `sqrt`, `ln`, `exp`, a power or a quotient on a loaded or fresh-session word (`ln(0)·(−1 + i) + i`, `sqrt(ln(0) + πi)`, `exp(ln(ln(0) − 10^400·i))`, `(ln(0) + exp(800)·i)^(−1)`). The gates rebuild an infinity from its real direction and lose the finite part and the sign of a zero, so the word says "couldn't verify" rather than print a wrong infinity. Some right values are refused with them; the typed circuit's answer is unchanged.
- No word is offered for `atanh` or `asin` of a number past float range with no range of its own (`atanh(exp(800) + 0.1)`): the loaded word read the overflowed float as a value and took the other bank of the cut (`−iπ/2`, not `+iπ/2`); the typed answer is unchanged. A right word is withheld with it (`atanh(exp(800) − 2i)`).
- A quotient by an imaginary zero (`1/(i − i)`, `(1 + i)/(i − i)`): `i − i` is imaginary, so the quotient is an infinity on the imaginary axis whose sign this calculator does not follow, on every route. The worker once printed `∞` for it, and `−∞ + ∞i` for `(10^(−100)·i·(10^(−236) + 10^(−236)·i))/(10^(−100)·i − 10^(−100)·i)`.
- Copying the word of a typed result that holds a series shortcut (sin, tan, atan, asin, sinh, tanh, atanh, asinh, exp(x)−1, ln(1+x) and cos(x)−1 at a tiny argument): the press count shows, the word is not offered, and a link carries the expression. The dropped tail lives only in the typed circuit, so the word of `tan(10^(−300)) − 10^(−300)` is the 11-gate word for 0 (the true value is 3.3×10^(−901)) and `(sin(10^(−300)) − 10^(−300))·10^900` read 0 loaded (it is about −1/6). A word typed or pasted by hand reads its gates, and those gates are what it computes.
- Copying the word of a typed result whose zero sign is only in the typed circuit: the press count shows, the word is not offered. This includes `asin` or `artanh` whose side of the cut at ±1 only the typed result knows (`atanh(cosh(10^(−20)))`).

Three classes in the refusals above came in with PR #253, in plain words. Each is a refusal, not a wrong answer, and the typed, wire and key routes agree (checks 280 and 281; probed on typed input: `(0 − i)/ln(0)`, `(ln(0) + πi) − 1`, `(3π/2)/(−√ln 0)` all say "couldn't verify").

- **Zero signs over infinities.** A finite real over an infinity is a signed zero by the quotient's sign and is followed (`(3π/2)/(−∞)` is `−0`). A finite non-real number over an infinity is a zero whose parts have separate signs the calculator does not keep, so it is refused.
- **An imaginary part dropped next to an infinity.** An infinity beside a finite number with an imaginary part, or a real sum or a signed-zero sum on it, is refused when the gates would rebuild the infinity from its real direction alone (`ln(0) + πi − 1`, `ln(ln(0) + i)`, `ln(0)·(−1 + i) + i`).
- **A real or exact numerator over an imaginary infinity** is refused, as in the bullet above.

**Still wrong in exact mode** (found by sweeping known cases; each also in 1.2.2):

- The square of an imaginary zero shows `0`; Annex G gives `−0` (a typed `i` times itself is real `−1`): `(0*i)^2`, `(2*(i*0))^2`, `(0/i)^2`, `((−i)*0)^2`. Only the sign of a zero differs.
- `−(i*0)` shows `−0`, where the zero is the imaginary `−0i` and its real part is `+0`.
- A real times an imaginary zero answers `0` at the root (`cos(2)*(i*0)`, `(−1)*(i*0)`, `i*(−0)`), following Annex G (a real times an imaginary is imaginary, real part `+0`). The same quantity reached by negating or dividing (`−(i*0)`, `(i−i)/(−1)`) prints `−0`, and `−(i*0)*5` prints `0` again, so the printed sign of the real part of such a zero is not consistent across spellings. Only the sign of a zero differs; anything built on such a zero refuses.

A word with no field is its gates, and eml's gates take the principal `ln` of an exact value, which has no signed zero. A pasted word that was built on a bank (the word of `sqrt(−4 − 0·i)`) carries that bank in its gates and reads `−2i` when pasted into a fresh session, so this is the definition of the word and not a wrong value. The calculator withholds the word where its gates would read the other bank from the typed circuit.

Some readings still print a real value with an imaginary bound (`1.5574… + (0 to 475 digits)i` for a loaded `tan(x)` at `x = 1`), which is not wrong but says less than it could. The proofs behind check 252 do not use cos² + sin² = 1, |e^(iθ)| = 1, and in a loaded word, which carries no function names, they read only the arithmetic words, the `ln` word and exponentials.

## Circuits and search

- Rebuilding a circuit from its press string preserves low-precision, pole, and large-angle flags across `isolateCircuit` clears and fresh browser sessions via the persisted structural precision-note registry in `lib/eml/node.ts` (`localStorage`). A brand-new device with an empty storage that loads an uncompiled raw press string sees only the gates.
- The fast suite stops at the K = 21 table (K 23 without ln 0). `npm run eml:golf` runs K = 35 in about 75 s and is not part of the publish check; its last run is in [docs/golf-k35.md](golf-k35.md).
- The constant search does not merge circuits by value. Its pool is every float-finite circuit that did not overflow or underflow, 88 M through K 35 with ln 0, so K 37 and past are left to tools/emlsearch.
- 0, −1, and 2 tie the lengths in arXiv:2603.21852. ±iπ at K 21 was posted publicly before this project. 3 at K 29 ties an earlier code-golf answer. Those are not claimed as first discoveries. The citations are in the EML and One README.
