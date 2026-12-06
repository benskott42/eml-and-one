# Known limitations

This is the v1 list of what is unfinished. None of it blocks the calculator. 0 at K 7, −1 at K 15 (using ln 0) and at K 17 (without ln 0), 2 at K 19, +iπ at K 21 (K 23 without ln 0), and −2 at K 25 (using ln 0) are proved minimal. Without ln 0, every K 25 program but two is excluded as −2. ln 2 at K 25, −e at K 17 (K 23 without ln 0), 1/e at K 17 (K 19 without ln 0), e + 1 at K 19 (K 21 without ln 0), and e² at K 21 are proved minimal as well. The last K 23 word for ln 2 is excluded by the phase deep.py computes in that same `decide.py --word` run. The proof is computer-assisted and is summarized in [docs/minimality.md](minimality.md). Every other length here is shortest known. A record that uses ln 0 = −∞ says so. No claim in this release depends on Schanuel's conjecture. A later identity that does will say so in the same place as the claim.

## Records

−iπ at K 45, 4, 2/3, −1/3, −3, and both 1/3 words are stored in `best-known.json`. −iπ at K 45 is not the K 21 word: that word is +iπ on this cut and −iπ under the principal log. −iπ at K 47 does not use ln 0. −iπ at K 45 and 1/3 at K 35 use ln 0 = −∞. 1/3 at K 37 does not. None of those lengths is proven minimal.

Scaled variable subtraction is K 565 and scaled variable addition is K 655. Both are the current constructions, shortest known, and both depend on ln 0 = −∞. Neither is proven minimal. +iπ at K 21, and at K 23 without ln 0, is proved minimal (tools/minimality/decide.py --open). −2 at K 25 with ln 0 is proved minimal (decide.py --open --deep: the tower programs that turn on a phase take tools/minimality/deep.py, runs of up to 5.5 million bits, the whole run takes about 80 minutes). CI re-checks that claim as `decide.py --word 111111E1EEEE11E1E1EEE11EE --upto 23 --expect -2`. Without ln 0, −2 at K 27 is shortest known, and that K 25 scan is not a CI step: 2 K 25 programs remain undecided, exp(exp(exp(T4/z))) and exp(exp(T5/z)) (words `11E1E1111E1E1EEEE1E1E1E1E` and `11E1E1E1111E1E1EEEE1E1E1E`). Each is −2 only if the phase of a tower of towers, such as Im exp(T4/z) mod 2π, is within 10^(−1000) of ±π/2, and no enclosure reaches that phase. The other 16 that were undecided are excluded.

Phase-free infinities do not make subtraction or addition work at b = 0. sub(5, 0) and add(5, 0) are NaN in that model. b = 0 needs a directed infinity. artanh of a real greater than 1 is ½ ln|(1+x)/(1−x)| − iπ/2, matching mpmath's atanh. C99 catanh of that real with a +0 imaginary part returns +iπ/2.

## Float

Float is a hardware view of the same gates. It is not patched toward the exact value. The screen compares the real and imaginary parts separately. With 12 digits shown, a relative error of about 5×10^(−12) or larger on either component is flagged, and so is a component that float dropped. Within one working precision, a residual smaller than about 10^(−(digits−8)) relative to its operands is treated as 0. That precision starts at 120 digits and rises, up to 480, when the rounding would hide a value. It is not a fixed snap at 10^(−112). A known magnitude of 10^(−432) still resolves. 10^(−433) is past the cap, and the screen says it could not verify. A power such as 10^(−400) records its decade when that still fits in 480 digits, and division carries that decade, so ln(1+10^(−400)), 0−10^(−400), and 0−1/10^400 keep the small term instead of a confident 0. Past that cap, 0−10^(−500) is negation and still prints the value. A logarithm the circuit collapses, such as ln(1−10^(−500)) or ln(1±exp(−1000)), says it could not verify instead of a confident 0. An exact 0 times a finite factor stays a certified 0. A finite result far below a value past float range is refused unless an enclosure of the circuit confirms it: ln(10^400), ln(10^(−400)), √(4×10^(−400)), hypot(−10^(−200), 3×10^(−200)), hypot(10^160, −1), hypot(10^400, 10^400), hypot(10^(−400), 10^400), and (exp(800)+1)−exp(800) are certified; (exp(1200)+1)−exp(1200) is past the 480-digit cap and stays refused. A sum, difference, product, quotient, or small integer power of decimal and integer literals that comes to 0, such as 0.1 + 0.2 − 0.3, 1/10 + 2/10 − 3/10, 0.1·3 − 0.3, 0.5² − 0.25, 1/3 + 2/3 − 1, or (2/3)² − 4/9, is tracked as an exact rational in `facts.ts` and resolves to an exact 0 (up to 200-digit numerators and denominators). Deep towers whose extra term is absorbed past working precision (e.g. `111E1E1E1EE11EE`, which differs from −1 by about 10^(−1656520), or `1111EE1E1E1EE11EE`, which differs by about 4.4×10^(−116)) or whose intermediate exponential overflows/underflows the decimal range (e.g. `111E1E1E1E1EE1E`) are refused ("could not verify") rather than certified as exact integers. Words whose displayed imaginary part comes from the lower-cut convention on the negative real axis (e.g. `111111E1EEEE11E1E1EEE` and `ln(−1)`) carry the "on or very near the branch cut" note in exact mode as well as float mode. A compare that hits the node limit says the same, and a too-large circuit does not also say it left the finite numbers. A zero that a series shortcut produced is not certified. A program word loaded or typed as words is not certified when an x, y or z field it reads is infinite or undefined, or may be, even where its gates give the right value, such as e^x at x = ∞; typing the expression still reads it. An infinity whose finite partner a gate drops, such as ln(ln(0))·i (−π + i∞) or exp of it (no limit), is not certified; so is any value computed from one, finite or not, even where it is right, such as 1/(ln(ln(0))·i).

These float results stay wrong, and the flag is what publishes that. There is no second float formula for them:

- A variable just off the cut, with |x| > 1 and |eps/x| ≤ 10^(−15), at 17 points of arcsin, arccos, and arsinh.
- A dropped component, including exp(10^(−9) i) − 1 and 10^300 + i. Scaling keeps (10^(−90) i) − 2×10^(−90) within the displayed digits.
- tan(50000), whose float and the exact value differ in the later of the 12 displayed digits, and exp(10^(−6)) − 1.
- A series shortcut keeps a leading term only when the next term is past the cap (|x| ≤ 10^(−241) for sin, tan, tanh, arctan, and cos(x)−1; decade ≤ −479, i.e. |x| < 10^(−478), for ln(1+x), exp(x)−1, and sqrt(1+x)−1, with the dropped x² error scale tracked so cancellations stay refused). Sin keeps odd powers for |x| ≤ 10^(−61). tan, tanh, and arctan keep odd powers, and cos(x)−1 keeps even powers, for |x| ≤ 10^(−20), until the next term is past the cap. A larger argument stays on the real circuit. tan(10^(−20)) is that series, so float and exact agree on the displayed digits. A one-digit literal such as tan(1e-5000) or exp(1e-1000)−1 prints that value, because the significand is 1 and the exponent is stored. The power spellings tan(10^(−5000)) and exp(10^(−1000))−1 do not resolve inside the cap, so they say could not verify rather than 0. cos(10^(−200))−1 keeps the even powers that start with −x²/2. Float still underflows that square, so the flag stays.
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

Of the expressions that became refused under the stricter absorbed-term checks, all 10 — `10^(−500) + 10^400`, `hypot(10^400, 10^400)`, `hypot(10^(−400), 10^400)`, `avg(10^(−400), 10^400)`, `hypot(exp(700), 10^350)`, `arsinh(exp(−1000) + 2)`, `arctan(exp(−800)) − π/2`, `cosh(0.7 − 10^(−400))`, `(exp(−300) + 10^(−20) + 10^(−400)) − exp(−300)`, and `exp(3.5×10^(−479)) − 1` — are now certified again (via the ball enclosure and the extended leading-term series shortcut with exact-decimal decade tracking; cancellations exposing the dropped x² term and power spellings past the cap such as `exp(3.5·10^(−479)) − 1` stay refused). A refusal is not a wrong answer.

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
  - Default engine flip (`feat/ball-default-engine`): exact mode, `exact.worker.ts`, `defaultExactEngine()`, golden snapshots, and the fuzz harness now default to the **ball engine**; the legacy point engine remains available as an opt-out via `EML_ENGINE=point`, `?engine=point`, or the UI toggle.

What stays open:

- Out 1. The #139 signed-zero refusals stay refused: `cos(2)*((i*0)/1)`, `(0*cos(2))/i`, and the family `cos(2)*(i*0)`, `(0*cos(2))*i`, `i*(0*cos(2))`.
- Out 2. `ln(0*(-1))` / `ln(-0)`. The four oracle artifacts stay: `ln(-0)`, `ln((-0))`, `(ln(0)*i)^3`, `((i*(-inf)))^3`.
- Out 3. **Done**: the ball engine is the only shipped exact engine. The point engine is a test oracle only; there is no user opt-out. Legacy point-engine cleanup follows `docs/design/ball-engine.md` §6(c).
- Out 4. **Done**: `holdDustBand` in legacy `exact.ts` now requires `proved.digits >= 12` and relative 12-digit agreement on the non-dropped component before accepting `droppedComponent`, and uses strictly relative per-component comparison instead of `exactClose`'s `10^(−12)` floor.
- Out 5. Other refusals of correct values: remaining refused-correct rows (e.g. unverified series shortcuts without remainder balls, and tiny-set / near-pole / cancellation rows past the 480-digit cap). A refusal is never a wrong answer.
- Out 6. The Gaussian-rational record is not tightened. For a pure expression the parser records as a Gaussian rational, exact mode certifies that parse-tree value when the circuit's own pass agrees to 1 part in 10^6 on every part both of them carry, at least one part anchors the comparison, and a recorded 0 is within 1 part in 10^6 of the pass's other part. A pass of 0+0i agrees only when the rational sits below the pass's own resolution. A bound variable is not rewritten. Agreement at 1e-6 is the whole contract.
- Out 7. Float-mode display, the `x²` word, Lean, research-ideas, new corpus rows, performance, `WIRE_VERSION`, and a version bump.

## Ball says less than the retired point engine, 2026-12-01

Accepted downgrades for v1.2.0 (D2 = accept, cut dated 2026-12-01). The point engine remains a test oracle. These are the sources in `docs/design/ball-engine-round12.json` where the ball says less than the point engine, classified by `tools/ball-measure/gap.py` under mpmath 1.4.1. W1 is a bound whose printed point part is a finite nonzero. W2 is a bound whose 2,500-digit oracle part has absolute value at most 10^−1000 (`ZERO_ABS`). W3 is a certified expansion with no bound whose longest printed mantissa is 1, 2, or 3 digits shorter. Counts are unique sources. Within each class the order is first occurrence in the JSON. Each data line is the class, the source, the point text, and the ball text. The block is the output of `python3 tools/ball-measure/gap.py --rows docs/design/ball-engine-round12.json`.

The block is the 2026-12-01 measurement and is not re-measured. Since then one row has closed: `atanh((10^(-100)*i))` now reads `1×10^−100i` under the ball engine (check 213).

```gap-rows
mpmath 1.4.1
rows 3275
W1 42
W2 56
W3 10
class	source	point	ball
W1	i*((10^200+i)/(10^200-i)-1)	−2×10^−200 − 2×10^−400i	−2×10^−200 + (0 to 230 digits)i
W1	((10^200+i)/(10^200-i)-1)*i	−2×10^−200 − 2×10^−400i	−2×10^−200 + (0 to 230 digits)i
W1	((10^200+i)/(10^200-i)-1)	−2×10^−400 + 2×10^−200i	(0 to 230 digits) + 2×10^−200i
W1	((1+10^-500)-1)+i/2	1×10^−500 + 0.5i	(0 to 235 digits) + 0.5i
W1	(tan((1))+(-5-10^(-300)*i))	−3.442592275345 − 1×10^−300i	−3.442592275345 + (0 to 230 digits)i
W1	asin(atanh(((10^(-500))-(10^(-240)))))	−1×10^−240	0 to 231 digits
W1	(((-5-10^(-300)*i))^(-1))	−0.2 + 4×10^−302i	−0.2 + (0 to 235 digits)i
W1	(((0.3)/(-5-10^(-300)*i))+tan((-0)))	−0.06 + 1.2×10^−302i	−0.06 + (0 to 235 digits)i
W1	tan(((-5-10^(-300)*i)*(2)))	−0.648360827459 − 2.840743525167×10^−300i	−0.648360827459 + (0 to 234 digits)i
W1	(-5-10^(-300)*i)	−5 − 1×10^−300i	−5 + (0 to 237 digits)i
W1	((10^(-236)+10^(-236)*i)+((1+10^(-16))/(-5-10^(-300)*i)))	−0.20000000000000002 + 1×10^−236i	−0.20000000000000002 + (0 to 234 digits)i
W1	atanh((10^300))	1×10^−300 − 1.570796326795i	(0 to 231 digits) − 1.570796326795i
W1	((-1)-(-5-10^(-300)*i))	4 + 1×10^−300i	4 + (0 to 235 digits)i
W1	tanh(((10^(-236)+10^(-236)*i)+(1-10^(-200))))	0.761594155956 + 4.19974341614×10^−237i	0.761594155956 + (0 to 233 digits)i
W1	((10^(-100)*i)/((0.1)*(-5-10^(-300)*i)))	−4×10^−401 − 2×10^−100i	(0 to 333 digits) − 2×10^−100i
W1	((((-5-10^(-300)*i)/(3)))^(3))	−4.62962962963 − 2.777777777778×10^−300i	−4.62962962963 + (0 to 233 digits)i
W1	((10^(-236)+10^(-236)*i)+((-0)-(1)))	−1 + 1×10^−236i	−1 + (0 to 235 digits)i
W1	sin((-5-10^(-300)*i))	0.958924274663 − 2.836621854632×10^−301i	0.958924274663 + (0 to 233 digits)i
W1	((-1)/(-5-10^(-300)*i))	0.2 − 4×10^−302i	0.2 + (0 to 238 digits)i
W1	((-5-10^(-300)*i)-(10^(-236)+10^(-236)*i))	−5 − 1×10^−236i	−5 + (0 to 234 digits)i
W1	sin(((-1)+(10^(-236)+10^(-236)*i)))	−0.841470984808 + 5.403023058681×10^−237i	−0.841470984808 + (0 to 235 digits)i
W1	(((2)/(1-10^(-200)))+((-5-10^(-300)*i)/(2)))	−0.5 − 5×10^−301i	−0.49999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998 + (0 to 233 digits)i
W1	((3)*(-5-10^(-300)*i))	−15 − 3×10^−300i	−15 + (0 to 236 digits)i
W1	((-5-10^(-300)*i)/(1))	−5 − 1×10^−300i	−5 + (0 to 237 digits)i
W1	acos((10^(-236)+10^(-236)*i))	1.570796326795 − 1×10^−236i	1.570796326795 + (0 to 231 digits)i
W1	(((-5-10^(-300)*i)*(1-10^(-200)))*((3)+(2)))	−25 − 5×10^−300i	−25 + (0 to 234 digits)i
W1	tan(((1-10^(-200))-(-5-10^(-300)*i)))	−0.291006191385 + 1.084684603424×10^−300i	−0.291006191385 + (0 to 233 digits)i
W1	tanh((-5-10^(-300)*i))	−0.999909204263 − 1.815832309438×10^−304i	−0.999909204263 + (0 to 236 digits)i
W1	((-5-10^(-300)*i)-(0.5))	−5.5 − 1×10^−300i	−5.5 + (0 to 234 digits)i
W1	((1)+tanh((-5-10^(-300)*i)))	0.000090795737 − 1.815832309438×10^−304i	0.000090795737 + (0 to 236 digits)i
W1	cosh(((-5-10^(-300)*i)+(1+10^(-16))))	27.308232836016 + 2.728991719713×10^−299i	27.308232836016 + (0 to 230 digits)i
W1	(((1-10^(-200))-(-1))-acos((10^(-236)+10^(-236)*i)))	0.429203673205 + 1×10^−236i	0.429203673205 + (0 to 231 digits)i
W1	sinh(((-5-10^(-300)*i)/(0.1)))	−2.592352764294×10^21 − 2.592352764294×10^−278i	−2.592352764294×10^21 + (0 to 212 digits)i
W1	((-5-10^(-300)*i)+(1))	−4 − 1×10^−300i	−4 + (0 to 234 digits)i
W1	acos(((1+10^(-16))/(-5-10^(-300)*i)))	1.772154247585 − 4.082482904639×10^−302i	1.772154247585 + (0 to 231 digits)i
W1	cosh(atan((-5-10^(-300)*i)))	2.101000478591 + 7.10675465327×10^−302i	2.101000478591 + (0 to 230 digits)i
W1	(cos((-0))-cosh((-5-10^(-300)*i)))	−73.209948524788 − 7.420321057779×10^−299i	−73.209948524788 + (0 to 230 digits)i
W1	(ln((-1+10^(-120)*i))*((3)+(-1)))	1×10^−240 + 6.28318530718i	(0 to 236 digits) + 6.28318530718i
W1	sin(cos((-5-10^(-300)*i)))	0.279873350769 + 9.206027170326×10^−301i	0.279873350769 + (0 to 232 digits)i
W1	acosh((10^(-236)+10^(-236)*i))	1×10^−236 + 1.570796326795i	(0 to 231 digits) + 1.570796326795i
W1	((0.1)-(-5-10^(-300)*i))	5.1 + 1×10^−300i	5.1 + (0 to 235 digits)i
W1	(((-1-10^(-120)*i))^(i))	23.140692632779 + 1.157034631639×10^−239i	23.140692632779 + (0 to 235 digits)i
W2	(sin(1e-50)-1e-50)*1e150	−0.166666666667	−0.166666666667 + (0 to 84 digits)i
W2	4*i+0.5*i	4.5i	(0 to 235 digits) + 4.5i
W2	0.00005*i+4*i	4.00005i	(0 to 235 digits) + 4.00005i
W2	6*i+(-6*i)	0	0 to 234 digits
W2	(sin((1))-((3)*(exp(-1000))))	0.841470984808	0.841470984808 + (0 to 234 digits)i
W2	(((-1))^(0.5))	i	(0 to 236 digits) + i
W2	(((10^(-500))+(10^(-240)))*((10^(-130))+(0.1)))	1×10^−241	1×10^−241 + (0 to 478 digits)i
W2	((((3*pi/2)-(pi/2)))^(0.5))	1.772453850906	1.772453850906 + (0 to 235 digits)i
W2	cos((((-1))^(0.5)))	1.543080634815	1.543080634815 + (0 to 236 digits)i
W2	((1+i)+(-1))	i	(0 to 235 digits) + i
W2	(((pi/4)/(ln(0)))-((pi/6)/(-i)))	−0.523598775598i	(0 to 235 digits) − 0.523598775598i
W2	acosh((pi/4))	0.667457216028i	(0 to 235 digits) + 0.667457216028i
W2	ln((((-i))^(0.5)))	−0.785398163397i	(0 to 236 digits) − 0.785398163397i
W2	((10^(-400))-(1e-320))	−1×10^−320	−1×10^−320 + (0 to 477 digits)i
W2	((-2+10^(-20)*i)+(2))	1×10^−20i	(0 to 235 digits) + 1×10^−20i
W2	(acosh((2))+sqrt((1e-50)))	1.316957896925	1.316957896925 + (0 to 238 digits)i
W2	((cos((exp(800)))-((1e-50)+(-0)))+asin((10^(-130))))	0.999948053256	0.999948053256 + (0 to 124 digits)i
W2	(((-i)+(pi/6))+(i))	0.523598775598	0.523598775598 + (0 to 236 digits)i
W2	atanh((10^(-100)*i))	1×10^−100i	(0 to 298 digits) + 1×10^−100i
W2	acosh(((0.3)*((0.2)-(0.1))))	1.540791824971i	(0 to 235 digits) + 1.540791824971i
W2	acos(((pi)*(3*pi/2)))	3.386929439036i	(0 to 229 digits) + 3.386929439036i
W2	(((pi/2)-(3*pi/2))-(pi/3))	−4.188790204786	−4.188790204786 + (0 to 236 digits)i
W2	(asinh((1.5))+exp((3)))	21.280300140475	21.280300140475 + (0 to 233 digits)i
W2	((acosh((pi/4)))^(-1))	−1.498223370706i	(0 to 234 digits) − 1.498223370706i
W2	((10^(-400))-((-0)-(0.1)))	0.1	0.1 + (0 to 237 digits)i
W2	(acosh((-1))+(10^(-100)*i))	3.14159265359i	(0 to 235 digits) + 3.14159265359i
W2	(sinh(atanh((exp(-300))))-(10^(-240)))	5.148200222412×10^−131	5.148200222412×10^−131 + (0 to 388 digits)i
W2	(((10^(-500))+(10^(-240)))/(((10^(-130)))^(1)))	1×10^−110	1×10^−110 + (0 to 347 digits)i
W2	((-2-10^(-20)*i)+(-2+10^(-20)*i))	−4	−4 + (0 to 235 digits)i
W2	(exp((-inf))+((pi)*(pi/4)))	2.467401100272	2.467401100272 + (0 to 235 digits)i
W2	acos((((pi)+(0.3))*acosh((1.5))))	1.867173071883i	(0 to 225 digits) + 1.867173071883i
W2	(acosh((((0.2))^(-1)))+(pi/2))	3.863227996356	3.863227996356 + (0 to 236 digits)i
W2	tanh(((3*pi/2)+(pi/2)))	0.99999302534	0.99999302534 + (0 to 234 digits)i
W2	((-2-10^(-20)*i)*(-2+10^(-20)*i))	4.0000000000000000000000000000000000000001	4.0000000000000000000000000000000000000001 + (0 to 236 digits)i
W2	((((0.1))^(-1))+acos((-0)))	11.570796326795	11.570796326795 + (0 to 236 digits)i
W2	(acos((10^(-130)))-((exp(-1000))-(0.5)))	2.070796326795	2.070796326795 + (0 to 388 digits)i
W2	acosh(((-2+10^(-20)*i)*(-2-10^(-20)*i)))	2.063437068896	2.063437068896 + (0 to 231 digits)i
W2	(tanh((-1))+(1e-50))	−0.761594155956	−0.761594155956 + (0 to 238 digits)i
W2	((((-1))^(0.5))*(10^(-500)))	1×10^−500i	(0 to 736 digits) + 1×10^−500i
W2	cos(((-i)*(pi)))	11.591953275522	11.591953275522 + (0 to 233 digits)i
W2	atan((atanh((exp(-300)))+(1e-320)))	5.148200222412×10^−131	5.148200222412×10^−131 + (0 to 387 digits)i
W2	acosh(((1+10^(-16))*(0.5)))	1.047197551197i	(0 to 234 digits) + 1.047197551197i
W2	(asinh((exp(-300)))-(exp(-1000)))	5.148200222412×10^−131	5.148200222412×10^−131 + (0 to 907 digits)i
W2	(((((10^(-400))/(-1))*((1e-320)+(exp(-1000)))))^(0.5))	1×10^−360i	(0 to 832 digits) + 1×10^−360i
W2	(asinh((3))+(((1e-320))^(0)))	2.818446459232	2.818446459232 + (0 to 233 digits)i
W2	((1+i)/(-1-i))	−1	−1 + (0 to 240 digits)i
W2	asin(((-1)+(1+i)))	0.88137358702i	(0 to 231 digits) + 0.88137358702i
W2	(((10^(-236)+10^(-236)*i))^(2))	2×10^−472i	(0 to 703 digits) + 2×10^−472i
W2	acosh((1e-320))	1.570796326795i	(0 to 475 digits) + 1.570796326795i
W2	acos(((pi)/(pi)))	0	0 to 118 digits
W2	acosh((((-1))^(i)))	1.527568947296i	(0 to 235 digits) + 1.527568947296i
W2	((((-1)-(1)))^(0.5))	1.414213562373i	(0 to 236 digits) + 1.414213562373i
W2	(((-1+10^(-120)*i)-(0.1))+(-1-10^(-120)*i))	−2.1	−2.1 + (0 to 234 digits)i
W2	((10^(-400))+(10^(-130)))	1×10^−130	1×10^−130 + (0 to 237 digits)i
W2	((((((-1))^(0.5))/cosh((-i))))^(3))	−6.340004074776i	(0 to 233 digits) − 6.340004074776i
W2	(((exp(800))+(10^(-240)))-(exp(-300)))	2.726374572113×10^347	2.726374572113×10^347 + (0 to 124 digits)i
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

## Circuits and search

- Rebuilding a circuit from its press string preserves low-precision, pole, and large-angle flags across `isolateCircuit` clears and fresh browser sessions via the persisted structural precision-note registry in `lib/eml/node.ts` (`localStorage`). A brand-new device with an empty storage that loads an uncompiled raw press string sees only the gates.
- The fast suite stops at the K = 21 table (K 23 without ln 0). `npm run eml:golf` runs K = 35 in about 75 s and is not part of the publish check; its last run is in [docs/golf-k35.md](golf-k35.md).
- The constant search does not merge circuits by value. Its pool is every float-finite circuit that did not overflow or underflow, 88 M through K 35 with ln 0, so K 37 and past are left to tools/emlsearch.
- 0, −1, and 2 tie the lengths in arXiv:2603.21852. ±iπ at K 21 was posted publicly before this project. 3 at K 29 ties an earlier code-golf answer. Those are not claimed as first discoveries. The citations are in the EML and One README.
