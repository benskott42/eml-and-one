# Engine Fuzzer (`tools/fuzz`)

Deterministic expression fuzzer for comparing EML exact-engine behavior in-process, across the worker wire (`packCircuit` → `unpackCircuit`), and against 2,500-digit `mpmath`.

## Quick start

Run 500 deterministic expressions (random trees, huge/tiny scales, cut-adjacent points, and poles/exact angles) in-process and through the worker wire:

```bash
npx tsx tools/fuzz/fuzz.ts --count 500 --seed 1
```

Save a JSON report to compare certified/unverified counts before and after an engine change, or to check every certified value against `mpmath`:

```bash
npx tsx tools/fuzz/fuzz.ts --count 1000 --seed 1 --json /tmp/fuzz.json
python3 tools/fuzz/oracle.py /tmp/fuzz.json
```

## Exit codes

- `fuzz.ts` exits with `1` if any expression disagrees between in-process evaluation and worker-wire evaluation.
- It then reads everything a second time, compiling 20 expressions before reading the first, and exits with `1` if any result differs from the immediate reading (`lateMismatches`). A result must not depend on what was compiled after it.
- Last, it runs both readings over 200 generated sums and differences (`generateSumNoteCases` in `generate.ts`), and exits with `1` on either kind of mismatch (`noteWireMismatches`, `noteLateMismatches`). These rest on notes the compiler leaves on sum nodes, which the random trees rarely exercise: half have an infinite operand beside a sum with an angle such as `5π/4`, the rest are tiny (power-of-ten lifted) sums and huge integers beside non-integers. The count does not follow `--count`, and they take about 20 s per seed. They have their own seeded stream and run after everything else, so the other expressions, their results and the JSON `rows` (what `oracle.py` reads) are unchanged. The JSON report lists only their failures, as `noteFailures`; they are not checked against `mpmath`. Against the engine before PR #186, every one of 16 seeds tried failed.
- `oracle.py` exits with `1` if any certified finite value differs from 2,500-digit `mpmath` by more than `1e-10` relative error. It also checks each part on its own: a part certified as exact 0 is wrong when the true part is above the 480-digit cap (`1e-470` relative to the value), and a nonzero part must match to `1e-10` of itself. The whole-value test cannot see a dropped tiny part (`-5` against `-5 - 1e-236 i`).

## Random-precision ball containment (`containment.ts` + `containment-oracle.py`)

Evaluates `engineEnclose` at a deterministic random precision `P ∈ [40, 60, 80, 120, 180, 240, 320, 480]` and `words ∈ [true, false]` per expression, and checks that the 2,500-digit `mpmath` value lies inside at least one candidate rectangle `[v - r, v + r]` for both `re` and `im`:

```bash
npx tsx tools/fuzz/containment.ts --count 500 --seed 201 --json /tmp/containment.json
python3 tools/fuzz/containment-oracle.py /tmp/containment.json
```

A miss is rechecked at 5,000 and 10,000 digits before it is reported: mpmath's rounding dust (`sqrt(tan(pi))` is exactly 0) shrinks as the precision grows, while a real miss keeps its size.

## Near-cut signs (`near-cut.ts` + `near-cut-oracle.py`)

One expression for every branch cut in `lib/eml/library.ts`, at three sizes of a cancelled offset `(pi ± exp(-N)) - pi` with `N ∈ {50, 300, 2000}`. The offset sits on the imaginary part, and again on the real part. `c` is on the cut, at each finite branch point, and just past it, including magnitude `10^300`. Powers include `^i`, `^(1/2)`, and `^(1/3)`. `hypot(z, 1)` is sampled where `z²+1` meets the negative axis, and an imaginary-axis cut is also written with the offset first. Each call is also checked as `f+1`, `f-1`, and `(f+sin(10^(-300)))*1`, the compositions that collapse two cut banks to one sign. Two of those are fixed seeds: `atanh(2+i*((pi+exp(-2000))-pi))+1` and `(ln(-4+i*((pi-exp(-2000))-pi))+sin(10^(-300)))*1`. Precisions are 120, 240 and 480, with `words` on. The mpmath side is read at 2,500 digits, above the ~869 digits `exp(-2000)` needs.

`fixtures/near-cut-vectors.json` is a separate checked-in table. `near-cut-fixture.ts` certifies each row with `ballExactReport`. An exact-on-cut row may refuse. Every certificate has to contain the table's value, sign included. A miss prints the id and the expression.

```bash
npx tsx tools/fuzz/near-cut-fixture.ts
npx tsx tools/fuzz/near-cut.ts --json /tmp/near-cut.json
python3 tools/fuzz/near-cut-oracle.py /tmp/near-cut.json
```

The oracle judges every ball. A ball that contains the mpmath value never fails, radius included. It fails only when the interval excludes the truth, which includes a sign that is certainly wrong. A row with one right ball and one wrong ball fails. A tiny miss is rechecked at 5,000 and 10,000 digits. `python3 tools/fuzz/near-cut-oracle.py --self-test` checks a synthetic all-right row and a synthetic right-and-wrong row. The fixture fails if the certified count drops below the floor for the engine under test (169 at 6b8f131, 139 with PR #195). A thrown error is a refusal only for the named deadline or the named node cap.

## Input robustness (`parse-fuzz.ts`)

Random and mangled text into the expression field, the x and y fields, and the program field, through the same calls the calculator makes (`compileSubmission` + `entry`, `parseProgramInput` + `unrankProgram` / `nodeFromRpn`):

```bash
npx tsx tools/fuzz/parse-fuzz.ts --count 20000 --seed 1
```

Every input must work or fail with the calculator's own error (an `EmlError`, or a `RangeError` from the program field). Any other exception, which would reach the screen as an internal message, and any input slower than `--slow-ms` (default 4000) is a finding, and the run exits with `1`. `FUZZ_FULL=1` prints long inputs whole. It found that `x·x·…·x` with `x = 1e1000000` took 32 s to compile on the page's main thread (check 116).

