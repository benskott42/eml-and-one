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

- `fuzz.ts` exits with `1` if any expression disagrees between in-process evaluation and worker-wire evaluation. A refusal on one route and an answer on the other is not a disagreement of value: it is printed as `REFUSAL DIFF` and counted in `refusalDiffs`, and a certified value the page refused is written to the JSON `rows` so the oracle checks it. Two answers that differ, or a status split that is not refused-versus-answered, still exit `1`.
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

The generator also writes one `ballExactReport` per source, at the same node cap and deadline as the fixture. A row fails only when every ball excludes the truth, a certified report part excludes it, a certified part's shown text does not parse, or a throw is not the named deadline or the named node cap. A row with one ball on the truth and another off it does not fail on its own. A miss below 1e-3 relative is rechecked at 5,000 and 10,000 digits. A bank-sized miss is rechecked at the alternate precisions (`ALT_DPS`, 5,000, and 10,000): a ball or a certificate that matches a precision where mpmath itself changes bank is not a failure. `python3 tools/fuzz/near-cut-oracle.py --self-test` checks a right-and-wrong row whose report certifies the wrong bank, a single wrong ball, a right-and-wrong row whose report refuses, a right-and-wrong row whose report certifies the right bank, an exact-on-cut ball that passes only because of the alternate-precision recheck, and a certified report whose shown text does not parse. The fixture fails if the certified count drops below 135.

## Permission and hint strip (`strip-facts.ts`)

Re-reads one named set with the exact-integer permission, the recognized-word mark, library meanings, the decade hint, and precision notes removed. The set is `generateFuzzCases(40, seed 1)`, `generateSumNoteCases(40, seed 1)`, and every row of `fixtures/near-cut-vectors.json`. The reader is the shipped ball report. A different certified value exits 1. A weaker certificate or a refusal does not.

```bash
npx tsx tools/fuzz/strip-facts.ts --json tools/fuzz/fixtures/strip-facts-run.json
EML_STRIP_MUTANT=value npx tsx tools/fuzz/strip-facts.ts
EML_STRIP_MUTANT=weaker npx tsx tools/fuzz/strip-facts.ts
EML_STRIP_MUTANT=bound-excludes npx tsx tools/fuzz/strip-facts.ts
```

`bound-excludes` forges a 12-digit bound that does not contain the certified value. That exits 1. A bound that contains the value does not. `EML_STRIP_MUTANT=stale` lists a row that did not change a certified value and exits 1.

## Filed tripwire failures

`lib/eml/checks/218-filed-negative-zero.json` is the route-agreement list. `tools/fuzz/fixtures/strip-filed.json` is the permission-strip list. `tools/fuzz/fixtures/key-check-filed.json` is the key-check list for `fuzz.ts`, `containment.ts`, and the 389-row strip set. Each list is exact: an unlisted failure exits 1, and a listed id that did not fail exits 1.

```bash
EML_218_MUTANT=1 EML_ONLY_BLOCK=218 npx tsx lib/eml/check.ts
EML_218_MUTANT=swap EML_ONLY_BLOCK=218 npx tsx lib/eml/check.ts
EML_STRIP_MUTANT=value npx tsx tools/fuzz/strip-facts.ts --limit 1
EML_STRIP_MUTANT=stale npx tsx tools/fuzz/strip-facts.ts --limit 1
EML_KEY_FILED_MUTANT=unlisted npx tsx tools/fuzz/fuzz.ts --count 1
EML_KEY_FILED_MUTANT=stale npx tsx tools/fuzz/fuzz.ts --count 1
EML_KEY_FILED_MUTANT=unlisted npx tsx tools/fuzz/strip-facts.ts --limit 1
EML_KEY_FILED_MUTANT=stale npx tsx tools/fuzz/strip-facts.ts --limit 1
```

`--obligations` strips one obligation kind at a time over that same set and writes which kinds change a certified value. A weaker certificate or a refusal does not. The report fixes nothing and is not a stage-5 classification.

```bash
npx tsx tools/fuzz/strip-facts.ts --obligations --json tools/fuzz/fixtures/fact-tripwires-load-bearing.json --report tools/fuzz/fact-tripwires-load-bearing.md
```

`.github/workflows/fact-tripwires.yml` runs the named strip with `EML_KEY_CHECK=1`, then that obligations command, and fails if the report differs from the commit. The job timeout is 90 minutes. It runs on pull requests that touch `lib/eml/**`, `tools/fuzz/**`, or the workflow, nightly at 05:23 UTC, and on `workflow_dispatch`. The dispatch input `plant` defaults to `none`. `unlisted` sets `EML_STRIP_MUTANT=value`. `stale-report` adds a line after the report is regenerated. `fact-tripwires-self-test` runs on pull requests and the nightly schedule. Its unlisted plant is `EML_STRIP_MUTANT=value --limit 1` (fuzz-0, through the filed-list check) and must exit 1 with `FAIL strip different certified value`. Its stale listing is `EML_STRIP_MUTANT=stale --limit 1` and must exit 1 with `FAIL strip stale`. Its stale report appends a line to the committed report and requires `git diff --exit-code` to exit 1. It does not regenerate the report. Pull requests also run it when `package.json` or `package-lock.json` changes.

## Input robustness (`parse-fuzz.ts`)

Random and mangled text into the expression field, the x and y fields, and the program field, through the same calls the calculator makes (`compileSubmission` + `entry`, `parseProgramInput` + `unrankProgram` / `nodeFromRpn`):

```bash
npx tsx tools/fuzz/parse-fuzz.ts --count 20000 --seed 1
```

Every input must work or fail with the calculator's own error (an `EmlError`, or a `RangeError` from the program field). Any other exception, which would reach the screen as an internal message, and any input slower than `--slow-ms` (default 4000) is a finding, and the run exits with `1`. `FUZZ_FULL=1` prints long inputs whole. It found that `x·x·…·x` with `x = 1e1000000` took 32 s to compile on the page's main thread (check 116).

