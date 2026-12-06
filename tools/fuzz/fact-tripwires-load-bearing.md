npx tsx tools/fuzz/strip-facts.ts --obligations --json tools/fuzz/fixtures/fact-tripwires-load-bearing.json --report tools/fuzz/fact-tripwires-load-bearing.md

# Load-bearing obligations

Measured on main `0d38072ec7fddbf383255e757631328171f1e37d`. Set `generateFuzzCases(40,1)+generateSumNoteCases(40,1)+near-cut-vectors` (389 rows).
One obligation kind is removed at a time. The other facts stay.

This report fixes nothing. It is not a stage-5 classification.

A kind is load-bearing when stripping it changes a certified value. A weaker certificate or a refusal is not. A kind the set never carries is not exercised.

27 kinds: 0 load-bearing, 25 not load-bearing, 2 not exercised, 7 top-level unclassified, 18 nested notes.

## Load-bearing

None.

## Not load-bearing

Stripping these changed no certified value. Counts are same, weaker, refined, refused, uncertified, and rows that carried the fact.

| Kind | Fact | same | weaker | refined | refused | uncertified | stripped rows |
| --- | --- | --- | --- | --- | --- | --- | --- |
| beside-sum | beside sum | 190 | 0 | 0 | 2 | 197 | 2 |
| built-real-sum | built real sum | 192 | 0 | 0 | 0 | 197 | 348 |
| built-real-sub | built real sub | 192 | 0 | 0 | 0 | 197 | 268 |
| built-cos-arg | built cos arg | 192 | 0 | 0 | 0 | 197 | 2 |
| built-exp-arg | built exp arg | 192 | 0 | 0 | 0 | 197 | 286 |
| built-ln-arg | built ln arg | 192 | 0 | 0 | 0 | 197 | 204 |
| built-one-plus | built one plus | 192 | 0 | 0 | 0 | 197 | 333 |
| built-one-minus | built one minus | 192 | 0 | 0 | 0 | 197 | 54 |
| built-negation-of | built negation | 192 | 0 | 0 | 0 | 197 | 144 |
| built-neg-of | built neg | 192 | 0 | 0 | 0 | 197 | 346 |
| unverified | unverified mark | 192 | 0 | 0 | 0 | 197 | 23 |
| exact-unsure | exact-unsure mark | 192 | 0 | 0 | 0 | 197 | 1 |
| depends-unverified | depends-unverified mark | 192 | 0 | 0 | 0 | 197 | 23 |
| proven-real | proven real | 192 | 0 | 0 | 0 | 197 | 2 |
| series-shortcut | series shortcut | 192 | 0 | 0 | 0 | 197 | 61 |
| series-error | series error | 192 | 0 | 0 | 0 | 197 | 57 |
| lost-tiny | lost tiny | 192 | 0 | 0 | 0 | 197 | 282 |
| two-scaled | two scaled | 192 | 0 | 0 | 0 | 197 | 15 |
| scaled-shell | scaled shell | 192 | 0 | 0 | 0 | 197 | 16 |
| lifted-combine | lifted combine | 192 | 0 | 0 | 0 | 197 | 15 |
| infinity | infinity | 192 | 0 | 0 | 0 | 197 | 18 |
| imag-rational | imaginary rational | 192 | 0 | 0 | 0 | 197 | 116 |
| real-sign | real sign | 192 | 0 | 0 | 0 | 197 | 299 |
| pole-sign | pole sign | 192 | 0 | 0 | 0 | 197 | 5 |
| div-operands | quotient operands | 192 | 0 | 0 | 0 | 197 | 183 |

## Not exercised

The named set never carried these facts. Stripping them is not a measurement.

| Kind | Fact | same | weaker | refined | refused | uncertified | stripped rows |
| --- | --- | --- | --- | --- | --- | --- | --- |
| built-sqrt-arg | built sqrt arg | 192 | 0 | 0 | 0 | 197 | 0 |
| complex-zero | complex-zero mark | 192 | 0 | 0 | 0 | 197 | 0 |

## Unclassified

These fields are not stripped, and they are not a part of a measured kind.

- `series-meaning`: Not stripped. Read at lib/eml/ball-engine.ts:1441, lib/eml/ball-engine.ts:1794, and lib/eml/ball-report.ts:69.
- `decimal`: Not stripped. Exact-value fact at lib/eml/facts.ts:108.
- `rational`: Not stripped. Exact-value fact at lib/eml/facts.ts:110.
- `gaussian`: Not stripped. Exact-value fact at lib/eml/facts.ts:112.
- `angle`: Not stripped. Exact-value fact at lib/eml/facts.ts:101.
- `imaginaryUnit`: Not stripped. Exact-value fact at lib/eml/facts.ts:103.
- `lowering-range`: Not stripped. Ranges and the float beside them at lib/eml/lowering.ts:56-58.

## Nested notes

These notes sit inside a measured kind, or they are not an independent strip. The harness does not measure them on their own.

- `infinity.maybe`: Nested in the infinity fact. The harness strips infinity as one kind.
- `infinity.kind`: Nested in the infinity fact. The harness strips infinity as one kind.
- `infinity.sign`: Nested in the infinity fact. The harness strips infinity as one kind.
- `infinity.quarter`: Nested in the infinity fact. The harness strips infinity as one kind.
- `infinity.magnitude`: Nested in the infinity fact. The harness strips infinity as one kind.
- `imagRational.n`: Nested in the imaginary rational. The harness strips imag-rational as one kind.
- `imagRational.d`: Nested in the imaginary rational. The harness strips imag-rational as one kind.
- `beside-sum.huge`: Nested in the beside sum. The harness strips beside-sum as one kind.
- `beside-sum.other`: Nested in the beside sum. The harness strips beside-sum as one kind.
- `beside-sum.op`: Nested in the beside sum. The harness strips beside-sum as one kind.
- `realSum.left`: Nested in the built real sum. The harness strips built-real-sum as one kind.
- `realSum.right`: Nested in the built real sum. The harness strips built-real-sum as one kind.
- `realSum.gen`: Nested in the built real sum. The harness strips built-real-sum as one kind.
- `realSub.left`: Nested in the built real sub. The harness strips built-real-sub as one kind.
- `realSub.right`: Nested in the built real sub. The harness strips built-real-sub as one kind.
- `realSub.gen`: Nested in the built real sub. The harness strips built-real-sub as one kind.
- `one.integer`: ONE's integer is the one-node, not a recorded fact. The harness does not strip ONE.
- `precisionByStruct`: Structural registry of precision notes. Clearing it does not take the note off a node, and a later rebuild still finds it. Not an independent strip.

## Not this report

Permission and hint fields. The AC-3 strip removes them. They are not obligation kinds.

- `integer`: Exact-integer permission, including its marked bit and value. The AC-3 strip removes the whole fact.
- `recognized`: Recognized-word permission. The AC-3 strip removes it.
- `meaning`: Library meaning. The AC-3 strip removes it.
- `invMeaning`: Inverse library meaning. The AC-3 strip removes it.
- `decade`: Precision hint. The AC-3 strip removes it.
- `precisionNote`: Precision note on the node. The AC-3 strip removes it.
