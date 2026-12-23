# emlsearch

A fast bottom-up search for short constant EML words, and an independent checker.

```bash
cargo build --release
SLOTS=3 CAND_CAP=400 ./target/release/emlsearch 21 0 targets.tsv 20 > deep-ln0.txt     # K ≤ 41, ln 0 allowed
SLOTS=3 CAND_CAP=400 ./target/release/emlsearch 21 1 targets.tsv 20 > deep-strict.txt  # K ≤ 41, no ln 0
python mkcands.py deep-ln0.txt > cands.tsv
python verify.py < cands.tsv > verified.tsv      # PASS needs agreement at 100 and 700 digits
python best.py verified.tsv                      # shortest verified word per target, beside best-known.json
```

`verify.py` is mpmath with the calculator's conventions (lower cut, ln 0 = −∞). It is a
numerical check, not a proof: a residue below about 10^(−680) still passes. At 250 digits it
passed the K 35 word `11111111E11E1EE1EEEEEE1E1E11E1E1EEE`, which is −9×10^(−307) − i(π − ε),
not −iπ. A new record also has to pass `acceptsConstantProgram` in `lib/eml/golf.ts`.

Results of the 2026-11-22 run are in `docs/search-k41.md`.

## Last-gate inversion (MITM)

Every word ends in one gate, eml(a, b) = t, and on the lower cut that means ln b = exp(a) − t. With the whole pool up to K 35 in memory, each `a` gives the `b` it needs, and `b` is looked up among all stored values. That reaches words up to K 71 whose two halves are each at most K 35:

```bash
MITM=1 MITM_KMAX=71 SLOTS=3 ./target/release/emlsearch 18 0 focus.tsv 18 > mitm-ln0.txt     # ~90 s, ~6 GB
MITM=1 MITM_KMAX=71 SLOTS=3 ./target/release/emlsearch 18 1 focus.tsv 18 > mitm-strict.txt
python firstpass.py mitm-ln0.txt mitm-strict.txt   # shortest word per target that passes 100 and 700 digits
```

The first run of this found −iπ (lower cut) without ln 0 at K 47: `11111E1E1EEEE11111111E1E1EEEE1E1E1EEE1EE11E1EEE`. The record had been K 55. Most float hits are impostors. The tolerance is 1e-11 and nothing is filtered by "best so far", because an early impostor must not hide a genuine longer word.

A component with absolute value ≤ 1e-12 shares one coarse bucket. A query that sits on that cut (its uncollapsed bit-bucket is the first nonzero tiny bucket, or a neighbor of it) also probes the other side, so a value just below 1e-12 still meets a value just above it. Queries deep in the zero bucket stay on bucket 0.

## Backward spine (`SPINE=1`)

After the pool is built, each target is expanded best-first along a spine of gates. The off-spine sibling is a stored word with K ≤ `SPINE_SIB_K` (default 13). `SPINE_DEPTH` (default 3) is how many gates may be peeled. `SPINE_KMAX` (default 63) is the longest word kept, `SPINE_TOL` (default 1e-11) the float check after the word is evaluated again with `eml`. `SPINE_CAP` (default 300) is the most hits kept per target per length.

Three goals walk the spine, on the lower cut (argument in [−π, π)), with ln 0 = −∞:

| goal | meaning | one step |
| --- | --- | --- |
| `VAL(V)` | the subword equals V | `eml(C, s)` → `EXP(V + ln s)` when s is finite and nonzero; s = 0 is ln 0 = −∞ and does not yield a finite exp goal. `eml(s, C)` → `VAL(exp(exp(s) − V))` when the log of C lies in [−π, π). |
| `EXP(W)` | `exp` of the subword is W ≠ 0 | `eml(C, s)` → `EXPEXP(W · s)`. `eml(s, C)` → `VAL(exp(exp(s)) / W)` with no branch loss. Also `VAL(Log W + 2πik)` for k ∈ {−1, 0, 1}. |
| `EXPEXP(Z)` | `exp(exp(subword))` is Z ≠ 0 | `EXP(Log Z + 2πik)` for k ∈ {−1, 0, 1}. |

`VAL` is looked up in the pool. `EXP` is looked up in a table of `exp` of every pool value, so a branch `2πik` past the three neighbors is not dropped. A sibling of −∞ (ln 0) has `exp(−∞) = 0`, so `eml(−∞, C)` is `VAL(exp(−V))`; `strict=1` drops that sibling. Visited goals are deduplicated (a handful of equal-cost paths are kept). Every hit is a `CAND` line in the same shape as the bottom-up search. `strict=1` refuses ln 0.

```bash
# small pool, rediscover -2 (K 25), -3 (K 35), -iπ (K 45); strict=1 uses a K 27 pool for -iπ at K 47
./target/release/emlsearch spine-selftest          # strict 0, 12 leaves
./target/release/emlsearch spine-selftest 1        # strict 1, 14 leaves

# hunt below the open records. store_leaves 16 is K ≤ 31, enough for a depth-3 spine to reach them
SPINE=1 SPINE_DEPTH=3 SPINE_SIB_K=13 SPINE_KMAX=47 SLOTS=3 \
  ./target/release/emlsearch 16 0 /tmp/open6.tsv 16 > spine-ln0.txt
SPINE=1 SPINE_DEPTH=3 SPINE_SIB_K=13 SPINE_KMAX=47 SLOTS=3 \
  ./target/release/emlsearch 16 1 /tmp/open6.tsv 16 > spine-strict.txt
python firstpass.py spine-ln0.txt spine-strict.txt
```

## Evolutionary & Tamari bit-search (`src/bin/evolve.rs`)

A multi-threaded evolutionary searcher over valid Dyck binary programs (~2.5M evals/s on 16 cores) using four validity-preserving moves: Tamari tree rotations, Dyck subtree crossover, mined bit-opcode wrap/unwrap (`exp`, `exp−1`, `ln`, `e−X`, `X−1`, `0x3522`, `0x1a8c`), and value-guided subtree shrinking:

```bash
cargo build --release --bin evolve
./target/release/evolve --secs 30 --seed 1           # ln 0 allowed
./target/release/evolve --secs 30 --seed 1 --strict  # no ln 0
```

Pair with `npx tsx scripts/binary-mine.ts` (bit-motif & Tamari lattice miner) and `verify.py` (100/700-digit mpmath checker). Verified strict exact constructions found by `evolve` include `ln 3` at `K = 35` (`0x7fe262644`) and `√3` at `K = 71` (`0x7fc4c84ffe2626444a`).
