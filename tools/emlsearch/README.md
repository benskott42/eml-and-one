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

**`v1.6.0` MITM & Spine scaling upgrade (`src/main.rs`):**
- Replaced `HashMap` bucket indexes with `FxHashMap`, split the `(0, 0)` near-zero bucket into a sorted `val00` array with binary-search windowing, and replaced post-hoc hit deduplication with an atomic per-`(target, k)` hit cap (`MITM_CAP`, default 300; `SPINE_HEAP_CAP` for spine heap size).
- Scales cleanly to **`n = 19`** (`K ≤ 37` pool → **`K ≤ 75`** MITM reach), with per-target `kmax` and live progress logging.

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

## 1-variable `{1, x, E}` operator searcher (`src/bin/vargolf.rs`)

A multi-threaded bottom-up + MITM searcher for short unary EML circuits over `{1, x, E}` (pool up to `n = 11`, `K ≤ 21`, ~20.4M nodes, both `ln0` and `strict`). It evaluates each tree simultaneously at 4 complex sample points (`rhp` / `wide` / `nearreal`), deduplicates with a 128-bit coarse fingerprint, guards against fake `-∞` float underflows, and performs multi-point MITM last-gate inversion across 38 exact 1-gate, arithmetic, and projective Möbius wrappers:

```bash
cargo build --release --bin vargolf
```

Verified unary circuits found and checked to 110–120 digits in `mpmath` (lengths `ln0` / `strict`):
- **`sigma(x) = 1/(1+e^{-x})`**: `K = 29` (global) / `31` (strip `Im(e^x) ∈ (−π, π]`) — 17.3× shorter than compiler `K = 503` (plus 1-use global bit-opcodes at `K = 31` / `33`).
- **`softplus(x) = ln(1+e^x)`**: `K = 25` (global) / `27` (strip) — 11.3× shorter than compiler `K = 283`.
- **`sinh(x)`**: `K = 45` (near-real) / `55` (global) (`47` / `57` strict) — up to 52.6× shorter than compiler `K = 2369`.
- **`cosh(x)`**: `K = 49` (near-real) / `59` (strip) (`51` / `61` / `63` strict global) — up to 52.6× shorter than compiler `K = 2579`.
- **`tanh(x)`**: `K = 65` / `67` (`Im(x) ∈ (−π/2, π/2), x ≠ 0`) — 12.8× shorter than compiler `K = 831`.
- **`x/2` (`half`)**: `K = 29` / `31` on `ℝ \ {0}` and `|Im(e^e/x)| < π` (beating `best-known.json`'s global `K = 35` on that domain; global `ℂ \ {0}` remains `K = 35`).
- **`x³`**: `K = 25` strict (vs. `K = 53`); **`asinh(x)`**: `K = 99` / `101` (227× shorter than `K = 22,517`); **`cos(x)`**: `K = 201` (branch-independent, vs. `K = 1,109`); **`sin(x)`**: `K = 243` (branch-independent, vs. `K = 1,157`).

## 2-variable `{1, x, y, E}` operator searcher (`src/bin/vargolf2.rs`)

A multi-threaded bottom-up + MITM searcher for binary EML operators over `{1, x, y, E}` across 32 two-variable targets (`avg`, `hypot`, `log_y(x)`, `pow`, `logsumexp`, `x² ± y²`, `e^x ± e^y`, `x^{1/y}`, `√(xy)`, `x/(x − y)`, etc.):

```bash
cargo build --release --bin vargolf2
MITM_KMAX=65 ./target/release/vargolf2 8 0 8     # ln 0 allowed (~21s, 2.15M nodes)
MITM_KMAX=65 ./target/release/vargolf2 8 1 8     # strict no ln 0 (~19s, 2.15M nodes)
```

Verified 2-variable circuits (checked to 130 digits in `mpmath`, with Lean 4 proofs in `Eml.UnaryOps`):
- **`avg(x, y) = (x + y)/2`**: `K = 53` strict (`111111111EEE1EE11EE1EEEE1EE11111y1EEE1EEx1EE1EEE1EE1E`), beating the previous `K = 63` `ln 0` record by 10 tokens and eliminating `ln 0` (13.2× shorter than compiler `K = 699`).
- **`hypot(x, y) = √(x² + y²)`**: `K = 93` strict (9.9× shorter than compiler `K = 921`).
- **`e^x − e^y`**: `K = 7` strict (`xy1E1EE`, 3 gates); **`e^x + e^y`**: `K = 21` (`ln 0`) / `K = 23` strict.
- **`logsumexp(x, y) = ln(e^x + e^y)`**: `K = 27` (`ln 0`) / `K = 29` strict.
- **`x^{1/y}`**: `K = 25` strict (`111yEE1EE111xE1EEE1EE1E1E`); **`√(xy)`**: `K = 51` strict; **`x/(x − y)`**: `K = 23` strict (near-real) / `K = 27` strict (global).
