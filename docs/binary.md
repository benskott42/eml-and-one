# Binary Representation of Constant EML Programs

Every constant EML program built from the two keys `1` and `EML` has an exact binary encoding:

- `1` key → bit **`1`**
- `EML` key → bit **`0`**

Reading the RPN press string as an unsigned binary integer turns every constant EML circuit into a positive integer.

## The Dyck-Prefix Binary Sequence

A `(2g + 1)`-bit integer `N` is a valid constant EML program of `g` gates without rotation if and only if:

1. Its bit length is odd (`2g + 1`),
2. Its popcount is `g + 1` (one more `1` than `0`), and
3. Every prefix has strictly more `1`s than `0`s (so the RPN stack height stays `≥ 1` and finishes at `1`).

For `g = 0, 1, 2, 3, ...`, the count of valid `(2g + 1)`-bit integers is the Catalan number $C_g$:

| Gates `g` | Length `K = 2g + 1` | Count $C_g$ | Valid binary integers (decimal) |
|---:|---:|---:|---|
| 0 | 1 | 1 | `1` |
| 1 | 3 | 1 | `6` (`0x6`) |
| 2 | 5 | 2 | `26`, `28` |
| 3 | 7 | 5 | `106`, `108`, `114`, `116`, `120` |

Within a fixed length `K = 2g + 1`, the Catalan program rank `#N` (`1 < E`) and the binary integer value (`1 > 0`) are **strictly anti-monotonic**: higher program number means lower binary value. `lib/eml/binary.ts` provides the exact bijection (`binaryToRank` / `rankToBinary`) and an $O(K)$ stepper (`nextBinaryProgram`).

## Cycle Lemma Orbits

There are $\binom{2g+1}{g+1} = (2g+1) C_g$ bitstrings of length `2g + 1` with `g + 1` ones. By Raney's Cycle Lemma, they partition into $C_g$ disjoint cyclic-shift orbits of size `2g + 1`, each containing **exactly one** valid EML program.

For example, `0x4e` (`1001110₂`) is not a valid program as written, but rotating left by 3 bits produces `1110100₂ = 0x74 = 116` (`0`). The calculator's program loader accepts `0x...` hex and `0b...` binary strings directly and applies this rotation automatically.

## Bit-Level Algebraic Opcodes & Mined Motifs

Wrapping any valid binary EML program $p$ in a bit circumfix `prefix · p · suffix` produces a valid binary program that applies a unary algebraic function directly at the bit level (implemented in [`lib/eml/binary-ops.ts`](../lib/eml/binary-ops.ts) and interactively disassembled in `CircuitInspector`):

| Opcode | Bit circumfix (`prefix · X · suffix`) | Δ bits | Algebraic action | Notes / `best-known.json` sightings |
|---|---|---:|---|---|
| `exp` | `X · 10` (`(N << 2) \| 0b10`) | +2 | $\exp(X)$ | Proved in `Eml.Binary` / `Eml.BinaryAlgebra` (`e^2`) |
| `eMinusLn` | `1 · X · 0` | +2 | $e - \ln(X)$ | Proved in `Eml.Binary` |
| `expMinus1` | `X · 1100` (append `0xc`) | +4 | $\exp(X) - 1$ | `0x7d0` (`−∞`) → `0x7d0c` (`−1`); `0x1fa1a8` (`+iπ`) → `0x1fa1a8c` (`−2`) |
| `eMinus` | `1 · X · 100` | +4 | $e - X$ | Exact on lower strip $\operatorname{Im} X \in [-\pi, \pi)$; proved in `Eml.BinaryAlgebra` |
| `ln` | `11 · X · 0100` (`11…0x4`) | +6 | $\ln(X)$ | `2` (`0x7e264`) → `ln 2` (`0x1fe2644`); `3` (`0x1fe26264`) → `ln 3` (`0x7fe262644`) |
| `dec` | `11 · X · 01001100` (`11…0x4c`) | +10 | $X - 1$ | Exact on $\mathbb{C} \setminus \{0\}$; proved in `Eml.BinaryAlgebra` |
| `neg` | `11111010000 · X · 100` | +14 | $-X$ | Uses `ln 0 = −∞`; exact on $\operatorname{Im} X \in [-\pi, \pi)$ |
| `inv` | `11111010000 · X · 010` | +14 | $1/X$ | Uses `ln 0 = −∞`; exact on $\mathbb{C} \setminus \{0\}$ |
| `mobiusSub` | `11101 · X · 010100010` | +14 | $\frac{X}{X - 1}$ | Proved in `Eml.Binary` / `Eml.BinaryAlgebra`; $e^e$-cancelling Möbius involution (no `ln 0`) |
| `mobiusOneMinus` | `11 · X · 011010100010` | +14 | $\frac{X}{1 - X}$ | Proved globally on $\mathbb{C}\setminus\{0,1\}$ in `Eml.Binary` / `Eml.BinaryAlgebra` (no `ln 0`) |
| `mobiusNeg` (`0x1a8c`) | `11 · X · 01101010001100` | +16 | $\frac{2X - 1}{1 - X}$ | Proved globally on $\mathbb{C}\setminus\{0,1\}$ in `Eml.BinaryAlgebra` (`−2`, `−3/2`, `−3`, `−5/3`) |
| `invSub1` | `11101 · X · 01010001100` | +16 | $\frac{1}{X - 1}$ | $x/(x-1) - 1$; swaps outer `10`→`1100` of `mobiusSub` (no `ln 0`) |
| `negStrict` | `111 · X · 1000100110100` | +16 | $-X$ | Strict negation without `ln 0` for $X \neq e$ and $\operatorname{Im} X \in [-\pi, \pi)$ (`pi-strict`) |
| `invStrict` | `111 · X · 0010011010010` | +16 | $1/X$ | Strict reciprocal without `ln 0` on $\mathbb{C} \setminus \{0, e^e\}$ |
| `inc` | `111111000100 · X · 100100` | +18 | $X + 1$ | Exact on $\operatorname{Im} X \in (-\pi, \pi)$ without `ln 0` |
| `mobiusHalf` (`0x3522`) | `11101 · X · 011010100100010` | +20 | $\frac{X}{2X - 1}$ | Proved in `Eml.BinaryAlgebra` (`1/2`, `1/3`, `2/3`; `0xd48c` swaps outer `10`→`1100` for $\frac{1-X}{2X-1}$) |

- **Infinite positive-integer family (proved in Lean 4 without `ln 0`)**:
  Starting from $e - 1$ (`11100₂`), applying `dec` ($X - 1$) $n - 1$ times and wrapping with `eMinus` ($e - X$) produces an explicit $(10n - 1)$-bit binary program evaluating to $n$ in plain $\mathbb{C}$ for **every** $n \ge 1$ (`Eml.BinaryAlgebra.evalRpn_intProgramBits`):
  - `2` (K 19) = `0x7e264`
  - `3` (K 29) = `0x1fe26264`
  - `4` (K 39) = `0x7fe2626264`
  Each increment inserts one `26` byte (`01001100` shifted across nibble boundaries) and prepends `11`.

## Coding Theory, Tamari Lattice & Search Tools

- **Suffix-free (reverse-instantaneous) code**: proved in [`Eml.Binary.valid_suffix_free`](../formal/lean/Eml/Binary.lean) — no valid binary EML program is a proper suffix of another.
- **Tamari lattice & binary integer order**: rotating `E(E(A, B), C)` → `E(A, E(B, C))` (`[A][B]0[C]0` → `[A][B][C]00`) preserves length $K$ and popcount, and **strictly increases** the unsigned binary integer value (`Eml.Binary.tamari_bitsToNat_lt`). Across $K = 5..13$ (mined via `npx tsx scripts/binary-mine.ts`), median Tamari complex jump stays near $11\text{–}13.4$ while the closest finite Tamari pair tightens to $|\Delta z| = 5.71 \times 10^{-7}$ at $K = 13$ (`0x1d68` ↔ `0x1d70`).
- **Interactive playground**: `CircuitInspector` disassembles bit opcodes, supports one-click bit wrapping, clickable Tamari rotations on the binary tree, and optional Dyck-height pentatonic audio; `ComplexMap` renders a pan/zoom Catalan Constellation `<canvas>` up to $K \le 19$ (6,918 trees) with gate-count, binary-skew, and opcode color lenses plus Tamari edge overlay; `BinaryPlayground` adds an interactive Raney Cycle-Lemma wheel and lossless UTF-8 ↔ EML Complex Number Catalan codec.
- **Evolutionary bit-search (`tools/emlsearch/src/bin/evolve.rs`)**: runs validity-preserving Tamari rotations, Dyck subtree crossover, and mined bit-opcode mutations (~2.5M evals/s). Verified exact strict constructions include `ln 3` at $K = 35$ (`0x7fe262644`) and `√3` at $K = 71$ (`0x7fc4c84ffe2626444a`), alongside extreme near-misses such as a 194-digit approximation to `−iπ` at $K = 41$.

## Binary Atlas of `best-known.json` Constants

| Constant | `K` | Depth | Max stack | Hex (`0x…`) | Program `#` |
|---|---:|---:|---:|---|---:|
| `1` | 1 | 0 | 1 | `0x1` | `#0` |
| `e` | 3 | 1 | 2 | `0x6` | `#1` |
| `0` | 7 | 3 | 3 | `0x74` | `#5` |
| `−∞` | 11 | 5 | 5 | `0x7d0` | `#24` |
| `−1` | 15 | 6 | 5 | `0x7d0c` | `#242` |
| `2` | 19 | 8 | 6 | `0x7e264` | `#2431` |
| `+iπ` | 21 | 7 | 6 | `0x1fa1a8` | `#7948` |
| `−2` | 25 | 8 | 6 | `0x1fa1a8c` | `#98362` |
| `ln 2` | 25 | 11 | 8 | `0x1fe2644` | `#85587` |
| `3` | 29 | 12 | 8 | `0x1fe26264` | `#1086729` |
| `1/2` | 29 | 10 | 7 | `0x1df43522` | `#2246702` |
| `−1/2` | 29 | 10 | 7 | `0x1fd0c6a2` | `#1131653` |
| `−ln 2` (strict) | 29 | 11 | 7 | `0x1fd44d48` | `#1119665` |
| `−3` | 35 | 12 | 8 | `0x7f8991a8c` | `#52112013` |
| `1/3` | 35 | 12 | 8 | `0x77e863522` | `#108304485` |
| `ln 3` | 35 | 15 | 10 | `0x7fe262644` | `#49253863` |
| `4` | 39 | 16 | 10 | `0x7fe2626264` | `#664559518` |
| `2/3` | 39 | 14 | 9 | `0x77f1323522` | `#1473445293` |
| `−1/3` | 41 | 14 | 9 | `0x1dfc4c8d48c` | `#5474536393` |
| `5/2` (strict) | 43 | 12 | 8 | `0x74fe268d464` | `#24657783127` |
| `−5/2` (strict) | 43 | 14 | 9 | `0x7fc4d1a8c4c` | `#9326299933` |
| `−5/3` (strict) | 43 | 14 | 9 | `0x7fc4c4d1a8c` | `#9326848462` |
| `−iπ` | 45 | 11 | 7 | `0x1f50fa1f50a8` | `#51983093531` |
| `i` | 57 | 15 | 9 | `0x1ff13213fa1a84a` | `#99292101684726` |
| `i` (strict) | 59 | 15 | 9 | `0x7fc4c84fea2684a` | `#376866967238517` |
| `√2` | 61 | 16 | 10 | `0x1ff13213fe26444a` | `#1432982456885549` |
| `π²` | 71 | 17 | 11 | `0x7d0ffd0d413f435094` | `#1829718023252259562` |
| `π` | 91 | 17 | 10 | `0x7d0ff89909fd0d427e86a12` | `#1330521766053828320578489` |
| `π` (strict) | 97 | 21 | 12 | `0x1ffe26427f513427ea26844d2` | `#46023054260980354864901655` |
