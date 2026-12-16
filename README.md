# EML and One

a two-button calculator

Two keys. The 1 key is the bit 1. The EML key is the bit 0. Every other key is a shortcut that presses those two. A program is a circuit of the operator

```
eml(x, y) = exp(x) − ln(y)
```

with the constant 1. EML is the operator introduced in arXiv:2603.21852, [https://arxiv.org/abs/2603.21852](https://arxiv.org/abs/2603.21852).

## Status

`v1.4.2` is the final v1 release. The project is in maintenance mode: CI runs on pull requests and the differential mpmath fuzzer runs weekly. See [CHANGELOG.md](CHANGELOG.md), [docs/known-limitations.md](docs/known-limitations.md), and [docs/verification.md](docs/verification.md).

Exact mode is the default. It evaluates the circuit you see with the **ball-arithmetic engine** (adaptive 120–480 digit complex rectangle enclosures with outward rounding, paired with an exact algebraic layer for recognized operations and constants). Each real and imaginary part is certified independently: a part whose interval excludes 0 prints only the digits its enclosure proves (constants such as `i` and `π` display their proved digits unless reduced to an exact algebraic point), and a part whose interval contains 0 without an exact-layer derivation shows `0 to N digits` (`|part| < 10^(−N)`) rather than a bare `0`. Residuals are never silently snapped to 0; branch cuts, overflows, and unverified series shortcuts refuse ("could not verify") instead of printing uncertified digits. See [docs/known-limitations.md](docs/known-limitations.md). Float mode is a hardware view of the same gates. When the two disagree beyond what float can claim, the float stays on screen and the exact value is shown beside it.

## Branch

Inside eml, the log of a negative real, including both signs of zero, uses argument −π. The composed logarithm is the principal logarithm, so its imaginary part lies in (−π, π].

`rotSub(a, b)` is the construction used for variable subtraction, and the same scale is used for addition. It needs ln 0 = −∞. Infinities in the rest of that argument carry no phase: exp(+∞ + iθ) = +∞. That phase-free model is not enough when b = 0. sub(5, 0) and add(5, 0) are NaN unless the infinity from ln 0 keeps a direction, so b = 0 needs directed infinities. The argument uses the unwinding number of Corless and Jeffrey, “The unwinding number”, ACM SIGSAM Bulletin 30(2):28–35, 1996, [doi:10.1145/235699.235705](https://doi.org/10.1145/235699.235705). The proof, including that exception, is in [docs/rotsub.md](docs/rotsub.md).

The log-as-floor device is due to Cappallo, arXiv:2609.10592, [https://arxiv.org/abs/2609.10592](https://arxiv.org/abs/2609.10592). What this project claims is the construction of subtraction for b ≠ 0, not that device. b = 0 needs a directed infinity.

## Records

K is the RPN length: one token for each leaf and each eml. Every record below is on the lower cut, Arg in [−π, π), with ln 0 = −∞. On this cut −iπ becomes +iπ under the principal Log. 0, −1, 2, +iπ on this cut, −2, ln 2, −e, 1/e, e + 1, and e² are proved minimal, as summarized in [docs/minimality.md](docs/minimality.md). Everything else below is shortest known. A record that uses ln 0 = −∞ says so. No record here depends on Schanuel's conjecture.

These lengths were already public. They are not claimed as first discoveries. The search in this project also finds them, under the ln 0 policy named with each one.

- ±iπ at K 21 was posted on Hacker News before this project. On this cut the K 21 word is +iπ. Under the principal log it is −iπ. With ln 0 = −∞ that word is proved minimal at K 21: `python tools/minimality/decide.py --open` excludes all 6918 programs with K ≤ 19 (2026-11-22). CI checks it as `decide.py --word 111111E1EEEE11E1E1EEE --upto 19 --expect ipi`. Without ln 0, +iπ on this cut is proved minimal at K 23: the only K 21 programs that are not excluded take ln 0 (2026-11-24, with [tools/minimality/towers.py](tools/minimality/towers.py) for 16 tower programs). CI checks that as `decide.py --word 111111E1E1EEE1EE11E1EEE --upto 21 --strict --expect ipi`.
- 3 at K 29 ties Kaseorg's code-golf answer.
- 0 at K 7, −1 at K 15 and K 17, and 2 at K 19 tie the paper. They are proved minimal on the lower cut, Arg in [−π, π), towers included, with ln 0 = −∞. On this cut −iπ becomes +iπ under the principal Log. The proof is computer-assisted: [docs/minimality.md](docs/minimality.md). 0 at K 7 excludes every program with K ≤ 5. −1 at K 15 is proved minimal and uses ln 0. Without ln 0, −1 is proved minimal at K 17. 2 at K 19 excludes every one of the 2056 programs with K ≤ 17. CI checks that as `decide.py --word 111111EEE1EE11EE1EE --upto 17 --expect 2`.

Ours, labelled as above:

| value | K | status |
| --- | --- | --- |
| −2 | 25 | proved minimal, with ln 0 = −∞ ([docs/minimality.md](docs/minimality.md); the tower programs take runs of up to 5.5 million bits). CI checks it as `decide.py --word 111111E1EEEE11E1E1EEE11EE --upto 23 --expect -2`. Without that value, K 27 is shortest known: all but two K 25 programs are excluded, and that scan is not a CI step. |
| ln 2 | 25 | proved minimal, with or without ln 0 ([docs/minimality.md](docs/minimality.md)). `decide.py --word` excludes all 82500 programs with K ≤ 23 and prints PROVED; the last word's phase is computed in that run. |
| −e | 17 | proved minimal, with ln 0 = −∞. Without ln 0, K 23 is proved minimal. |
| 1/e | 17 | proved minimal, with ln 0 = −∞. Without ln 0, K 19 is proved minimal. |
| e + 1 | 19 | proved minimal, with ln 0 = −∞. Without ln 0, K 21 is proved minimal. |
| e² | 21 | proved minimal, with or without ln 0. The word does not use ln 0. |
| −1/2 | 29 | shortest known, with ln 0 = −∞ |
| ±1/2 | 31 | shortest known, without ln 0 |
| −iπ on the lower cut | 45 | shortest known, not proven minimal, lower cut, Arg in [−π, π), with ln 0 = −∞. Not the K 21 word. Under the principal Log this value is +iπ. |
| −iπ on the lower cut | 47 | shortest known, not proven minimal, without ln 0. Found by inverting the last gate against every value with K ≤ 35 (2026-11-22); it replaces K 55. |
| 4 | 39 | shortest known, not proven minimal |
| 2/3 | 39 | shortest known, not proven minimal |
| −1/3 | 41 | shortest known, not proven minimal |
| −3 | 35 | shortest known, not proven minimal |
| 1/3 | 35 | shortest known, not proven minimal, with ln 0 = −∞ |
| 1/3 | 37 | shortest known, not proven minimal, without ln 0 |
| scaled subtraction | 249 | shortest known construction, with ln 0 = −∞ |
| scaled addition | 263 | shortest known construction, with ln 0 = −∞ |

The words are in [lib/eml/best-known.json](lib/eml/best-known.json): −iπ at K 45 is `-ipi`, −iπ without ln 0 at K 47 is `-ipi-strict`, and 1/3 at K 37 is `1/3-strict`. K 21 and K 23 are +iπ on this cut. i at K 57, π at K 93, and √2 at K 61 are constructions, not search records. ln 2 at K 25 is proved minimal.

## Encoding

The ranking of programs is the classical ranking of binary trees and prefix codes: Łukasiewicz, Ruskey and Hu, and Zaks. The contribution here is applying that ranking to EML programs. Within one length, 1 comes before E, so a higher program number is a lower binary value. The program loader also accepts `0x…` hex and `0b…` binary strings directly (applying Raney's Cycle Lemma rotation when needed); see [docs/binary.md](docs/binary.md).

## Interactive tools & formal proofs

- **Tree, Dyck path & step player** (`components/calculator/CircuitInspector.tsx`): step-by-step 2-button RPN stack replay (`Start`, `Prev`, `Play/Pause`, `Next`, `End`, scrubber), synchronized inline SVG binary tree (`K ≤ 63`), Dyck-path stack-height chart (`K ≤ 201`), live deductive algebraic proofs (`lib/eml/proof.ts`), and one-click export to `eml(x, y)`, LaTeX, and Lean 4 term syntax (`lib/eml/export.ts`).
- **Complex-plane map & live minimality certifier** (`components/calculator/ComplexMap.tsx`, `lib/eml/certificate.ts`): interactive SVG plot of all distinct finite constant EML circuits for `K ≤ 11` (65 trees) and `K ≤ 13` (197 trees) — click any point to load it — plus an in-browser directed-rounding minimality certifier over Catalan trees.
- **Circuit golf & target finder** (`components/calculator/widgets.tsx`, `lib/eml/golf.ts`): Web Worker constant search up to `K = 21` with clickable load chips, plus a reverse-EML target finder that locates the 5 closest finite circuits (`K ≤ 19`) to any real, complex, or fractional target.
- **Machine-checked Lean 4 + Mathlib formalization** ([formal/lean/README.md](formal/lean/README.md)): zero-`sorry` (`warningAsError := true`), zero-custom-axiom Lean 4.28 + Mathlib proofs over `ℂ` on the lower branch cut (`Arg ∈ [−π, π)`), covering **39 modules** in `formal/lean/Eml/` (2,402 audited declarations, `lean.yml` run `48134302985` at `89d3a3e`; `formal/lean` is unchanged at `c2f5437`) with **all `Eml.*` declarations automatically axiom-audited** and **CI-verified UI theorem links + proof-carrying certificates**: core EML identities & Corless–Jeffrey unwinding (`Eml.Basic`), genuine `eml`-word arithmetic (`Eml.Arithmetic`), rotated and scaled subtraction including the phase-free `b = 0` failure vs. directed-infinity + signed-zero `b = 0` proof (`Eml.RotSub`, `Eml.Extended`, `Eml.DirectedInf`), **the 43 closed stored words** in `best-known.json` (programs with no `x` or `y`; check 112 requires a theorem link for each; examples: `e`, `0`, `−1`, `2`, `+iπ`, `−iπ` K 45 & K 47, `ln 2`, `3`, `−3`, `4`, `2/3`, `−1/3`, `1/2`, `−1/2`, `1/3`, `√2`, `−∞`, `−2`, `i`, `π`), genuine `eml`-word `cos`/`sin`/`tan`/`cosh`/`sinh`/`tanh`/`σ`/`pow`/`sqrt`/`logBase` (`Eml.Transcendental`) and inverse trig/hyperbolic branch cuts (`Eml.InverseTrig`: `artanh` for `|x| > 1`, `arctan` on `|Im| > 1`, `arcsin`/`arccos` on `x > 1`), the full `EmlTree ≃ IsValidProgram` bijection, Raney's Cycle Lemma & Catalan counting (`Eml.Binary`, `Eml.TreeBijection`, `Eml.CycleLemma`, `Eml.RpnSoundness`), unconditional minimality of `0` at K = 7 (`Eml.MinimalityZero`), a kernel-checked certificate evaluator with proved rectangle bounds, in `ℂ` and in `EmlExt` (`Eml.Cert`, `Eml.CertBox`, `Eml.CertExt`), proofs that the circuits the compiler emits for `x − y` (249 tokens), `x + y` (263), `x · y`, `x / y`, `−x`, `x²`, `x³`, `x^y`, `e^x`, `2x`, `x/2`, `x ± 1`, `x − 2`, `1/x`, `√x`, `exp` and `ln` compute those operations for all complex inputs (`Eml.AppSub`, `Eml.AppOps`), and ball-engine soundness under directed rounding (`Eml.BallSoundness`, `Eml.BallElemSoundness`, `Eml.BallInvSoundness`, `Eml.BallSeriesSoundness`, `Eml.BallTrigSoundness` covering interval arithmetic, `cpow`/`sqrt`, fixed-point elementary error bounds, inverse-trig/cut enclosures, and all 9 Taylor series plus `asinAsym` tails), built, audited, and cross-checked against the UI automatically in `.github/workflows/lean.yml`.

## Prior art

[pmocz/two_button_calculator](https://github.com/pmocz/two_button_calculator) and [LeaderOnePro](https://eml-calculator.vercel.app/) are earlier two-button calculators. This project drew on those ideas only. None of their code was used.

## References

The algebraic structure, and the raw subtraction word, are from Stachowiak, arXiv:2604.23893. rotSub, the subtraction this calculator uses away from that word's strip, is a construction of this project.

Carney, arXiv:2605.01636, is cited here only for the fact that every EML value is computable.

An independent K 19 tree for 2 is due to Lopez Montoya, Zenodo record 21469737.

## Known limitations

Unfinished work is listed in [docs/known-limitations.md](docs/known-limitations.md). It does not block this version.

Float is a hardware view. Each component is compared with the exact value at the 12 digits on screen, and a dropped component is flagged. The exact reference raises its precision, up to 480 digits, when a cancellation would otherwise become 0. When the spelling stores the exponent, a known magnitude of 10^(−432) still resolves. 10^(−433) in that spelling says it could not verify. A series shortcut keeps the leading term only when the next term is past that cap: |x| ≤ 10^(−241) for sin, tan, tanh, arctan, and cos(x)−1, and |x| ≤ 10^(−480) for ln(1+x), exp(x)−1, and sqrt(1+x)−1. Sin keeps odd powers for |x| ≤ 10^(−61). tan, tanh, and arctan keep odd powers, and cos(x)−1 keeps even powers, for |x| ≤ 10^(−20), until the next term is past the cap. A one-digit literal such as tan(1e-5000) or exp(1e-1000)−1 prints that value. The power spellings tan(10^(−5000)) and exp(10^(−1000))−1 do not resolve inside the cap, so they say could not verify rather than 0. A zero from a series shortcut is not certified. These float results are still wrong, and the flag says so: a variable just off the branch cut, a dropped real or imaginary part, tan of a large real such as 50000, exp(10^(−6)) − 1, and cos(10^(−200)) − 1. arccos(2) is +i·arcosh(2). arctan(−2i) is −π/2 − (artanh 2)i on this cut, in both modes, matching mpmath. A relative error at or below about 5×10^(−12), a signed zero at the smallest positive float, and a cancellation with no known leaf at that scale are not flagged. artanh of a real greater than 1 is ½ ln|(1+x)/(1−x)| − iπ/2, matching mpmath atanh. C99 catanh of that real with a +0 imaginary part returns +iπ/2.

## License

The code is under the MIT license in [LICENSE](LICENSE). The font file `public/fonts/VT323-Regular.ttf` is VT323, copyright 2011, The VT323 Project Authors (peter.hull@oikoi.com). It is bundled under the SIL Open Font License, Version 1.1, not under the MIT license. The MIT license does not apply to that font. The full OFL 1.1 text is in `public/fonts/VT323-OFL.txt`.

## Develop

```bash
npm ci
npm run dev
npm run eml:check
npm run eml:smoke
```

`npm run eml:golf` is the K = 35 search, about 75 s on one core ([docs/golf-k35.md](docs/golf-k35.md)). It is not part of the publish check. [tools/emlsearch](tools/emlsearch) is a much faster independent search in Rust, with an mpmath checker. It reaches K 41 in about five minutes on 16 cores, and its results are in [docs/search-k41.md](docs/search-k41.md). `npm run build` writes a static site to `out/`.

Worktrees under `.claude/worktrees/` usually link `node_modules` to this checkout's with a junction (`mklink /J node_modules <main>\node_modules`) instead of installing their own. While any of them is in use, don't run `npm ci` here: it deletes the shared tree first, and a running test keeps `esbuild.exe` locked, so the reinstall stops halfway and every worktree loses its packages. Use `npm install --ignore-scripts` instead (it keeps packages that are already in place), then revert `package-lock.json` if only its line endings changed. Plain `npm run lint` also walks into those worktrees; use `npx eslint . --max-warnings 0 --ignore-pattern ".claude/**"`.

`EML_SHARD=i/N npm run eml:check` runs shard i (from 0) of N. CI runs 6 shards in parallel. `EML_BLOCK_TIMES=1` prints each block's time. Copy those times into `lib/eml/check-shards.json` to rebalance the shards. Check 189 encloses every 8th cexp and cln row in CI. `EML_FULL_189=1` runs the whole grid; the nightly fuzz workflow sets that flag.

`npm run eml:golden` checks the recorded exact output. `GOLDEN_SHARD=i/N` checks every Nth row from row i; shard 0 also checks for rows that were removed. `npm run eml:golden -- --update` rewrites it. An update needs a PR note that explains every changed line. See [docs/golden.md](docs/golden.md).

## Publish

The workflow in `.github/workflows/pages.yml` typechecks, lints, runs the fast checks, and deploys `out/` to GitHub Pages. For a project site the workflow sets the base path from `actions/configure-pages`. Publishing means copying this directory to its own repository and enabling GitHub Pages from Actions. This tree does not create that repository.
