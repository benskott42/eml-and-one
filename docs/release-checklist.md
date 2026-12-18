# Release checklist

## 1. The gate (automated)

```bash
npm run release:gate                  # everything below, in order
npm run release:gate -- --skip-build  # without `next build`
npm run release:gate -- --jobs 2      # fewer parallel shards (default 3)
```

`scripts/release-gate.mjs` runs the checks CI runs and stops at the first failure with the last lines of that
stage's log. Full logs go to a temp directory printed at the start and in the summary. Stages, in order:

| # | Stage | Command |
|---|-------|---------|
| 1 | tsc | `tsc --noEmit -p tsconfig.json` |
| 2 | eslint | `eslint --max-warnings 0 lib components scripts` |
| 3 | check shards | `EML_SHARD=k/6 tsx lib/eml/check.ts`, k = 0..5, up to 3 at once |
| 4 | goldens, typed | `GOLDEN_SHARD=k/4 tsx lib/eml/golden/harness.ts`, k = 0..3 |
| 5 | goldens, `--wire` | the same with `--wire` |
| 6 | near-cut | `near-cut-oracle.py --self-test`, `near-cut-fixture.ts`, `near-cut.ts --json`, `near-cut-oracle.py` (as `near-cut.yml`; needs `python3` with `mpmath==1.3.0`) |
| 7 | fact tripwires | `EML_KEY_CHECK=1 tsx tools/fuzz/strip-facts.ts` (the named strip only). Reported, never fatal: results can differ between machines. Read a DIFF in its log before deciding. |
| 8 | Lean | `lake build`, `lake env lean AxiomCheck.lean`, `scripts/lean-bridge-check.ts`, only if `lake` is on PATH; otherwise `SKIPPED` |
| 9 | next build | `next build` with `PAGES_BASE_PATH=/eml-and-one` |

Notes:

- `--only tsc,eslint,check,golden,near-cut,tripwires,lean,build` runs just those stages.
- Lean runs only when `lake` is on PATH and Mathlib is already built. Without the cache `lake build` compiles Mathlib
  from source (hours), so the gate prints `SKIPPED`; run `lake exe cache get` in `formal/lean` first.
- In a git worktree whose `node_modules` is a junction, Turbopack rejects the build root: set
  `RELEASE_GATE_NEXT_ARGS=--webpack`.
- On Windows run Python with `PYTHONIOENCODING=utf-8`, or `oracle.py` crashes printing a WRONG row that contains a minus sign (U+2212).
- The near-cut stage is long (about 20 minutes on 16 cores), the check shards about 3 minutes each.

Not in the gate (still run by CI or by hand): `eml:smoke`, the minimality regression, the headless-Chrome site check
(`npm run eml:site` after a build), the long `strip-facts.ts --obligations` report regeneration, and the fuzz.

### Fuzz before a release

Run `fuzz.yml` by hand, or locally with fresh seeds (CI uses 1000 expressions per seed):

```bash
npx tsx tools/fuzz/fuzz.ts --count 1000 --seed N --json fuzz.json && python3 tools/fuzz/oracle.py fuzz.json
npx tsx tools/fuzz/containment.ts --count 250 --seed N --json containment.json && python3 tools/fuzz/containment-oracle.py containment.json
```

Use seeds not listed in the CHANGELOG. Any WRONG certified value blocks the release.

## 2. Manual steps (project owner only)

These are done by the project owner after approving the exact text of each. An agent or script does not do them.

1. **CHANGELOG**: write the new `## x.y.z` entry. Bump the version in `package.json`, `package-lock.json` and `README.md`
   (as in the `chore(release): prepare vX.Y.Z` commit). Approve the exact text.
2. **Merge** the release PR to `main` after CI is green.
3. **Tag**: `git tag vX.Y.Z` on the merge commit, then push the tag.
4. **GitHub Release**: create it from the tag, with the approved notes.
5. **Post**: any announcement, with the approved text.
