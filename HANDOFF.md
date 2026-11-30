# Handoff, default-engine correctness

Branch `claude/default-engine-correctness`. No pull request. Merge commits only. Checks 190–193 are this cut. Check 194 is #141's timeout check, merged in, not edited here.

## Done

- **AC-4 PASS.** Lost-square logs print ≥12 digits or refuse. `f57084516af1958738712412fa14508b2288af00`. Proof: `lib/eml/checks/190-lost-square-log-digits.ts`. Digit-count and shard-weight follow-up: `cb665c5d70b9ba3cac0ecffc542b519471cc6910`.
- **AC-5 PASS.** Deeper-term return no longer certifies the two In 3 lost squares. `5f34c69b8659b60e10d0f607e669ab7ae1c6eab1`. Proof: `lib/eml/checks/191-second-order-deeper-term.ts`.
- **AC-5b, in review.** Four residue-plus-πi rows print the real log. `6f9a7523ed96f6025257967c039f8a59a6f64e40`. Same proof file, four new pins. Texts: `−691.468675078774`, `−577.725714790191`, `−646.803267580013`, `−692.854969439894`.
- **AC-6 PASS.** Tiny-set grid 0 wrong, ≥597 correct. `8399e1b723537a3f16ca82a0c70c972004001a5c`. Proof: `lib/eml/checks/192-tiny-set-bound.ts`.
- **AC-7 PASS.** 28 listed correct refusals restored. Three wrong N3 rows stay refused. `2c75d8771d3543ae99612b236b36c7859c4b0a2e`. Proof: `lib/eml/checks/193-needless-refusals.ts`.
- **#141 check 194 merge.** `191fc2ad34c3239415a636d9fade7a50c9819f5f` merges `c83d0b1152e85a91c1a78c282025435460efe95c`. Ids 190–193 kept. Third enclosure not modified. Checks 190–193 re-ran on that head: all passed, pinned texts unchanged.
- **AC-3 PASS.** `d8256fad83839deeca3b19dd5c34f911120d1fd1`. Proof: `docs/design/default-engine-round1-listing.txt` and `docs/design/default-engine-round1.json`. Engine measured: `191fc2ad`.
- **AC-8 PASS.** `b2e18b2ee692a51fcb442cec9dd5616391f2123a`. `docs/known-limitations.md` and the successor section in `docs/handoff-2026-11-28.md`. Docs only, on top of the measured engine.

## Evidence

- `EML_ONLY_BLOCK=190` all passed (37s). `191` all passed (61s). `192` all passed (424s). `193` all passed (269s). Each of those is the re-run after the 194 merge.
- AC-5b grids, app and wire: lost-square 350 rows, 700 evals, 0 wrong, 0 certified-correct rows refused. Near-pole 110 rows, 220 evals, 0 wrong, 0 certified-correct rows refused. Same-shape ln-ln and ln-sqrt sweep, 64 sources, 0 wrong.
- Round: `measure.ts --ball engine`, shard count 10, four processes at a time. 3,275 rows. Default genuine wrong 0, 313 unverified. Ball genuine wrong 0, 365 refused. Only oracle flags: `ln(-0)` and `ln((-0))`. `(ln(0)*i)^3` and `((((i)*(-inf)))^(3))` print `∞i`. Ball texts match `c83d0b1` on all 3,275 rows. 26 default-engine rows changed text against the round-10 measure. Each new shown value passed `cert_check`. No previously shown row lost its value. Regenerate: `python3 tools/ball-measure/scoreboard.py docs/design/default-engine-round1.json --list`.

## Left

- **AC-1.** This branch does not yet have #141's merge commit on `main` as an ancestor.
- **AC-2.** No pull request, so CI has not run. Do not open the PR until told that #141 has merged.
- Two fuzz rows still hit the 15s deadline, the same two as round 10: `acos(atan((exp(800))))` and `acos((((2)*(exp(-300)))/(((1e-320))^(1))))`.
- Out 1, 2, 3, 4, 5, 6, and 7 stay open. Named in `docs/known-limitations.md`.

## Next

Wait until #141 is on `main`. Merge `main` with a merge commit. Then open the PR. Do not rebase or force-push.
