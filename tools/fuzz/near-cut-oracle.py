#!/usr/bin/env python3
"""
Containment check for `tools/fuzz/near-cut.ts --json`.

Every finite ball is judged. A ball that contains the mpmath value never
fails, radius included: a wide centre on the other side of a cut is fine
when the interval still holds the truth. A ball fails only when it excludes
the truth. A sign that is certainly wrong is that kind of exclusion: the
whole interval sits on the other side of the jump. A row fails if any of
its balls excludes the truth. A tiny miss is rechecked at 5,000 and 10,000
digits (the dust recheck from #190); rounding dust is not a failure.

Nothing is allowlisted. Engine refusals are not certificates.

Usage:
  npx tsx tools/fuzz/near-cut.ts --json near-cut.json
  python3 tools/fuzz/near-cut-oracle.py near-cut.json
  python3 tools/fuzz/near-cut-oracle.py --self-test
"""
import importlib.util
import json
import sys
from pathlib import Path

import mpmath as mp

import oracle

# exp(-2000) is about 10^(-869). Fewer digits than that round (pi±exp(-N))-pi
# onto the cut, and the sign of the offset flips. 100 and 500 digits do; 900 does not.
if mp.mp.dps <= 870:
    print(
        f"near-cut oracle dps={mp.mp.dps} does not exceed 870; exp(-2000) would collapse",
        file=sys.stderr,
    )
    sys.exit(2)

# Calls the point oracle's table does not define. log is tLogBase, ln(value)/ln(base).
# hypot is tHypot's complex path, the principal square root of the sum of squares.
oracle.ENV["log"] = lambda base, value: mp.log(value) / mp.log(base)
oracle.ENV["hypot"] = lambda a, b: mp.sqrt(a**2 + b**2)

# The same source is enclosed at three precisions. Cache the mpmath value per
# working precision so the dust recheck is not repeated for each of them.
_raw_eval = oracle.eval_mp
_eval_cache: dict[tuple[int, str], mp.mpc] = {}


def _cached_eval(source: str):
    key = (mp.mp.dps, source)
    hit = _eval_cache.get(key)
    if hit is None:
        hit = _raw_eval(source)
        _eval_cache[key] = hit
    return hit


oracle.eval_mp = _cached_eval

_spec = importlib.util.spec_from_file_location(
    "containment_oracle", Path(__file__).with_name("containment-oracle.py")
)
if _spec is None or _spec.loader is None:
    raise RuntimeError("cannot load containment-oracle.py")
_containment = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_containment)

comp_contains = _containment.comp_contains
comp_miss = _containment.comp_miss
comp_is_dust = _containment.comp_is_dust
format_balls = _containment.format_balls
eval_mp = oracle.eval_mp
DUST_DPS = oracle.DUST_DPS

# A miss this large relative to the value is not mpmath rounding dust.
_DUST_REL = mp.mpf("1e-3")


def ball_contains(ball: dict, want: mp.mpc) -> bool:
    return comp_contains(ball["re"], want.real) and comp_contains(ball["im"], want.imag)


def _dust_recheck(source: str, ball: dict, want: mp.mpc) -> bool:
    """True when this ball's miss of `want` shrinks away at the dust precisions."""
    try:
        refs = [want]
        for dps in (DUST_DPS, 2 * DUST_DPS):
            with mp.workdps(dps):
                alt = eval_mp(source)
            if not (mp.isfinite(alt.real) and mp.isfinite(alt.imag)):
                return False
            refs.append(alt)
        with mp.workdps(2 * DUST_DPS):
            return comp_is_dust(ball["re"], [w.real for w in refs]) and comp_is_dust(
                ball["im"], [w.imag for w in refs]
            )
    except Exception:
        return False


def ball_excludes(ball: dict, want: mp.mpc, source: str | None) -> bool:
    """True when `ball` does not contain `want`.

    A ball that contains the truth never fails. A sign that is certainly
    wrong excludes the truth: the interval does not reach the true side.
    """
    if ball_contains(ball, want):
        return False
    re_miss = comp_miss(ball["re"], want.real)
    im_miss = comp_miss(ball["im"], want.imag)
    scale = max(abs(want.real), abs(want.imag), mp.mpf(1))
    if source is None or (re_miss + im_miss) / scale >= _DUST_REL:
        return True
    return not _dust_recheck(source, ball, want)


def excluding_balls(balls: list, want: mp.mpc, source: str | None = None) -> list:
    """Balls in this row that exclude the truth. One is enough to fail the row."""
    return [ball for ball in balls if ball_excludes(ball, want, source)]


def _ball(re: str, im: str, r: str, exact: bool) -> dict:
    return {
        "re": {"v": re, "r": r, "exact": exact},
        "im": {"v": im, "r": r, "exact": exact},
    }


def self_test() -> int:
    """One right ball and one wrong ball must fail. An all-right row must pass."""
    want = mp.mpc(1, 2)
    right = _ball("1", "2", "0", True)
    wrong = _ball("1", "-2", "1e-6", False)
    # Centre on the other side of 2i, radius wide enough to contain it.
    wide = _ball("0", "-2", "10", False)
    problems = []
    if excluding_balls([right, right], want):
        problems.append("all-right row failed")
    if not excluding_balls([right, wrong], want):
        problems.append("right-and-wrong row passed")
    if excluding_balls([wide], want):
        problems.append("ball that contains the truth failed")
    if not excluding_balls([wrong], want):
        problems.append("certainly wrong sign passed")
    if problems:
        for problem in problems:
            print(f"SELF-TEST FAIL {problem}", file=sys.stderr)
        return 1
    print("near-cut oracle self-test: pass")
    return 0


def main():
    if "--self-test" in sys.argv:
        sys.exit(self_test())
    if len(sys.argv) < 2:
        print(
            "Usage: python3 tools/fuzz/near-cut-oracle.py <near-cut.json> | --self-test",
            file=sys.stderr,
        )
        sys.exit(2)
    with open(sys.argv[1], "r", encoding="utf-8") as f:
        data = json.load(f)

    checked = 0
    refused = 0
    nonfinite = 0
    dust_cleared = 0
    oracle_errors = 0
    violations = []

    for row in data["rows"]:
        if row.get("error"):
            oracle_errors += 1
            print(f"ORACLE-ERROR {row.get('source')}: {row.get('reason')}", file=sys.stderr)
            continue
        if not row.get("ok") or not row.get("finite") or not row.get("balls"):
            if row.get("ok") and row.get("finite") is False:
                nonfinite += 1
            else:
                refused += 1
            continue
        source = row["source"]
        balls = row["balls"]
        try:
            want = eval_mp(source)
            if not (mp.isfinite(want.real) and mp.isfinite(want.imag)):
                nonfinite += 1
                continue
        except Exception as err:
            oracle_errors += 1
            print(f"ORACLE-ERROR {source}: {err}", file=sys.stderr)
            continue

        checked += 1
        bad = []
        for ball in balls:
            if ball_contains(ball, want):
                continue
            if ball_excludes(ball, want, source):
                bad.append(ball)
            else:
                dust_cleared += 1
        if bad:
            violations.append((row, want, bad))

    dust_note = f" dust_cleared={dust_cleared}" if dust_cleared else ""
    print(
        f"near-cut containment (dps={mp.mp.dps}): checked={checked} refused={refused} nonfinite={nonfinite}{dust_note} "
        f"violations={len(violations)} oracle_errors={oracle_errors}"
    )
    for row, want, bad in violations:
        print(
            f"  VIOLATION {row['source']} (P={row['P']}, words={row['words']}): ball excludes mpmath "
            f"want=({mp.nstr(want.real, 30)}, {mp.nstr(want.imag, 30)}) "
            f"balls=[{format_balls(bad)}]"
        )
    sys.exit(1 if violations or oracle_errors else 0)


if __name__ == "__main__":
    main()
