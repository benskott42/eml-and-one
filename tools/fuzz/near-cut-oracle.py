#!/usr/bin/env python3
"""
Containment check for `tools/fuzz/near-cut.ts --json`.

Uses the ball test and the higher-precision dust recheck from
`containment-oracle.py` (the recheck added in #190, the same idea as #184).
A finite ball that does not contain the mpmath value is a violation. So is an
enclosure whose every centre sits on the other side of a branch jump from the
true value, which a wide radius can still contain.

Nothing is allowlisted. A cut-flip skip is not applied: a sign that only
mpmath agrees with at another precision is not accepted unless the dust
recheck says the miss shrinks. Engine refusals are not certificates and are
counted, not passed off as successes.

Usage:
  npx tsx tools/fuzz/near-cut.ts --json near-cut.json
  python3 tools/fuzz/near-cut-oracle.py near-cut.json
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

balls_contain = _containment.balls_contain
format_balls = _containment.format_balls
is_mpmath_dust = _containment.is_mpmath_dust
eval_mp = oracle.eval_mp
DUST_DPS = oracle.DUST_DPS


def part_on_wrong_side(centre: str, true: mp.mpf) -> bool:
    """True when `centre` and `true` are on opposite sides of a branch jump.

    A component smaller than 1/2 is not a bank of a cut (a tiny imaginary part
    can change sign without leaving the value). The two banks of these cuts
    differ by at least 1.
    """
    v = mp.mpf(centre)
    if abs(true) < mp.mpf("0.5") or abs(v) < mp.mpf("0.5"):
        return False
    if (v > 0) == (true > 0):
        return False
    return abs(v - true) >= 1


def all_centres_wrong(balls: list, want: mp.mpc) -> bool:
    if not balls:
        return False
    for ball in balls:
        re_wrong = part_on_wrong_side(ball["re"]["v"], want.real)
        im_wrong = part_on_wrong_side(ball["im"]["v"], want.imag)
        if not (re_wrong or im_wrong):
            return False
    return True


def stable_wrong_side(source: str, balls: list, want: mp.mpc) -> bool:
    """True when every centre is on the wrong side at 2,500 digits and again at the recheck precision."""
    if not all_centres_wrong(balls, want):
        return False
    try:
        with mp.workdps(DUST_DPS):
            alt = eval_mp(source)
        if not (mp.isfinite(alt.real) and mp.isfinite(alt.imag)):
            return False
    except Exception:
        return False
    return all_centres_wrong(balls, alt)


def main():
    if len(sys.argv) < 2:
        print("Usage: python3 tools/fuzz/near-cut-oracle.py <near-cut.json>", file=sys.stderr)
        sys.exit(2)
    with open(sys.argv[1], "r", encoding="utf-8") as f:
        data = json.load(f)

    checked = 0
    refused = 0
    nonfinite = 0
    dust_skipped = 0
    oracle_errors = 0
    violations = []

    for row in data["rows"]:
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

        contained = balls_contain(balls, want)
        side_want = want
        if not contained:
            if is_mpmath_dust(source, balls, want):
                dust_skipped += 1
                try:
                    with mp.workdps(DUST_DPS):
                        side_want = eval_mp(source)
                except Exception:
                    side_want = want
            else:
                checked += 1
                violations.append((row, want, "ball does not contain mpmath"))
                continue

        checked += 1
        if stable_wrong_side(source, balls, side_want):
            violations.append((row, side_want, "centre on the wrong side of a cut"))

    dust_note = f" (rechecked_at_dps{DUST_DPS}={dust_skipped})" if dust_skipped else ""
    print(
        f"near-cut containment (dps={mp.mp.dps}): checked={checked} refused={refused} nonfinite={nonfinite}{dust_note} "
        f"violations={len(violations)} oracle_errors={oracle_errors}"
    )
    for row, want, why in violations:
        print(
            f"  VIOLATION {row['source']} (P={row['P']}, words={row['words']}): {why} "
            f"want=({mp.nstr(want.real, 30)}, {mp.nstr(want.imag, 30)}) "
            f"balls=[{format_balls(row['balls'])}]"
        )
    sys.exit(1 if violations or oracle_errors else 0)


if __name__ == "__main__":
    main()
