#!/usr/bin/env python3
"""
Verify random-precision ball containment from `tools/fuzz/containment.ts --json`
against mpmath at 2,500 digits of precision.

For every row with `ok: true` and finite candidate balls, checks that the
2,500-digit mpmath value lies inside at least one candidate rectangle
`[v - r, v + r]` for both `re` and `im` (checking exact components strictly or
within `1e-2400` tolerance for transcendental `mp.pi` rounding).

Usage:
  npx tsx tools/fuzz/containment.ts --count 500 --seed 201 --json containment.json
  python3 tools/fuzz/containment-oracle.py containment.json
"""
import json
import sys
import mpmath as mp

# Shared with the point oracle beside this file: the expression evaluator and the
# recheck precisions. Importing it also sets mp.mp.dps = 2500.
from oracle import ALT_DPS, DUST_DPS, annex_g_oracle, eval_mp


def comp_contains(comp: dict, w: mp.mpf) -> bool:
    v = mp.mpf(comp["v"])
    r = mp.mpf(comp["r"])
    exact = bool(comp["exact"])
    diff = abs(w - v)
    if exact or r == 0:
        tol = max(mp.mpf("1e-2400"), abs(v) * mp.mpf("1e-2400"))
        return diff <= tol
    return diff <= r


def balls_contain(balls: list, want: mp.mpc) -> bool:
    for b in balls:
        if comp_contains(b["re"], want.real) and comp_contains(b["im"], want.imag):
            return True
    return False


def format_balls(balls: list) -> str:
    parts = []
    for b in balls:
        re = b["re"]
        im = b["im"]
        parts.append(
            f"(re=[{re['v']} +/- {re['r']}, exact={re['exact']}], "
            f"im=[{im['v']} +/- {im['r']}, exact={im['exact']}])"
        )
    return "; ".join(parts)


def is_mpmath_cut_flip(source: str, balls: list, want: mp.mpc) -> bool:
    """True if mpmath itself jumps across a branch cut at nearby precisions and a ball contains the other bank."""
    scale = max(abs(want), mp.mpf("1e-300"))
    for dps in ALT_DPS:
        try:
            with mp.workdps(dps):
                alt = eval_mp(source)
                if not (mp.isfinite(alt.real) and mp.isfinite(alt.imag)):
                    continue
                if abs(alt - want) / scale > mp.mpf("1e-10") and balls_contain(balls, alt):
                    return True
        except Exception:
            continue
    return False


def comp_miss(comp: dict, w: mp.mpf) -> mp.mpf:
    """How far `w` lies outside the component's interval (its centre, when exact)."""
    diff = abs(w - mp.mpf(comp["v"]))
    return diff if comp["exact"] else max(diff - mp.mpf(comp["r"]), mp.mpf(0))


def comp_is_dust(comp: dict, refs: list) -> bool:
    """True if the component holds once mpmath's rounding dust is out of the way.

    `refs` is the part's value at dps=2500, DUST_DPS and twice DUST_DPS. Either
    both higher precisions fall inside, or the miss keeps shrinking with the
    precision: a root lifts dust above the exact tolerance (sqrt(sqrt(tan(pi)))
    is still ~1e-1250 at dps=5000), but its exponent doubles with the digits,
    while a real miss keeps its size.
    """
    if all(comp_contains(comp, w) for w in refs[1:]):
        return True
    low, mid, high = (comp_miss(comp, w) for w in refs)
    return low < 1 and mid <= low ** 1.5 and high <= mid ** 1.5


def is_mpmath_dust(source: str, balls: list, want: mp.mpc) -> bool:
    """True if the dps=2500 miss of every ball was mpmath's rounding dust, not the engine's."""
    try:
        refs = [want]
        for dps in (DUST_DPS, 2 * DUST_DPS):
            with mp.workdps(dps):
                alt = eval_mp(source)
            if not (mp.isfinite(alt.real) and mp.isfinite(alt.imag)):
                return False
            refs.append(alt)
        with mp.workdps(2 * DUST_DPS):
            return any(
                comp_is_dust(b["re"], [w.real for w in refs])
                and comp_is_dust(b["im"], [w.imag for w in refs])
                for b in balls
            )
    except Exception:
        return False


def annex_g_contains(source: str, balls: list) -> bool:
    """True if a ball holds the Annex G value (signed zeros), where mpmath takes the other bank."""
    try:
        truth = annex_g_oracle().eval_annex_g(source)
        if truth is None:
            return False
        re, im = (part.v if part is not None else mp.mpf(0) for part in (truth.re, truth.im))
        return balls_contain(balls, mp.mpc(re, im))
    except Exception:
        return False


def main():
    if len(sys.argv) < 2:
        print("Usage: python3 tools/fuzz/containment-oracle.py <containment.json>", file=sys.stderr)
        sys.exit(2)
    with open(sys.argv[1], "r", encoding="utf-8") as f:
        data = json.load(f)

    checked = 0
    skipped = 0
    cut_skipped = 0
    dust_skipped = 0
    annex_g_ok = 0
    violations = []

    for row in data["rows"]:
        if not row.get("ok") or not row.get("finite") or not row.get("balls"):
            continue
        try:
            want = eval_mp(row["source"])
            if not (mp.isfinite(want.real) and mp.isfinite(want.imag)):
                skipped += 1
                continue
        except Exception:
            skipped += 1
            continue

        balls = row["balls"]
        if balls_contain(balls, want):
            checked += 1
        elif is_mpmath_cut_flip(row["source"], balls, want):
            skipped += 1
            cut_skipped += 1
        elif is_mpmath_dust(row["source"], balls, want):
            # Still checked: it passed, against the more precise references.
            checked += 1
            dust_skipped += 1
        elif annex_g_contains(row["source"], balls):
            checked += 1
            annex_g_ok += 1
        else:
            checked += 1
            violations.append((row, want))

    cut_note = f" (cut_flips={cut_skipped})" if cut_skipped else ""
    if dust_skipped:
        cut_note += f" (rechecked_at_dps{DUST_DPS}={dust_skipped})"
    if annex_g_ok:
        cut_note += f" (annex_g_contains={annex_g_ok})"
    print(
        f"mpmath containment oracle (dps={mp.mp.dps}): checked={checked} skipped={skipped}{cut_note} violations={len(violations)}"
    )
    for row, want in violations[:25]:
        print(
            f"  VIOLATION {row['source']} (P={row['P']}, words={row['words']}): "
            f"want=({mp.nstr(want.real, 30)}, {mp.nstr(want.imag, 30)}) "
            f"balls=[{format_balls(row['balls'])}]"
        )
    sys.exit(1 if violations else 0)


if __name__ == "__main__":
    main()
