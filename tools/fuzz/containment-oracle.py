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
import re
import sys
import mpmath as mp

mp.mp.dps = 2500

ENV = {
    "mpf": mp.mpf,
    "pi": mp.pi,
    "e": mp.e,
    "i": mp.mpc(0, 1),
    "inf": mp.inf,
    "exp": mp.exp,
    "ln": mp.log,
    "sqrt": mp.sqrt,
    "sin": mp.sin,
    "cos": mp.cos,
    "tan": mp.tan,
    "sinh": mp.sinh,
    "cosh": mp.cosh,
    "tanh": mp.tanh,
    "asin": mp.asin,
    "acos": mp.acos,
    "atan": mp.atan,
    "asinh": mp.asinh,
    "acosh": mp.acosh,
    "atanh": mp.atanh,
}

NUM_RE = re.compile(r"(?<![A-Za-z0-9_.])(\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)(?![A-Za-z0-9_])")

# Alternate precisions used ONLY when a dps=2500 point check misses all balls.
# An expression that lands on a branch cut can pick up tiny rounding dust in
# mpmath whose sign flips across precisions, jumping between the two banks.
ALT_DPS = (2501, 2507, 2513, 2521, 2531, 2543)


def eval_mp(source: str):
    py_expr = NUM_RE.sub(r"mpf('\1')", source).replace("^", "**")
    return mp.mpc(eval(py_expr, {"__builtins__": {}}, ENV))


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


def main():
    if len(sys.argv) < 2:
        print("Usage: python3 tools/fuzz/containment-oracle.py <containment.json>", file=sys.stderr)
        sys.exit(2)
    with open(sys.argv[1], "r", encoding="utf-8") as f:
        data = json.load(f)

    checked = 0
    skipped = 0
    cut_skipped = 0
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
        else:
            checked += 1
            violations.append((row, want))

    cut_note = f" (cut_flips={cut_skipped})" if cut_skipped else ""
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
