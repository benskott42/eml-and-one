#!/usr/bin/env python3
"""mpmath references for check 189, the §0 startup self-test.

The committed fixture is the stdout of this script. Regenerating it must be
byte-identical:

  python3 tools/ball-measure/ball-ref.py > lib/eml/checks/189-ball-ref.json

Complex rows: ball-soundness.md §10 names a 3010-point cexp set and a
2004-point cln set. The review-B seed files are not in this repo. A full
grid of those sizes at p=120 and p=480 measured about 18 minutes, and the
check shard allows 30, so this file keeps 1800 cexp and 1200 cln points
at each precision (the same log-radius grid, truncated). Both precisions
are enclosed by check 189.
"""
import json
import sys

import mpmath as mp

mp.mp.dps = 520

REALS = [
    "-20", "-10", "-2", "-1", "-0.5", "0.01", "0.1", "0.25", "0.5", "0.75",
    "1", "1.25", "1.5", "2", "3", "4", "7", "10", "20", "1000000",
]
PRECS = [120, 480]
ATAN2 = [("1", "1"), ("1", "-1"), ("-1", "1"), ("-1", "-1"), ("0.001", "1"), ("1", "0.001"), ("2", "-3"), ("-4", "0.5"), ("10", "10"), ("0.5", "2")]
# §10 names 3010 cexp and 2004 cln points. The review-B seeds are not in
# this repo. A full grid of those sizes at both precisions measured about
# 18 minutes (the grid averages ~100 ms a point; the easy cases were 12 ms).
# 1800 and 1200 at each precision measured 15 minutes, under the check
# shard's 30-minute limit.
CEXP_N = 1800
CLN_N = 1200


def nstr(x, p):
    return mp.nstr(x, p + 8, strip_zeros=False)


def src_num(x, scale):
    """A short decimal the parser accepts. A part that is only a rounding of 0 is 0."""
    if abs(mp.mpf(x)) < abs(mp.mpf(scale)) * mp.mpf("1e-8"):
        return "0"
    text = mp.nstr(mp.mpf(x), 8, strip_zeros=True, min_fixed=-12, max_fixed=12)
    if "e" in text or "E" in text:
        raise SystemExit(f"source number needs an exponent: {text}")
    return text


def grid(n, positive_re):
    """n points on log10|z| from −3 to 1.2. cln stays in the open right half-plane."""
    out = []
    for i in range(n):
        u = (i + mp.mpf("0.5")) / n
        v = ((i * 37) % n + mp.mpf("0.5")) / n
        radius = mp.power(10, -3 + mp.mpf("4.2") * u)
        if positive_re:
            theta = (v - mp.mpf("0.5")) * mp.pi * mp.mpf("0.98")
        else:
            theta = v * 2 * mp.pi
        re = src_num(radius * mp.cos(theta), radius)
        im = src_num(radius * mp.sin(theta), radius)
        if positive_re and mp.mpf(re) <= 0:
            raise SystemExit(f"cln point {i} is not in the right half-plane")
        out.append((re, im))
    return out


def main():
    rows = []
    for p in PRECS:
        for x in REALS:
            xf = mp.mpf(x)
            rows.append({"fn": "exp", "p": p, "x": x, "v": nstr(mp.exp(xf), p)})
            rows.append({"fn": "sin", "p": p, "x": x, "v": nstr(mp.sin(xf), p)})
            rows.append({"fn": "cos", "p": p, "x": x, "v": nstr(mp.cos(xf), p)})
            if xf > 0:
                rows.append({"fn": "ln", "p": p, "x": x, "v": nstr(mp.log(xf), p)})
                rows.append({"fn": "sqrt", "p": p, "x": x, "v": nstr(mp.sqrt(xf), p)})
        for y, x in ATAN2:
            rows.append({"fn": "atan2", "p": p, "y": y, "x": x, "v": nstr(mp.atan2(mp.mpf(y), mp.mpf(x)), p)})
        for re, im in grid(CEXP_N, False):
            z = mp.mpc(mp.mpf(re), mp.mpf(im))
            e = mp.exp(z)
            rows.append({"fn": "cexp", "p": p, "re": re, "im": im, "vr": nstr(e.real, p), "vi": nstr(e.imag, p)})
        for re, im in grid(CLN_N, True):
            z = mp.mpc(mp.mpf(re), mp.mpf(im))
            w = mp.log(z)
            rows.append({"fn": "cln", "p": p, "re": re, "im": im, "vr": nstr(w.real, p), "vi": nstr(w.imag, p)})
    json.dump({"dps": 520, "cexp": CEXP_N, "cln": CLN_N, "rows": rows}, sys.stdout, indent=2)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
