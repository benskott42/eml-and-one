#!/usr/bin/env python3
"""Truths for the needless-refusal rows and the N3 grid.

Gate ln is the lower cut (Arg = −π on the negative real axis), 3,000 digits,
the same formulas as evidence/dec/brkscore.py (N3) and tiny_score2.py (T1, T3).
Regenerating the reference is byte-identical:

  python3 tools/fuzz/needless-refusal-ref.py > lib/eml/checks/193-needless-refusal-ref.json
"""

import json

from mpmath import expm1, inf, log, mpc, mp, mpf, pi

mp.dps = 3000

KS = ["20", "50", "105", "110", "114", "120"]
HS = ["1e-10", "1e-40"]
WORDS = ["1111E1111EE1EEEE11EEE", "1111E1EE11111EE1EEEEE"]


def lnl(z):
    z = mpc(z)
    if z == 0:
        return mpc(-inf, 0)
    if z.imag == 0 and z.real < 0:
        return mpc(log(-z.real), -pi)
    return log(z)


def lnc(z):
    z = mpc(z)
    if z.imag == 0 and z.real < 0:
        return mpc(log(-z.real), pi)
    return lnl(z)


def part(x):
    if x == 0:
        return "0"
    return format(mpf(x), ".30e")


def entry(value):
    if value.real == inf:
        return {"inf": 1}
    if value.real == -inf:
        return {"inf": -1}
    return {"re": part(value.real), "im": part(value.imag)}


def g_of(shape, k):
    if shape == "+r":
        return mpc(mpf("1e-" + k), 0)
    if shape == "-r":
        return mpc(mpf("-1e-" + k), 0)
    if shape == "+i":
        return mpc(0, mpf("1e-" + k))
    if shape == "-i":
        return mpc(0, mpf("-1e-" + k))
    return mpc(mpf("1e-" + k), mpf("3e-" + k))


def main():
    out = {}
    for k in KS:
        for shape in ("+r", "-r", "+i", "-i", "c"):
            g = g_of(shape, k)
            for h in HS:
                out[f"N3 {shape}{k} {h}"] = entry(mpc(mp.e) - lnl(g * mpf(h)))
    for k in ("200", "300"):
        for sign, shape in (("+", "+i"), ("-", "-i")):
            g = g_of(shape, k)
            y = expm1(g)
            out[f"T1 {shape}{k}"] = entry(lnc(y))
            out[f"T3 {shape}{k}"] = entry(mpc(mp.e) - lnl(y))
    for word in WORDS:
        out["K10 " + word] = {"inf": 1}
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
