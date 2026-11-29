#!/usr/bin/env python3
"""Truths for the 792-row tiny grid.

Gate ln is the lower cut (Arg = −π on the negative real axis), 900 digits.
The formulas are evidence/dec/tiny_score2.py's. Regenerating the reference is
byte-identical:

  python3 tools/fuzz/tiny-bound-ref.py > lib/eml/checks/192-tiny-bound-ref.json
"""

import json

from mpmath import exp, expm1, inf, log, mpc, mp, mpf, pi

mp.dps = 900

BUILDERS = ["T1", "T2", "T3", "T4", "T5e", "T6e", "T5x", "T7", "T8", "T9", "T10"]
KS = ["20", "50", "100", "114", "120", "150", "200", "300", "400", "500"]


def lnl(z):
    """ln on the lower cut: Arg in [−π, π)."""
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


def expected(name, g):
    g = mpc(g)
    if g == 0:
        table = {
            "T1": mpc(-inf, 0),
            "T2": mpc(0, 0),
            "T3": mpc(inf, 0),
            "T4": mpc(inf, 0),
            "T5e": mpc(-inf, 0),
            "T6e": mpc(-inf, 0),
            "T5x": mpc(-inf, 0),
            "T7": mpc(0, 0),
            "T8": mpc(-inf, 0),
            "T9": None,
            "T10": mpc(inf, 0),
        }
        return table[name]
    y = expm1(g)
    if name == "T1":
        return lnc(y)
    if name == "T2":
        return lnl(1 + g)
    if name in ("T3", "T4"):
        return e_minus_ln(y)
    if name in ("T5e", "T5x"):
        return lnc(g)
    if name == "T6e":
        return lnc(-g)
    if name == "T7":
        return y
    if name == "T8":
        return e_minus_ln(e_minus_ln(y))
    if name == "T9":
        return exp(g) - lnl(e_minus_ln(y))
    if name == "T10":
        return exp(e_minus_ln(y))
    raise SystemExit(name)


def e_minus_ln(y):
    return mpc(mp.e) - lnl(y)


def part(x):
    if x == 0:
        return "0"
    return format(mpf(x), ".30e")


def entry(value):
    if value is None:
        return {"nocheck": True}
    if value.real == inf:
        return {"inf": 1}
    if value.real == -inf:
        return {"inf": -1}
    return {"re": part(value.real), "im": part(value.imag)}


def forms(k):
    n = int(k)
    return [
        ("+r" + k, mpf("1e-" + k), mpf(0)),
        ("-r" + k, mpf("-1e-" + k), mpf(0)),
        ("+i" + k, mpf(0), mpf("1e-" + k)),
        ("-i" + k, mpf(0), mpf("-1e-" + k)),
        ("c" + k, mpf("1e-" + k), mpf("1e-" + k)),
        ("c2" + k, mpf("-1e-" + k), mpf("3e-" + str(n + 5))),
        ("c3" + k, mpf("2e-" + k), mpf("-5e-" + str(n + 30))),
    ]


def main():
    out = {}
    for name in BUILDERS:
        out[name + " 0"] = entry(expected(name, 0))
        out[name + " -0"] = entry(expected(name, 0))
        for k in KS:
            for lab, re, im in forms(k):
                out[name + " " + lab] = entry(expected(name, mpc(re, im)))
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
