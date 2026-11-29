#!/usr/bin/env python3
"""mpmath references for check 189, the §0 startup self-test.

The committed fixture is the stdout of this script. Regenerating it must be
byte-identical:

  python3 tools/ball-measure/ball-ref.py > lib/eml/checks/189-ball-ref.json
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
COMPLEX = [("1", "1"), ("-1", "0.5"), ("0.5", "-0.25"), ("2", "1"), ("-0.5", "2"), ("0.25", "0.25"), ("3", "-1"), ("-2", "-0.5")]


def nstr(x, p):
    return mp.nstr(x, p + 8, strip_zeros=False)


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
        for re, im in COMPLEX:
            z = mp.mpc(mp.mpf(re), mp.mpf(im))
            e = mp.exp(z)
            rows.append({"fn": "cexp", "p": p, "re": re, "im": im, "vr": nstr(e.real, p), "vi": nstr(e.imag, p)})
            if mp.re(z) > 0:
                w = mp.log(z)
                rows.append({"fn": "cln", "p": p, "re": re, "im": im, "vr": nstr(w.real, p), "vi": nstr(w.imag, p)})
    json.dump({"dps": 520, "rows": rows}, sys.stdout, indent=2)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
