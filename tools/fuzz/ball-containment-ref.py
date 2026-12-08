#!/usr/bin/env python3
"""mpmath references for check 209.

Each row is one expression from tools/fuzz/generate.ts (`generateFuzzCases`)
at one precision from {120, 240, 480}. The value is mpmath at 2,500 digits.
A second evaluation at 2,550 digits has to agree with the first through 600
relative digits. A near-zero cancellation such as sqrt(sin(pi)) does not,
and that row is recorded as unstable so the check does not compare the
engine with noise. 600 digits is past the 480-digit enclosure, so a value
that passes is finer than any radius the check compares.

Regenerate (byte-identical) from the repo root:

  python3 tools/fuzz/ball-containment-ref.py > lib/eml/checks/209-ball-ref.json
"""
import json
import re
import subprocess
import sys

import mpmath as mp

import oracle

DIGITS = 640
DPS = 2500
CONFIRM_DPS = 2550
REL_AGREE = 600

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
    "asin": oracle._annex_g_asin,
    "acos": oracle._annex_g_acos,
    "atan": mp.atan,
    "asinh": mp.asinh,
    "acosh": mp.acosh,
    "atanh": oracle._annex_g_atanh,
}
NUM_RE = re.compile(r"(?<![A-Za-z0-9_.])(\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)(?![A-Za-z0-9_])")


def eval_mp(source: str):
    py_expr = NUM_RE.sub(r"mpf('\1')", source).replace("^", "**")
    return mp.mpc(eval(py_expr, {"__builtins__": {}}, ENV))


def at_dps(source: str, dps: int):
    mp.mp.dps = dps
    return eval_mp(source)


def finite(z) -> bool:
    return bool(mp.isfinite(z.real) and mp.isfinite(z.imag))


def nstr(x) -> str:
    mp.mp.dps = DPS
    return mp.nstr(x, DIGITS, strip_zeros=True)


def component(primary, confirm):
    """A part smaller than the 2,500-digit working floor on both evaluations is 0.

    mpmath leaves a dust component around 10^(−dps) on identities such as
    tanh(atanh(3)). That dust is not a 2,500-digit value. A part the two
    evaluations do not share to 600 digits is noise and the row is unusable.
    """
    floor = mp.power(10, -(DPS - 80))
    if abs(primary) < floor and abs(confirm) < floor:
        return "0"
    mag = max(abs(primary), abs(confirm))
    if mag == 0:
        return "0"
    if abs(primary - confirm) > mag * mp.power(10, -REL_AGREE):
        return None
    return nstr(primary)


def reference(source: str):
    try:
        primary = at_dps(source, DPS)
    except Exception as err:
        return {"kind": "error", "error": type(err).__name__}
    if not finite(primary):
        return {"kind": "nonfinite"}
    try:
        confirm = at_dps(source, CONFIRM_DPS)
    except Exception:
        return {"kind": "unstable"}
    if not finite(confirm):
        return {"kind": "unstable"}
    mp.mp.dps = CONFIRM_DPS
    re = component(primary.real, confirm.real)
    im = component(primary.imag, confirm.imag)
    if re is None or im is None:
        return {"kind": "unstable"}
    return {"re": re, "im": im}


def main() -> None:
    raw = subprocess.check_output(
        ["npx", "tsx", "tools/fuzz/containment-plan.ts"],
        text=True,
    )
    plan = json.loads(raw)
    cases = plan["rows"]
    if len(cases) < 2000:
        sys.exit(f"generator returned {len(cases)} expressions")
    rows = []
    for index, case in enumerate(cases):
        row = {"source": case["source"], "category": case["category"], "p": case["p"]}
        row.update(reference(case["source"]))
        rows.append(row)
        if index % 200 == 199:
            print(f"referenced {index + 1}/{len(cases)}", file=sys.stderr)
    body = {
        "dps": DPS,
        "confirmDps": CONFIRM_DPS,
        "agreeDigits": REL_AGREE,
        "digits": DIGITS,
        "seed": plan["seed"],
        "count": len(rows),
        "precisions": [120, 240, 480],
        "rows": rows,
    }
    json.dump(body, sys.stdout, indent=2)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
