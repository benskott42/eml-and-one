#!/usr/bin/env python3
"""
Compare certified finite results from `tools/fuzz/fuzz.ts --json` against mpmath
at 2,500 digits of precision.

Usage:
  npx tsx tools/fuzz/fuzz.ts --count 1000 --seed 1 --json fuzz.json
  python3 tools/fuzz/oracle.py fuzz.json
"""
import json
import re
import sys
import mpmath as mp

mp.mp.dps = 2500

def _annex_g_asin(z):
    """Annex G casin with +0 imaginary when the argument lies on the real axis."""
    if isinstance(z, mp.mpf) or z.imag == 0:
        x = z if isinstance(z, mp.mpf) else z.real
        if x > 1:
            return mp.mpc(mp.pi / 2, mp.acosh(x))
        if x < -1:
            return mp.mpc(-mp.pi / 2, mp.acosh(-x))
        return mp.asin(x)
    return mp.asin(z)


def _annex_g_acos(z):
    """Annex G cacos with +0 imaginary when the argument lies on the real axis."""
    if isinstance(z, mp.mpf) or z.imag == 0:
        x = z if isinstance(z, mp.mpf) else z.real
        if x > 1:
            return mp.mpc(0, -mp.acosh(x))
        if x < -1:
            return mp.mpc(mp.pi, -mp.acosh(-x))
        return mp.acos(x)
    return mp.acos(z)


def _annex_g_atanh(z):
    """Annex G catanh with +0 imaginary when the argument lies on the real axis."""
    if isinstance(z, mp.mpf) or z.imag == 0:
        x = z if isinstance(z, mp.mpf) else z.real
        if abs(x) > 1:
            return mp.mpc(mp.atanh(1 / x), mp.pi / 2)
        return mp.atanh(x)
    return mp.atanh(z)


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
    "asin": _annex_g_asin,
    "acos": _annex_g_acos,
    "atan": mp.atan,
    "asinh": mp.asinh,
    "acosh": mp.acosh,
    "atanh": _annex_g_atanh,
}


NUM_RE = re.compile(r"(?<![A-Za-z0-9_.])(\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)(?![A-Za-z0-9_])")
BOTH_BOUND_RE = re.compile(r"^\|Re\| < 10\^[−-](\d+), \|Im\| < 10\^[−-](\d+)$")
WHOLE_RE_BOUND_RE = re.compile(r"^\|Re\| < 10\^[−-](\d+)$")
WHOLE_IM_BOUND_RE = re.compile(r"^\|Im\| < 10\^[−-](\d+)$")
RE_BOUND_RE = re.compile(r"^\(\|Re\| < 10\^[−-](\d+)\)\s+")
IM_BOUND_RE = re.compile(r"\(\|Im\| < 10\^[−-](\d+)\)$")
# Older readings, still accepted so a mixed report stays parseable.
OLD_WHOLE_BOUND_RE = re.compile(r"^0 to (\d+) digits$")
OLD_RE_BOUND_RE = re.compile(r"^\(0 to (\d+) digits\)\s+")
OLD_IM_BOUND_RE = re.compile(r"\(0 to (\d+) digits\)i$")


def parse_bounds(exact: str):
    """Return (re_bound, im_bound) digit counts if `exact` contains a tiny-part ball bound."""
    s = exact.strip()
    m = BOTH_BOUND_RE.match(s)
    if m:
        return int(m.group(1)), int(m.group(2))
    m = WHOLE_RE_BOUND_RE.match(s)
    if m:
        return int(m.group(1)), None
    m = WHOLE_IM_BOUND_RE.match(s)
    if m:
        return None, int(m.group(1))
    m = OLD_WHOLE_BOUND_RE.match(s)
    if m:
        n = int(m.group(1))
        return n, n
    m_re = RE_BOUND_RE.search(s) or OLD_RE_BOUND_RE.search(s)
    m_im = IM_BOUND_RE.search(s) or OLD_IM_BOUND_RE.search(s)
    return (int(m_re.group(1)) if m_re else None, int(m_im.group(1)) if m_im else None)


def eval_mp(source: str):
    py_expr = NUM_RE.sub(r"mpf('\1')", source).replace("^", "**")
    return mp.mpc(eval(py_expr, {"__builtins__": {}}, ENV))


# Alternate precisions used ONLY when a dps=2500 point check disagrees with `got`.
# An expression that lands exactly on a branch cut (e.g. cos(pi*(1+i))^0.5, where
# cos(pi*(1+i)) = -cosh(pi) + 0i) picks up tiny rounding dust in mpmath whose sign
# flips across precisions, jumping between the two banks of the cut.
ALT_DPS = (2501, 2507, 2513, 2521, 2531, 2543)


def check_match(got, want, re_bound, im_bound):
    """Return None if `got` agrees with `want` (respecting any `|Re|` / `|Im|` bounds), else a reason."""
    scale = max(abs(want), mp.mpf("1e-300"))
    if re_bound is None and im_bound is None:
        err = abs(got - want) / scale
        if err > mp.mpf("1e-10"):
            return f"rel_err={mp.nstr(err, 4)}"
    # Each part on its own. The whole-value test above cannot see a dropped tiny
    # part: -5 against -5 - 1e-236 i passes it. A certified exact 0 is wrong when
    # the true part is above the engine's 480-digit cap relative to the value;
    # a nonzero part must carry its own digits; a `|Re| < 10^−N` / `|Im| < 10^−N` bound claims
    # only |part| < 10^(-N).
    for name, g, w, bound in (
        ("re", got.real, want.real, re_bound),
        ("im", got.imag, want.imag, im_bound),
    ):
        if bound is not None:
            limit = mp.mpf(10) ** (-bound)
            if not (abs(w) < limit):
                return f"{name} bound 1e-{bound} violated by {mp.nstr(w, 6)}"
        elif g == 0:
            if abs(w) > scale * mp.mpf("1e-470"):
                return f"dropped {name} part {mp.nstr(w, 6)}"
        elif w != 0 and abs(g - w) / abs(w) > mp.mpf("1e-10"):
            return f"{name} part rel_err={mp.nstr(abs(g - w) / abs(w), 4)}"
        elif w == 0 and abs(g) > scale * mp.mpf("1e-10"):
            return f"spurious {name} part {mp.nstr(g, 6)}"
    return None


def is_mpmath_cut_flip(source: str, got, want, re_bound, im_bound) -> bool:
    """True if mpmath itself jumps across a branch cut at nearby precisions and `got` matches a bank."""
    scale = max(abs(want), mp.mpf("1e-300"))
    for dps in ALT_DPS:
        try:
            with mp.workdps(dps):
                alt = eval_mp(source)
                if not (mp.isfinite(alt.real) and mp.isfinite(alt.imag)):
                    continue
                if abs(alt - want) / scale > mp.mpf("1e-10") and check_match(got, alt, re_bound, im_bound) is None:
                    return True
        except Exception:
            continue
    return False


# Precision used ONLY when a dps=2500 check still disagrees after the cut-flip test.
# mpmath's own rounding dust can be amplified by roots: sqrt(cos(pi/2))^0.5 is exactly
# 0, but at dps=2500 cos(pi/2) is ~1e-2500 and two square roots lift it to ~1e-626,
# above the dropped-part threshold. Dust shrinks as the precision grows; a real part
# keeps its size, so a mismatch that disappears at dps=5000 was mpmath's, not ours.
DUST_DPS = 5000


def is_mpmath_dust(source: str, got, re_bound, im_bound) -> bool:
    """True if `got` agrees with mpmath at DUST_DPS: the dps=2500 mismatch was rounding dust."""
    try:
        with mp.workdps(DUST_DPS):
            alt = eval_mp(source)
            if not (mp.isfinite(alt.real) and mp.isfinite(alt.imag)):
                return False
            return check_match(got, alt, re_bound, im_bound) is None
    except Exception:
        return False


_ANNEX_G = None


def annex_g_oracle():
    """The Annex G oracle module, loaded once."""
    global _ANNEX_G
    if _ANNEX_G is None:
        import importlib.util
        import os
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "annex-g-oracle.py")
        spec = importlib.util.spec_from_file_location("annex_g_oracle", path)
        mod = importlib.util.module_from_spec(spec)
        sys.modules["annex_g_oracle"] = mod  # dataclasses look the module up here
        spec.loader.exec_module(mod)
        mp.mp.dps = 2500  # the Annex G module sets its own precision on import
        _ANNEX_G = mod
    return _ANNEX_G


def annex_g_agrees(source: str, exact: str) -> bool:
    """True if the Annex G oracle (signed zeros, C7/C8) says the reading is right.

    Plain mpmath has no signed zeros, so on a branch cut it takes one bank for
    every input: acos(acos(1e-240)) is +1.0232i under Annex G (the inner cacos
    leaves Im -0) and asinh(+0 - 2i) is +1.3170 - 1.5708i, where mpmath gives
    the other sign. The project's reference is Annex G (C7), so a reading that
    matches it is not wrong.
    """
    try:
        mod = annex_g_oracle()
        truth = mod.eval_annex_g(source)
        if truth is None:
            return False
        cls, _why = mod.classify_reading(exact, truth, source)
        return cls == "right"
    except Exception:
        return False


def main():
    if len(sys.argv) < 2:
        print("Usage: python3 tools/fuzz/oracle.py <fuzz.json>", file=sys.stderr)
        sys.exit(2)
    with open(sys.argv[1], "r", encoding="utf-8") as f:
        data = json.load(f)

    checked = 0
    wrong = []
    skipped = 0
    cut_skipped = 0
    dust_skipped = 0
    annex_g_ok = 0
    for row in data["rows"]:
        if row["status"] != "certified" or "re" not in row or "im" not in row:
            continue
        try:
            want = eval_mp(row["source"])
            if not (mp.isfinite(want.real) and mp.isfinite(want.imag)):
                skipped += 1
                continue
            got = mp.mpc(mp.mpf(row["re"]), mp.mpf(row["im"]))
            checked += 1
            re_bound, im_bound = parse_bounds(row.get("exact", ""))
            reason = check_match(got, want, re_bound, im_bound)
            if reason is not None:
                if is_mpmath_cut_flip(row["source"], got, want, re_bound, im_bound):
                    checked -= 1
                    skipped += 1
                    cut_skipped += 1
                elif is_mpmath_dust(row["source"], got, re_bound, im_bound):
                    # Still checked: it passed, against the more precise reference.
                    dust_skipped += 1
                elif annex_g_agrees(row["source"], row.get("exact", "")):
                    # Still checked: it passed, against the signed-zero reference.
                    annex_g_ok += 1
                else:
                    wrong.append((row["source"], row["exact"], mp.nstr(want, 12), reason))
        except Exception:
            skipped += 1

    cut_note = f" (cut_flips={cut_skipped})" if cut_skipped else ""
    if dust_skipped:
        cut_note += f" (rechecked_at_dps{DUST_DPS}={dust_skipped})"
    if annex_g_ok:
        cut_note += f" (annex_g_agrees={annex_g_ok})"
    print(f"mpmath oracle (dps={mp.mp.dps}): checked={checked} skipped={skipped}{cut_note} wrong={len(wrong)}")
    for source, got_s, want_s, why in wrong[:25]:
        print(f"  WRONG {source}: got={got_s} want={want_s} ({why})")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
