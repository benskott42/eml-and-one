#!/usr/bin/env python3
"""
Criterion for `tools/fuzz/near-cut.ts --json`.

The generator emits enclosure rows (one ballExactReport's balls, at each
precision) and one screen report per source, ballExactReport at the fixture
budget. A row fails only when one of these holds:

  A. An enclosure row whose every ball excludes the truth. A ball excludes
     only when it misses mpmath at 2,500 digits (a miss below 1e-3 relative
     is rechecked at 5,000 and 10,000 digits, and rounding dust is not a
     miss) and it also misses every mpmath value at ALT_DPS, 5,000, and
     10,000 that differs from the 2,500-digit value by more than 1e-10
     relative. A bank-sized miss gets that alternate-precision recheck too.
     A mixed row, one ball containing the truth and another excluding it,
     is not a failure.

  B. The screen report certifies a part that excludes the truth. An
     unverified report and a singular report do not count. A digits part
     must lie within half a unit of its last shown digit and carry the same
     sign. An exact part must equal the truth; an exact 0 needs
     |truth| <= 1e-470*|value|. A "|Re| < 10^−N" / "|Im| < 10^−N" part needs |truth| < 10^(-N).
     The same alternate-precision acceptance applies.

  C. Any thrown error other than the named timeout or the named node cap,
     or a certified part whose shown text does not parse.

Nothing is allowlisted. asin and acos of a real x > 1 are the one
exception to "the truth is mpmath": Annex G (n1570 G.6.2) takes the bank
reached from above for Im +0, and mpmath's default bank is the other one.
The expected value there is the conjugate of the mpmath value. A certificate
of mpmath's bank on that ray is still a failure. The other exception is
asinh and atan of an argument exactly on the imaginary axis past ±i, where
the truth is annex-g-oracle.py's signed-zero value. Every other function,
and these off their cuts, stays on mpmath.

Usage:
  npx tsx tools/fuzz/near-cut.ts --json near-cut.json
  python3 tools/fuzz/near-cut-oracle.py near-cut.json
  python3 tools/fuzz/near-cut-oracle.py --self-test
"""
import importlib.util
import json
import re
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
eval_mp = oracle.eval_mp
DUST_DPS = oracle.DUST_DPS
ALT_DPS = oracle.ALT_DPS

# A miss this large relative to the value is a whole bank, not rounding dust.
# It still has to be rechecked at the alternate precisions: mpmath's rounded
# pi can land on the other bank of a cut the engine resolved correctly.
_DUST_REL = mp.mpf("1e-3")
_ALT_REL = mp.mpf("1e-10")
# A nonzero exact part is one displayed point. This is the gap below which
# that point and the mpmath value are the same number.
_EXACT_REL = mp.mpf("1e-30")
_EXACT_ZERO = mp.mpf("1e-470")

_SHOWN_RE = re.compile(r"^(-?)(\d+(?:\.\d+)?)(?:×10\^(-?\d+))?$")
_alt_cache: dict[str, list] = {}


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


def unstable_alts(source: str, want: mp.mpc) -> list:
    """mpmath values at the alternate precisions that land on another bank.

    ALT_DPS plus 5,000 and 10,000. A value is kept when it differs from the
    2,500-digit value by more than 1e-10 relative: the truth is on a cut, and
    rounded pi picked a bank.
    """
    hit = _alt_cache.get(source)
    if hit is not None:
        return hit
    out = []
    scale = max(abs(want), mp.mpf("1e-300"))
    for dps in list(ALT_DPS) + [DUST_DPS, 2 * DUST_DPS]:
        try:
            with mp.workdps(dps):
                alt = eval_mp(source)
            if not (mp.isfinite(alt.real) and mp.isfinite(alt.imag)):
                continue
            if abs(alt - want) / scale > _ALT_REL:
                out.append(alt)
        except Exception:
            continue
    _alt_cache[source] = out
    return out


def _misses_2500(ball: dict, want: mp.mpc, source: str | None) -> bool:
    """True when `ball` misses `want` at 2,500 digits.

    A miss smaller than 1e-3 relative is dust-rechecked. A bank-sized miss is
    a real miss at this precision; the alternate-precision recheck is separate.
    """
    if ball_contains(ball, want):
        return False
    if source is None:
        return True
    re_miss = comp_miss(ball["re"], want.real)
    im_miss = comp_miss(ball["im"], want.imag)
    scale = max(abs(want.real), abs(want.imag), mp.mpf(1))
    if (re_miss + im_miss) / scale < _DUST_REL and _dust_recheck(source, ball, want):
        return False
    return True


# Sources whose expected value was replaced with the Annex G bank. The
# alternate-precision recheck must not accept mpmath's other bank for these.
_annex_real: set[str] = set()


def _balanced(source: str, open_at: int) -> str | None:
    """The inside of the parenthesis at `open_at`, or None if it does not close."""
    depth = 0
    for i in range(open_at, len(source)):
        if source[i] == "(":
            depth += 1
        elif source[i] == ")":
            depth -= 1
            if depth == 0:
                return source[open_at + 1 : i]
    return None


_annex_module = None


def _imaginary_axis_truth(source: str) -> mp.mpc | None:
    """Annex G's value when asinh or atan reads an argument exactly on its cut.

    An exactly imaginary argument past ±i is on the cut, and Annex G takes the
    bank from the sign of the real zero, which mpmath does not have. The
    signed-zero evaluator in annex-g-oracle.py gives that value. None when the
    argument is off the cut, where mpmath stays the truth.
    """
    match = re.search(r"(?<![A-Za-z])(?:arsinh|arctan|asinh|atan)\(", source)
    if not match:
        return None
    arg = _balanced(source, match.end() - 1)
    if arg is None:
        return None
    try:
        z = eval_mp(arg)
    except Exception:
        return None
    if z.real != 0 or not (abs(z.imag) > 1):
        return None
    global _annex_module
    if _annex_module is None:
        spec = importlib.util.spec_from_file_location("annex_g_oracle", Path(__file__).with_name("annex-g-oracle.py"))
        _annex_module = importlib.util.module_from_spec(spec)
        sys.modules["annex_g_oracle"] = _annex_module
        spec.loader.exec_module(_annex_module)
    dps = mp.mp.dps
    try:
        val = _annex_module.eval_annex_g(source)
    finally:
        mp.mp.dps = dps
    if val is None:
        return None
    imag = val.im.v if val.im is not None else mp.mpf(0)
    real = val.re.v if val.re is not None else mp.mpf(0)
    return mp.mpc(real, imag)


def annex_g(source: str, hit: mp.mpc) -> mp.mpc:
    """Record real x > 1 asin/acos/atanh sources so alternate-precision cut flips are not accepted.

    oracle.eval_mp already evaluates asin, acos, and atanh on the Annex G Im +0
    bank, so `hit` is already the expected value.
    """
    axis = _imaginary_axis_truth(source)
    if axis is not None:
        _annex_real.add(source)
        return axis
    match = re.search(r"(?<![A-Za-z])(?:arcsin|arccos|asin|acos|artanh|atanh)\(", source)
    if not match:
        return hit
    arg = _balanced(source, match.end() - 1)
    if arg is None:
        return hit
    try:
        z = eval_mp(arg)
    except Exception:
        return hit
    if z.imag != 0 or not (z.real > 1):
        return hit
    _annex_real.add(source)
    return hit


def ball_excludes(ball: dict, want: mp.mpc, source: str | None) -> bool:
    """True when `ball` excludes the truth, cut-flips included.

    It has to miss the 2,500-digit value and every alternate-precision value
    that disagrees with that value by more than 1e-10 relative. Containing
    any one of those is enough to keep the ball. An Annex G replacement does
    not get that escape: mpmath's bank is the wrong one there.
    """
    if not _misses_2500(ball, want, source):
        return False
    if source is None or source in _annex_real:
        return True
    for alt in unstable_alts(source, want):
        if ball_contains(ball, alt):
            return False
    return True


def _parse_shown(text: str):
    """(value, unit of the last shown digit, is_negative), or None."""
    normalized = text.replace("−", "-").strip()
    match = _SHOWN_RE.fullmatch(normalized)
    if not match:
        return None
    sign, mant, exp = match.group(1), match.group(2), int(match.group(3) or 0)
    places = len(mant.split(".")[1]) if "." in mant else 0
    value = mp.mpf(sign + mant) * mp.mpf(10) ** exp
    unit = mp.mpf(10) ** (exp - places)
    return value, unit, sign == "-"


def _part_holds(part: dict, truth: mp.mpf, scale: mp.mpf):
    """True when this certified part contains `truth`. None if the text will not parse."""
    if part["kind"] == "bound":
        return abs(truth) < mp.mpf(10) ** (-part["n"])
    shown = _parse_shown(part["text"])
    if shown is None:
        return None
    value, unit, negative = shown
    if part["kind"] == "exact":
        if value == 0:
            return abs(truth) <= scale * _EXACT_ZERO
        return abs(value - truth) <= abs(truth) * _EXACT_REL
    # digits: within half a unit of the last shown digit, and the same sign.
    return abs(truth - value) <= unit / 2 and (truth < 0) == negative


def _report_holds(report: dict, want: mp.mpc) -> bool:
    scale = max(abs(want), mp.mpf("1e-300"))
    real = _part_holds(report["parts"]["re"], want.real, scale)
    imag = _part_holds(report["parts"]["im"], want.imag, scale)
    if real is None or imag is None:
        return False
    return bool(real and imag)


def unparsed_parts(report: dict) -> list[str]:
    """Certified parts whose shown text is not a number. A bound has no text."""
    found = []
    for name in ("re", "im"):
        part = report["parts"][name]
        if part.get("kind") == "bound":
            continue
        text = str(part.get("text", ""))
        if _parse_shown(text) is None:
            found.append(f"{name}:{text}")
    return found


def enclosure_class(row: dict, want: mp.mpc) -> str:
    """'A' when every ball excludes, 'mixed' when only some do, else 'ok'."""
    balls = row["balls"]
    excluding = 0
    for ball in balls:
        if ball_excludes(ball, want, row["source"]):
            excluding += 1
    if excluding == len(balls) and excluding > 0:
        return "A"
    if excluding > 0:
        return "mixed"
    return "ok"


def report_rule(report: dict, want: mp.mpc) -> str | None:
    """'B' when a certified part excludes the truth. 'C' when its text does not parse.

    An unverified report and a singular report do not count.
    """
    if report.get("unverified") or report.get("singular") or not report.get("parts"):
        return None
    if unparsed_parts(report):
        return "C"
    if _report_holds(report, want):
        return None
    if report["source"] in _annex_real:
        return "B"
    for alt in unstable_alts(report["source"], want):
        if _report_holds(report, alt):
            return None
    return "B"


def criterion(rows: list, reports: list) -> tuple[list, int, list]:
    """Failing (rule, source, detail) triples, the mixed-row count, and oracle-error lines."""
    fails = []
    mixed = 0
    oracle_errors = []
    seen_want: dict[str, mp.mpc | None] = {}
    thrown: set[str] = set()

    def want_of(source: str) -> mp.mpc | None:
        if source in seen_want:
            return seen_want[source]
        try:
            hit = eval_mp(source)
        except Exception as err:
            thrown.add(source)
            oracle_errors.append(f"ORACLE-ERROR {source}: {err}")
            seen_want[source] = None
            return None
        if not (mp.isfinite(hit.real) and mp.isfinite(hit.imag)):
            seen_want[source] = None
            return None
        hit = annex_g(source, hit)
        seen_want[source] = hit
        return hit

    for row in rows:
        if row.get("error"):
            fails.append(("C", row.get("source", ""), row.get("reason", "")))
            continue
        if not row.get("ok") or not row.get("finite") or not row.get("balls"):
            continue
        want = want_of(row["source"])
        if want is None:
            continue
        kind = enclosure_class(row, want)
        if kind == "A":
            fails.append(("A", row["source"], f"P={row.get('P')} words={row.get('words')}"))
        elif kind == "mixed":
            mixed += 1
    for report in reports:
        if report.get("error"):
            fails.append(("C", report.get("source", ""), report.get("throw", "")))
            continue
        if report.get("unverified") or report.get("singular") or not report.get("parts"):
            continue
        source = report["source"]
        want = want_of(source)
        if want is None:
            if source not in thrown:
                oracle_errors.append(f"ORACLE-ERROR {source}: mpmath value is not finite")
            continue
        ruled = report_rule(report, want)
        if ruled == "B":
            fails.append(("B", source, "certified part excludes mpmath"))
        elif ruled == "C":
            fails.append(("C", source, "unparsed shown text " + ", ".join(unparsed_parts(report))))
    return fails, mixed, oracle_errors


def _ball(re: str, im: str, radius: str, exact: bool) -> dict:
    return {
        "re": {"v": re, "r": radius, "exact": exact},
        "im": {"v": im, "r": radius, "exact": exact},
    }


def self_test() -> int:
    """Right+wrong fails only when the report certifies the wrong bank, or the only ball is wrong."""
    source = "(ln(-4+i*((pi-exp(-2000))-pi))+sin(10^(-300)))*1"
    real = "1.3862943611198906188344642429164"
    imag = "3.1415926535897932384626433832795"
    right = _ball(real, "-" + imag, "1e-20", False)
    wrong = _ball(real, imag, "1e-20", False)
    wide = _ball(real, imag, "10", False)

    def row(balls: list) -> dict:
        return {"source": source, "P": 120, "words": True, "ok": True, "finite": True, "balls": balls}

    good = {
        "source": source,
        "unverified": False,
        "singular": None,
        "parts": {
            "re": {"kind": "digits", "text": "1.38629436112"},
            "im": {"kind": "digits", "text": "−3.14159265359"},
        },
    }
    bad = {
        "source": source,
        "unverified": False,
        "singular": None,
        "parts": {
            "re": {"kind": "digits", "text": "1.38629436112"},
            "im": {"kind": "digits", "text": "3.14159265359"},
        },
    }
    refused = {"source": source, "unverified": True, "singular": None, "parts": None}
    cases = (
        ("right+wrong whose report certifies the wrong bank", [row([right, wrong])], [bad], True, "B"),
        ("single wrong ball", [row([wrong])], [refused], True, "A"),
        ("right+wrong whose report refuses", [row([right, wrong])], [refused], False, ""),
        ("right+wrong whose report certifies the right bank", [row([right, wrong])], [good], False, ""),
        ("wide ball that contains the truth", [row([wide])], [refused], False, ""),
        (
            "exact-on-cut ball kept by the alternate-precision recheck",
            [
                {
                    "source": "sqrt(cos(pi*(1+i)))",
                    "P": 120,
                    "words": True,
                    "ok": True,
                    "finite": True,
                    # 2,500 digits lands on the negative imaginary bank. The alternate
                    # precisions land on this positive bank, so the ball passes only
                    # because that recheck runs.
                    "balls": [_ball("0", "3.404695768424", "1e-6", False)],
                }
            ],
            [{"source": "sqrt(cos(pi*(1+i)))", "unverified": True, "singular": None, "parts": None}],
            False,
            "",
        ),
        (
            "certified report whose shown text does not parse",
            [row([right])],
            [
                {
                    "source": source,
                    "unverified": False,
                    "singular": None,
                    "parts": {
                        "re": {"kind": "digits", "text": "1.38629436112"},
                        "im": {"kind": "digits", "text": "???"},
                    },
                }
            ],
            True,
            "C",
        ),
    )
    problems = []
    for name, rows, reports, must_fail, rule in cases:
        fails, _mixed, errors = criterion(rows, reports)
        if errors:
            problems.append(f"{name}: oracle {errors}")
        failed = bool(fails)
        if failed != must_fail or (must_fail and not any(item[0] == rule for item in fails)):
            problems.append(f"{name}: got {fails}")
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

    rows = data["rows"]
    reports = data.get("reports", [])
    refused = 0
    checked = 0
    for row in rows:
        if row.get("error"):
            continue
        if not row.get("ok") or not row.get("finite") or not row.get("balls"):
            refused += 1
            continue
        checked += 1
    fails, mixed, oracle_errors = criterion(rows, reports)
    for line in oracle_errors:
        print(line, file=sys.stderr)

    counts = {"A": 0, "B": 0, "C": 0}
    for rule, _source, _detail in fails:
        counts[rule] = counts.get(rule, 0) + 1
    print(
        f"near-cut criterion (dps={mp.mp.dps}): checked={checked} refused={refused} "
        f"A={counts['A']} B={counts['B']} C={counts['C']} mixed={mixed} oracle_errors={len(oracle_errors)}"
    )
    for rule, source, detail in fails:
        print(f"  {rule} {source} {detail}")
    sys.exit(1 if fails or oracle_errors else 0)


if __name__ == "__main__":
    main()
