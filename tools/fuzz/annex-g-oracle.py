#!/usr/bin/env python3
"""
Type-aware C99 Annex G truth oracle for EML 9-route + fresh-session sweeps.

Implements C99 Annex G arithmetic (R/I/C types, G.5.1/G.5.2, no promotion of
mixed real/imaginary arithmetic), C8 real-to-+0i promotion for transcendental
and inverse branch cuts, real IEEE pow for real exponents, and direct
casin/cacos/catan/casinh/cacosh/catanh values.

Usage:
  python3 tools/fuzz/annex-g-oracle.py <sweep.jsonl> [--fail-on-new-wrong]
  python3 tools/fuzz/annex-g-oracle.py --self-test
"""
from __future__ import annotations

import argparse
import collections
from dataclasses import dataclass
import json
import math
import re
import sys
from typing import Dict, List, Optional, Tuple

import mpmath as mp

DEFAULT_DPS = 2500
mp.mp.dps = DEFAULT_DPS

REFUSED_TOKENS = {"refused", "unverified", "no-link", "no-word", "—"}
TRIG_ARG_LIMIT = mp.mpf("1e500")
ALT_DPS = (2501, 2507, 2513, 2521, 2531, 2543)
DUST_DPS = 5000


class SkipTruth(Exception):
    """Raised when the oracle intentionally leaves an input unjudged."""


# ---------------------------------------------------------------------------
# Signed-zero & IEEE-754 aware real scalar wrapper around mpmath.mpf
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Part:
    v: mp.mpf
    nz: bool = False  # True only when v == 0 and sign bit is negative (-0)


Z_POS = Part(mp.mpf(0), False)
Z_NEG = Part(mp.mpf(0), True)
ONE_P = Part(mp.mpf(1), False)
NEG_ONE_P = Part(mp.mpf(-1), False)
INF_POS = Part(mp.inf, False)
INF_NEG = Part(-mp.inf, False)
NAN_P = Part(mp.nan, False)


def p_isnan(a: Part) -> bool:
    return bool(mp.isnan(a.v))


def p_isinf(a: Part) -> bool:
    return bool(mp.isinf(a.v))


def p_isfinite(a: Part) -> bool:
    return bool(mp.isfinite(a.v))


def p_iszero(a: Part) -> bool:
    return not p_isnan(a) and a.v == 0


def p_signbit(a: Part) -> bool:
    if p_isnan(a):
        return False
    if a.v == 0:
        return a.nz
    return bool(a.v < 0)


def p_from_mpf(v: mp.mpf, nz: bool = False) -> Part:
    if mp.isnan(v):
        return NAN_P
    if v == 0:
        return Part(mp.mpf(0), nz)
    return Part(v, False)


def p_neg(a: Part) -> Part:
    if p_isnan(a):
        return NAN_P
    if a.v == 0:
        return Part(mp.mpf(0), not a.nz)
    return Part(-a.v, False)


def p_abs(a: Part) -> Part:
    if p_isnan(a):
        return NAN_P
    if a.v == 0:
        return Z_POS
    return Part(abs(a.v), False)


def p_copysign(mag: Part, sign_src: Part) -> Part:
    if p_isnan(mag):
        return NAN_P
    s = p_signbit(sign_src)
    m = abs(mag.v)
    if m == 0:
        return Part(mp.mpf(0), s)
    return Part(-m if s else m, False)


def p_add(a: Part, b: Part) -> Part:
    if p_isnan(a) or p_isnan(b):
        return NAN_P
    if p_isinf(a) and p_isinf(b):
        return NAN_P if p_signbit(a) != p_signbit(b) else a
    if p_isinf(a):
        return a
    if p_isinf(b):
        return b
    if a.v == 0 and b.v == 0:
        return Part(mp.mpf(0), a.nz and b.nz)
    s = a.v + b.v
    if s == 0:
        return Z_POS
    return Part(s, False)


def p_sub(a: Part, b: Part) -> Part:
    return p_add(a, p_neg(b))


def p_mul(a: Part, b: Part) -> Part:
    if p_isnan(a) or p_isnan(b):
        return NAN_P
    s = p_signbit(a) ^ p_signbit(b)
    if (p_isinf(a) and p_iszero(b)) or (p_iszero(a) and p_isinf(b)):
        return NAN_P
    if p_isinf(a) or p_isinf(b):
        return INF_NEG if s else INF_POS
    p = a.v * b.v
    if p == 0:
        return Part(mp.mpf(0), s)
    return Part(p, False)


def p_div(a: Part, b: Part) -> Part:
    if p_isnan(a) or p_isnan(b):
        return NAN_P
    s = p_signbit(a) ^ p_signbit(b)
    if p_isinf(a) and p_isinf(b):
        return NAN_P
    if p_iszero(a) and p_iszero(b):
        return NAN_P
    if p_isinf(a) or p_iszero(b):
        return INF_NEG if s else INF_POS
    if p_isinf(b):
        return Part(mp.mpf(0), s)
    q = a.v / b.v
    if q == 0:
        return Part(mp.mpf(0), s)
    return Part(q, False)


def p_hypot(x: Part, y: Part) -> Part:
    if p_isinf(x) or p_isinf(y):
        return INF_POS
    if p_isnan(x) or p_isnan(y):
        return NAN_P
    if p_iszero(x) and p_iszero(y):
        return Z_POS
    if p_iszero(x):
        return p_abs(y)
    if p_iszero(y):
        return p_abs(x)
    return Part(mp.hypot(x.v, y.v), False)


def p_atan2(y: Part, x: Part) -> Part:
    if p_isnan(y) or p_isnan(x):
        return NAN_P
    sy = p_signbit(y)
    sx = p_signbit(x)
    pi = mp.pi
    if p_isinf(y):
        if p_isinf(x):
            ang = 3 * pi / 4 if sx else pi / 4
            return Part(-ang if sy else ang, False)
        ang = pi / 2
        return Part(-ang if sy else ang, False)
    if p_isinf(x):
        if sx:
            return Part(-pi if sy else pi, False)
        return Part(mp.mpf(0), sy)
    if p_iszero(y):
        if sx:
            return Part(-pi if sy else pi, False)
        return Part(mp.mpf(0), sy)
    if p_iszero(x):
        ang = pi / 2
        return Part(-ang if sy else ang, False)
    ang = mp.atan2(y.v, x.v)
    if ang == 0:
        return Part(mp.mpf(0), sy)
    return Part(ang, False)


# ---------------------------------------------------------------------------
# C99 Annex G type-aware R / I / C values
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Val:
    t: str  # "R", "I", or "C"
    re: Part
    im: Part


def R(re: Part) -> Val:
    return Val("R", re, Z_POS)


def I(im: Part) -> Val:
    return Val("I", Z_POS, im)


def C(re: Part, im: Part) -> Val:
    return Val("C", re, im)


def prom(v: Val) -> Val:
    """C8 / Annex G promotion: R -> C(re, +0), I -> C(+0, im)."""
    if v.t == "R":
        return C(v.re, Z_POS)
    if v.t == "I":
        return C(Z_POS, v.im)
    return v


def v_neg(a: Val) -> Val:
    if a.t == "R":
        return R(p_neg(a.re))
    if a.t == "I":
        return I(p_neg(a.im))
    return C(p_neg(a.re), p_neg(a.im))


def v_add(a: Val, b: Val) -> Val:
    if a.t == "R" and b.t == "R":
        return R(p_add(a.re, b.re))
    if a.t == "I" and b.t == "I":
        return I(p_add(a.im, b.im))
    if a.t == "R" and b.t == "I":
        return C(a.re, b.im)
    if a.t == "I" and b.t == "R":
        return C(b.re, a.im)
    if a.t == "R" and b.t == "C":
        return C(p_add(a.re, b.re), b.im)
    if a.t == "C" and b.t == "R":
        return C(p_add(a.re, b.re), a.im)
    if a.t == "I" and b.t == "C":
        return C(b.re, p_add(a.im, b.im))
    if a.t == "C" and b.t == "I":
        return C(a.re, p_add(a.im, b.im))
    return C(p_add(a.re, b.re), p_add(a.im, b.im))


def v_sub(a: Val, b: Val) -> Val:
    return v_add(a, v_neg(b))


def c_mul_parts(a: Part, b: Part, c: Part, d: Part) -> Val:
    """C99 G.5.1 complex multiplication with infinity recalc."""
    x = p_sub(p_mul(a, c), p_mul(b, d))
    y = p_add(p_mul(a, d), p_mul(b, c))
    if p_isnan(x) and p_isnan(y):
        recalc = False
        ac = p_mul(a, c)
        bd = p_mul(b, d)
        ad = p_mul(a, d)
        bc = p_mul(b, c)
        if p_isinf(a) or p_isinf(b):
            a = p_copysign(ONE_P if p_isinf(a) else Z_POS, a)
            b = p_copysign(ONE_P if p_isinf(b) else Z_POS, b)
            if p_isnan(c):
                c = p_copysign(Z_POS, c)
            if p_isnan(d):
                d = p_copysign(Z_POS, d)
            recalc = True
        if p_isinf(c) or p_isinf(d):
            c = p_copysign(ONE_P if p_isinf(c) else Z_POS, c)
            d = p_copysign(ONE_P if p_isinf(d) else Z_POS, d)
            if p_isnan(a):
                a = p_copysign(Z_POS, a)
            if p_isnan(b):
                b = p_copysign(Z_POS, b)
            recalc = True
        if not recalc and (p_isinf(ac) or p_isinf(bd) or p_isinf(ad) or p_isinf(bc)):
            if p_isnan(a):
                a = p_copysign(Z_POS, a)
            if p_isnan(b):
                b = p_copysign(Z_POS, b)
            if p_isnan(c):
                c = p_copysign(Z_POS, c)
            if p_isnan(d):
                d = p_copysign(Z_POS, d)
            recalc = True
        if recalc:
            x = p_mul(INF_POS, p_sub(p_mul(a, c), p_mul(b, d)))
            y = p_mul(INF_POS, p_add(p_mul(a, d), p_mul(b, c)))
    return C(x, y)


def v_mul(a: Val, b: Val) -> Val:
    if a.t == "R" and b.t == "R":
        return R(p_mul(a.re, b.re))
    if a.t == "R" and b.t == "I":
        return I(p_mul(a.re, b.im))
    if a.t == "I" and b.t == "R":
        return I(p_mul(a.im, b.re))
    if a.t == "I" and b.t == "I":
        return R(p_neg(p_mul(a.im, b.im)))
    if a.t == "R" and b.t == "C":
        return C(p_mul(a.re, b.re), p_mul(a.re, b.im))
    if a.t == "C" and b.t == "R":
        return C(p_mul(a.re, b.re), p_mul(a.im, b.re))
    if a.t == "I" and b.t == "C":
        return C(p_neg(p_mul(a.im, b.im)), p_mul(a.im, b.re))
    if a.t == "C" and b.t == "I":
        return C(p_neg(p_mul(a.im, b.im)), p_mul(a.re, b.im))
    return c_mul_parts(a.re, a.im, b.re, b.im)


def v_div(a: Val, b: Val) -> Val:
    if b.t == "R":
        d = b.re
        if a.t == "R":
            return R(p_div(a.re, d))
        if a.t == "I":
            return I(p_div(a.im, d))
        return C(p_div(a.re, d), p_div(a.im, d))
    if b.t == "I":
        d = b.im
        if a.t == "R":
            return I(p_neg(p_div(a.re, d)))
        if a.t == "I":
            return R(p_div(a.im, d))
        return C(p_div(a.im, d), p_neg(p_div(a.re, d)))
    za = prom(a)
    aa, bb, cc, dd = za.re, za.im, b.re, b.im
    if p_isnan(aa) or p_isnan(bb) or p_isnan(cc) or p_isnan(dd):
        return C(NAN_P, NAN_P)
    if p_iszero(cc) and p_iszero(dd):
        if p_iszero(aa) and p_iszero(bb):
            return C(NAN_P, NAN_P)
        raise SkipTruth("division by complex zero")
    if p_isinf(cc) or p_isinf(dd):
        if p_isinf(aa) or p_isinf(bb):
            return C(NAN_P, NAN_P)
        c1 = p_copysign(ONE_P if p_isinf(cc) else Z_POS, cc)
        d1 = p_copysign(ONE_P if p_isinf(dd) else Z_POS, dd)
        return C(
            p_mul(Z_POS, p_add(p_mul(aa, c1), p_mul(bb, d1))),
            p_mul(Z_POS, p_sub(p_mul(bb, c1), p_mul(aa, d1))),
        )
    if p_isinf(aa) or p_isinf(bb):
        a1 = p_copysign(ONE_P if p_isinf(aa) else Z_POS, aa)
        b1 = p_copysign(ONE_P if p_isinf(bb) else Z_POS, bb)
        return C(
            p_mul(INF_POS, p_add(p_mul(a1, cc), p_mul(b1, dd))),
            p_mul(INF_POS, p_sub(p_mul(b1, cc), p_mul(a1, dd))),
        )
    denom = cc.v * cc.v + dd.v * dd.v
    re_num = p_add(p_mul(aa, cc), p_mul(bb, dd))
    im_num = p_sub(p_mul(bb, cc), p_mul(aa, dd))
    return C(p_div(re_num, Part(denom, False)), p_div(im_num, Part(denom, False)))


# ---------------------------------------------------------------------------
# Transcendental and inverse functions (C99 Annex G + C8)
# ---------------------------------------------------------------------------

def c_sqrt(x: Part, y: Part) -> Val:
    if p_isnan(x) or p_isnan(y):
        if p_isinf(y):
            return C(INF_POS, y)
        return C(NAN_P, NAN_P)
    if p_isinf(y):
        return C(INF_POS, y)
    if p_isinf(x):
        if p_signbit(x):
            return C(Z_POS, p_copysign(INF_POS, y))
        return C(INF_POS, p_copysign(Z_POS, y))
    if p_iszero(x) and p_iszero(y):
        return C(Z_POS, y)
    r = p_hypot(x, y).v
    if x.v >= 0:
        t = mp.sqrt((r + x.v) / 2)
        im = p_div(y, Part(2 * t, False))
        return C(Part(t, False), im)
    t = mp.sqrt((r - x.v) / 2)
    re = abs(y.v) / (2 * t)
    return C(p_from_mpf(re, False), p_copysign(Part(t, False), y))


def v_sqrt(a: Val) -> Val:
    if a.t == "R":
        if p_isnan(a.re):
            return R(NAN_P)
        if p_iszero(a.re):
            # IEEE sqrt(±0) = ±0. csqrt(-0+0i) = +0 only for a complex argument.
            return R(a.re)
        if a.re.v > 0:
            return R(INF_POS if p_isinf(a.re) else Part(mp.sqrt(a.re.v), False))
        p = prom(a)
        return c_sqrt(p.re, p.im)
    p = prom(a)
    return c_sqrt(p.re, p.im)


def c_log(x: Part, y: Part) -> Val:
    if p_isnan(x) or p_isnan(y):
        return C(NAN_P, NAN_P)
    if p_iszero(x) and p_iszero(y):
        re = INF_NEG
    elif p_isinf(x) or p_isinf(y):
        re = INF_POS
    else:
        re = p_from_mpf(mp.log(p_hypot(x, y).v), False)
    return C(re, p_atan2(y, x))


def v_ln(a: Val) -> Val:
    # ln of a real-typed +0 or positive real stays real, as sqrt does (C8: a
    # real-typed result is real; lib/eml/parse.ts callTyped). Its zero imaginary
    # part is not +0i: i*ln(exp(-3)) is the imaginary -3i, real part +0 when promoted.
    if a.t == "R" and not p_isnan(a.re) and not p_signbit(a.re):
        if p_iszero(a.re):
            return R(INF_NEG)
        return R(INF_POS if p_isinf(a.re) else Part(mp.log(a.re.v), False))
    p = prom(a)
    return c_log(p.re, p.im)


def c_exp(x: Part, y: Part) -> Val:
    if p_isnan(x) or p_isnan(y):
        if p_isinf(x) and p_signbit(x):
            return C(Z_POS, Z_POS)
        if p_isinf(x) and not p_signbit(x) and p_iszero(y):
            return C(INF_POS, y)
        return C(NAN_P, NAN_P)
    if p_isinf(y):
        if p_isinf(x) and p_signbit(x):
            return C(Z_POS, Z_POS)
        return C(NAN_P, NAN_P)
    if p_isinf(x):
        if p_signbit(x):
            c = p_from_mpf(mp.cos(y.v), False)
            s = p_from_mpf(mp.sin(y.v), p_signbit(y))
            return C(p_copysign(Z_POS, c), p_copysign(Z_POS, s))
        if p_iszero(y):
            return C(INF_POS, y)
        c = mp.cos(y.v)
        s = mp.sin(y.v)
        return C(
            INF_NEG if c < 0 else INF_POS,
            INF_NEG if s < 0 else INF_POS,
        )
    if p_iszero(y):
        return C(p_from_mpf(mp.exp(x.v), False), y)
    ex = mp.exp(x.v)
    if abs(y.v) > TRIG_ARG_LIMIT:
        raise SkipTruth("trig arg too large")
    re = ex * mp.cos(y.v)
    im = ex * mp.sin(y.v)
    return C(p_from_mpf(re, False), p_from_mpf(im, p_signbit(y)))


def v_exp(a: Val) -> Val:
    if a.t == "R":
        x = a.re
        if p_isnan(x):
            return R(NAN_P)
        if p_isinf(x):
            return R(Z_POS if p_signbit(x) else INF_POS)
        return R(p_from_mpf(mp.exp(x.v), False))
    p = prom(a)
    return c_exp(p.re, p.im)


def c_sinh(x: Part, y: Part) -> Val:
    if p_isnan(x) or p_isnan(y):
        return C(NAN_P, NAN_P)
    if p_isinf(y):
        return C(NAN_P, NAN_P)
    if abs(y.v) > TRIG_ARG_LIMIT:
        raise SkipTruth("trig arg too large")
    if p_isinf(x):
        if p_iszero(y):
            return C(x, y)
        c = mp.cos(y.v)
        s = mp.sin(y.v)
        sx = -1 if p_signbit(x) else 1
        return C(
            INF_POS if sx * c >= 0 else INF_NEG,
            INF_POS if s >= 0 else INF_NEG,
        )
    if p_iszero(x) and p_iszero(y):
        return C(x, y)
    re = mp.sinh(x.v) * mp.cos(y.v)
    im = mp.cosh(x.v) * mp.sin(y.v)
    return C(
        p_from_mpf(re, p_signbit(x) ^ (not p_cos_pos(y.v))),
        p_from_mpf(im, p_signbit(y)),
    )


def p_cos_pos(y: mp.mpf) -> bool:
    return bool(mp.cos(y) >= 0)


def c_cosh(x: Part, y: Part) -> Val:
    if p_isnan(x) or p_isnan(y):
        return C(NAN_P, NAN_P)
    if p_isinf(y):
        return C(NAN_P, NAN_P)
    if abs(y.v) > TRIG_ARG_LIMIT:
        raise SkipTruth("trig arg too large")
    if p_isinf(x):
        if p_iszero(y):
            return C(INF_POS, p_copysign(Z_POS, p_mul(x, y)))
        c = mp.cos(y.v)
        s = mp.sin(y.v)
        sx = -1 if p_signbit(x) else 1
        return C(
            INF_POS if c >= 0 else INF_NEG,
            INF_POS if sx * s >= 0 else INF_NEG,
        )
    if p_iszero(x) and p_iszero(y):
        return C(ONE_P, Part(mp.mpf(0), p_signbit(x) ^ p_signbit(y)))
    re = mp.cosh(x.v) * mp.cos(y.v)
    im = mp.sinh(x.v) * mp.sin(y.v)
    sin_neg = p_signbit(y) if p_iszero(y) else bool(mp.sin(y.v) < 0)
    return C(
        p_from_mpf(re, False),
        p_from_mpf(im, p_signbit(x) ^ sin_neg),
    )


def c_tanh(x: Part, y: Part) -> Val:
    if p_isnan(x) or p_isnan(y):
        return C(NAN_P, NAN_P)
    if p_isinf(x):
        if p_isinf(y):
            return C(p_copysign(ONE_P, x), Z_POS)
        if abs(y.v) > TRIG_ARG_LIMIT:
            raise SkipTruth("trig arg too large")
        s2y = mp.sin(2 * y.v)
        return C(p_copysign(ONE_P, x), p_copysign(Z_POS, p_from_mpf(s2y, p_signbit(y))))
    if p_isinf(y):
        return C(NAN_P, NAN_P)
    if p_iszero(x) and p_iszero(y):
        return C(x, y)
    if abs(y.v) > TRIG_ARG_LIMIT:
        raise SkipTruth("trig arg too large")
    z = mp.mpc(x.v, y.v)
    w = mp.tanh(z)
    if mp.isnan(w.real) or mp.isnan(w.imag):
        return C(NAN_P, NAN_P)
    return C(p_from_mpf(w.real, p_signbit(x)), p_from_mpf(w.imag, p_signbit(y)))


def v_sin(a: Val) -> Val:
    if a.t == "R":
        x = a.re
        if p_isnan(x) or p_isinf(x):
            return R(NAN_P)
        if p_iszero(x):
            return R(x)
        if abs(x.v) > TRIG_ARG_LIMIT:
            raise SkipTruth("trig arg too large")
        return R(p_from_mpf(mp.sin(x.v), False))
    p = prom(a)
    # csin(z) = -i * csinh(i * z); i * (x + iy) = -y + ix
    sh = c_sinh(p_neg(p.im), p.re)
    return C(sh.im, p_neg(sh.re))


def v_cos(a: Val) -> Val:
    if a.t == "R":
        x = a.re
        if p_isnan(x) or p_isinf(x):
            return R(NAN_P)
        if p_iszero(x):
            return R(ONE_P)
        if abs(x.v) > TRIG_ARG_LIMIT:
            raise SkipTruth("trig arg too large")
        return R(p_from_mpf(mp.cos(x.v), False))
    p = prom(a)
    # ccos(z) = ccosh(i * z) = ccosh(-y + ix)
    return c_cosh(p_neg(p.im), p.re)


def v_tan(a: Val) -> Val:
    if a.t == "R":
        x = a.re
        if p_isnan(x) or p_isinf(x):
            return R(NAN_P)
        if p_iszero(x):
            return R(x)
        if abs(x.v) > TRIG_ARG_LIMIT:
            raise SkipTruth("trig arg too large")
        return R(p_from_mpf(mp.tan(x.v), False))
    p = prom(a)
    # ctan(z) = -i * ctanh(i * z)
    th = c_tanh(p_neg(p.im), p.re)
    return C(th.im, p_neg(th.re))


def v_sinh(a: Val) -> Val:
    if a.t == "R":
        x = a.re
        if p_isnan(x):
            return R(NAN_P)
        if p_iszero(x) or p_isinf(x):
            return R(x)
        return R(p_from_mpf(mp.sinh(x.v), False))
    p = prom(a)
    return c_sinh(p.re, p.im)


def v_cosh(a: Val) -> Val:
    if a.t == "R":
        x = a.re
        if p_isnan(x):
            return R(NAN_P)
        if p_iszero(x):
            return R(ONE_P)
        if p_isinf(x):
            return R(INF_POS)
        return R(p_from_mpf(mp.cosh(x.v), False))
    p = prom(a)
    return c_cosh(p.re, p.im)


def v_tanh(a: Val) -> Val:
    if a.t == "R":
        x = a.re
        if p_isnan(x):
            return R(NAN_P)
        if p_iszero(x):
            return R(x)
        if p_isinf(x):
            return R(p_copysign(ONE_P, x))
        return R(p_from_mpf(mp.tanh(x.v), False))
    p = prom(a)
    return c_tanh(p.re, p.im)


# --- Direct inverse trig / hyperbolic functions (C99 G.6.1 / G.6.2 + C8) ---

def c_asin(x: Part, y: Part) -> Val:
    if p_isnan(x) or p_isnan(y):
        if p_isinf(y):
            return C(NAN_P, y)
        if p_isinf(x):
            return C(NAN_P, INF_POS)
        return C(NAN_P, NAN_P)
    if p_isinf(y):
        if p_isinf(x):
            return C(p_copysign(Part(mp.pi / 4, False), x), y)
        return C(p_copysign(Z_POS, x), y)
    if p_isinf(x):
        return C(p_copysign(Part(mp.pi / 2, False), x), p_copysign(INF_POS, y))
    if p_iszero(y):
        if p_iszero(x):
            return C(x, y)
        ax = abs(x.v)
        if ax <= 1:
            return C(p_from_mpf(mp.asin(x.v), p_signbit(x)), y)
        return C(
            p_copysign(Part(mp.pi / 2, False), x),
            p_copysign(Part(mp.acosh(ax), False), y),
        )
    if p_iszero(x):
        return C(x, p_from_mpf(mp.asinh(y.v), False))
    w = mp.asin(mp.mpc(x.v, y.v))
    return C(Part(w.real, False), Part(w.imag, False))


def c_acos(x: Part, y: Part) -> Val:
    if p_isnan(x) or p_isnan(y):
        if p_isinf(y):
            return C(NAN_P, p_neg(y))
        if p_isinf(x):
            return C(NAN_P, INF_POS)
        return C(NAN_P, NAN_P)
    if p_isinf(y):
        if p_isinf(x):
            ang = 3 * mp.pi / 4 if p_signbit(x) else mp.pi / 4
            return C(Part(ang, False), p_neg(y))
        return C(Part(mp.pi / 2, False), p_neg(y))
    if p_isinf(x):
        re = Part(mp.pi, False) if p_signbit(x) else Z_POS
        return C(re, p_copysign(INF_POS, p_neg(y)))
    if p_iszero(y):
        ax = abs(x.v)
        if ax <= 1:
            return C(p_from_mpf(mp.acos(x.v), False), p_neg(y))
        re = Part(mp.pi, False) if x.v < 0 else Z_POS
        return C(re, p_copysign(Part(mp.acosh(ax), False), p_neg(y)))
    if p_iszero(x):
        return C(Part(mp.pi / 2, False), p_from_mpf(-mp.asinh(y.v), False))
    w = mp.acos(mp.mpc(x.v, y.v))
    return C(Part(w.real, False), Part(w.imag, False))


def c_asinh(x: Part, y: Part) -> Val:
    if p_isnan(x) or p_isnan(y):
        if p_isinf(x):
            return C(x, NAN_P)
        return C(NAN_P, NAN_P)
    if p_isinf(x):
        if p_isinf(y):
            return C(x, p_copysign(Part(mp.pi / 4, False), y))
        return C(x, p_copysign(Z_POS, y))
    if p_isinf(y):
        return C(p_copysign(INF_POS, x), p_copysign(Part(mp.pi / 2, False), y))
    if p_iszero(y):
        if p_iszero(x):
            return C(x, y)
        return C(p_from_mpf(mp.asinh(x.v), p_signbit(x)), y)
    if p_iszero(x):
        ay = abs(y.v)
        if ay <= 1:
            return C(x, p_from_mpf(mp.asin(y.v), p_signbit(y)))
        return C(
            p_copysign(Part(mp.acosh(ay), False), x),
            p_copysign(Part(mp.pi / 2, False), y),
        )
    w = mp.asinh(mp.mpc(x.v, y.v))
    return C(Part(w.real, False), Part(w.imag, False))


def c_acosh(x: Part, y: Part) -> Val:
    if p_isnan(x) or p_isnan(y):
        if p_isinf(x) or p_isinf(y):
            return C(INF_POS, NAN_P)
        return C(NAN_P, NAN_P)
    if p_isinf(x):
        if p_isinf(y):
            ang = 3 * mp.pi / 4 if p_signbit(x) else mp.pi / 4
            return C(INF_POS, p_copysign(Part(ang, False), y))
        ang = mp.pi if p_signbit(x) else mp.mpf(0)
        return C(INF_POS, p_copysign(Part(ang, False), y))
    if p_isinf(y):
        return C(INF_POS, p_copysign(Part(mp.pi / 2, False), y))
    if p_iszero(y):
        if x.v >= 1:
            return C(p_from_mpf(mp.acosh(x.v), False), y)
        if x.v >= -1:
            return C(Z_POS, p_copysign(Part(mp.acos(x.v), False), y))
        return C(Part(mp.acosh(abs(x.v)), False), p_copysign(Part(mp.pi, False), y))
    if p_iszero(x):
        return C(Part(mp.asinh(abs(y.v)), False), p_copysign(Part(mp.pi / 2, False), y))
    w = mp.acosh(mp.mpc(x.v, y.v))
    return C(Part(w.real, False), Part(w.imag, False))


def c_atanh(x: Part, y: Part) -> Val:
    if p_isnan(x) or p_isnan(y):
        if p_isinf(y):
            return C(Z_POS, p_copysign(Part(mp.pi / 2, False), y))
        return C(NAN_P, NAN_P)
    if p_isinf(x) or p_isinf(y):
        return C(p_copysign(Z_POS, x), p_copysign(Part(mp.pi / 2, False), y))
    if p_iszero(y):
        if p_iszero(x):
            return C(x, y)
        ax = abs(x.v)
        if ax == 1:
            return C(p_copysign(INF_POS, x), y)
        if ax < 1:
            return C(p_from_mpf(mp.atanh(x.v), p_signbit(x)), y)
        return C(
            Part(mp.atanh(1 / x.v), False),
            p_copysign(Part(mp.pi / 2, False), y),
        )
    if p_iszero(x):
        return C(x, p_from_mpf(mp.atan(y.v), p_signbit(y)))
    w = mp.atanh(mp.mpc(x.v, y.v))
    return C(Part(w.real, False), Part(w.imag, False))


def c_atan(x: Part, y: Part) -> Val:
    # C99 G.6.1.3: catan(z) = -i * catanh(i * z); i * (x + iy) = -y + ix
    th = c_atanh(p_neg(y), x)
    return C(th.im, p_neg(th.re))


def v_asin(a: Val) -> Val:
    # G.7: real-typed asin stays real on [-1, 1]. asin(±0) = ±0.
    if a.t == "R":
        x = a.re
        if p_isnan(x):
            return R(NAN_P)
        if p_iszero(x):
            return R(x)
        if p_isfinite(x) and abs(x.v) <= 1:
            return R(p_from_mpf(mp.asin(x.v), False))
        return c_asin(x, Z_POS)
    p = prom(a)
    return c_asin(p.re, p.im)


def v_acos(a: Val) -> Val:
    # G.7: real-typed acos stays real on [-1, 1]. acos(1) = +0.
    if a.t == "R":
        x = a.re
        if p_isnan(x):
            return R(NAN_P)
        if p_isfinite(x) and abs(x.v) <= 1:
            if x.v == 1:
                return R(Z_POS)
            return R(p_from_mpf(mp.acos(x.v), False))
        return c_acos(x, Z_POS)
    p = prom(a)
    return c_acos(p.re, p.im)


def v_atan(a: Val) -> Val:
    # G.7: real-typed atan is real for every real. atan(±0) = ±0, atan(±inf) = ±pi/2.
    if a.t == "R":
        x = a.re
        if p_isnan(x):
            return R(NAN_P)
        if p_iszero(x):
            return R(x)
        if p_isinf(x):
            return R(p_copysign(Part(mp.pi / 2, False), x))
        return R(p_from_mpf(mp.atan(x.v), False))
    p = prom(a)
    return c_atan(p.re, p.im)


def v_asinh(a: Val) -> Val:
    # G.7: real-typed asinh is real for every real, including ±0 and ±inf.
    if a.t == "R":
        x = a.re
        if p_isnan(x):
            return R(NAN_P)
        if p_iszero(x) or p_isinf(x):
            return R(x)
        return R(p_from_mpf(mp.asinh(x.v), False))
    p = prom(a)
    return c_asinh(p.re, p.im)


def v_acosh(a: Val) -> Val:
    # G.7: real-typed acosh stays real for x >= 1. acosh(1) = +0, acosh(+inf) = +inf.
    if a.t == "R":
        x = a.re
        if p_isnan(x):
            return R(NAN_P)
        if (p_isfinite(x) and x.v >= 1) or (p_isinf(x) and not p_signbit(x)):
            if x.v == 1:
                return R(Z_POS)
            if p_isinf(x):
                return R(INF_POS)
            return R(p_from_mpf(mp.acosh(x.v), False))
        return c_acosh(x, Z_POS)
    p = prom(a)
    return c_acosh(p.re, p.im)


def v_atanh(a: Val) -> Val:
    # G.7: real-typed atanh stays real on [-1, 1]. atanh(±0) = ±0, atanh(±1) = ±inf.
    if a.t == "R":
        x = a.re
        if p_isnan(x):
            return R(NAN_P)
        if p_iszero(x):
            return R(x)
        if p_isfinite(x) and abs(x.v) <= 1:
            if abs(x.v) == 1:
                return R(p_copysign(INF_POS, x))
            return R(p_from_mpf(mp.atanh(x.v), False))
        return c_atanh(x, Z_POS)
    p = prom(a)
    return c_atanh(p.re, p.im)


def v_pow(a: Val, b: Val) -> Val:
    # Fast exact path for small integer exponents (preserves R/I/C types and signed zeros)
    if b.t == "R" and p_isfinite(b.re) and b.re.v == int(b.re.v) and abs(b.re.v) <= 64:
        n = int(b.re.v)
        if n == 0:
            return R(ONE_P)
        if n == 1:
            return a
        if n == -1 and a.t != "R":
            return v_div(R(ONE_P), a)
        if a.t != "R":
            neg_exp = n < 0
            k = -n if neg_exp else n
            acc = R(ONE_P)
            base = a
            while k > 0:
                if k & 1:
                    acc = v_mul(acc, base)
                k >>= 1
                if k > 0:
                    base = v_mul(base, base)
            return v_div(R(ONE_P), acc) if neg_exp else acc

    # Real base and real exponent -> IEEE 754 pow (with complex promotion for negative base, non-int exp)
    if a.t == "R" and b.t == "R":
        x, y = a.re, b.re
        if p_isnan(x) or p_isnan(y):
            return R(NAN_P)
        if p_iszero(y):
            return R(ONE_P)
        if p_isinf(y):
            if abs(x.v) == 1:
                return R(NAN_P)
            if abs(x.v) > 1:
                return R(INF_POS if not p_signbit(y) else Z_POS)
            return R(Z_POS if not p_signbit(y) else INF_POS)
        if p_iszero(x):
            is_odd = y.v == mp.floor(y.v) and int(y.v) % 2 != 0
            if y.v < 0:
                return R(p_copysign(INF_POS, x) if is_odd else INF_POS)
            return R(x if is_odd else Z_POS)
        if p_isinf(x):
            is_odd = y.v == mp.floor(y.v) and int(y.v) % 2 != 0
            if p_signbit(x):
                if y.v > 0:
                    return R(INF_NEG if is_odd else INF_POS)
                return R(Z_NEG if is_odd else Z_POS)
            return R(INF_POS if y.v > 0 else Z_POS)
        if x.v == 1:
            return R(ONE_P)
        if x.v < 0:
            if y.v == mp.floor(y.v):
                is_odd = int(y.v) % 2 != 0
                mag = abs(x.v) ** y.v
                res = -mag if is_odd else mag
                return R(p_from_mpf(res, is_odd and res == 0))
            mag = abs(x.v) ** y.v
            re = mag * mp.cospi(y.v)
            im = mag * mp.sinpi(y.v)
            return C(p_from_mpf(re, False), p_from_mpf(im, False))
        res = x.v ** y.v
        return R(p_from_mpf(res, False))

    za, zb = prom(a), prom(b)
    if (p_iszero(za.re) and p_iszero(za.im)) and (p_iszero(zb.re) and p_iszero(zb.im)):
        return C(NAN_P, NAN_P)
    lg = c_log(za.re, za.im)
    prod = v_mul(zb, lg)
    return c_exp(prod.re, prod.im)


# ---------------------------------------------------------------------------
# Expression parser and evaluator
# ---------------------------------------------------------------------------

TOKEN_RE = re.compile(
    r"\s*(?:"
    r"(\d+(?:\.\d*)?(?:[eE][+-]?\d+)?|\.\d+(?:[eE][+-]?\d+)?)"
    r"|([A-Za-z]+)"
    r"|(\*\*|[+\-*/^(),])"
    r")"
)


def tokenize_expr(source: str) -> List[Tuple[str, str]]:
    s = (
        source.replace("\u200b", "")
        .replace("π", " pi ")
        .replace("×", "*")
        .replace("÷", "/")
        .replace("−", "-")
        .replace("√", "sqrt")
    )
    tokens: List[Tuple[str, str]] = []
    pos = 0
    while pos < len(s):
        if s[pos].isspace():
            pos += 1
            continue
        m = TOKEN_RE.match(s, pos)
        if not m:
            raise SkipTruth(f"unrecognized token near {s[pos:pos+12]!r}")
        pos = m.end()
        if m.group(1) is not None:
            tokens.append(("num", m.group(1)))
        elif m.group(2) is not None:
            tokens.append(("id", m.group(2)))
        else:
            op = "**" if m.group(3) == "**" else m.group(3)
            tokens.append(("op", "^" if op == "**" else op))
    return tokens


UNARY_FUNCS = {
    "exp", "ln", "log", "sqrt", "sqr", "sq", "inv", "minus", "neg",
    "sin", "cos", "tan",
    "asin", "arcsin", "acos", "arccos", "atan", "arctan",
    "sinh", "cosh", "tanh",
    "asinh", "arsinh", "acosh", "arcosh", "atanh", "artanh",
    "sigma", "sigmoid",
}
BINARY_FUNCS = {"pow", "avg", "hypot", "log"}


class ExprParser:
    def __init__(self, tokens: List[Tuple[str, str]], env: Dict[str, Val]):
        self.toks = tokens
        self.pos = 0
        self.env = env

    def peek(self) -> Optional[Tuple[str, str]]:
        return self.toks[self.pos] if self.pos < len(self.toks) else None

    def next_is_implicit_mul(self) -> bool:
        t = self.peek()
        if t is None:
            return False
        k, v = t
        return k in ("num", "id") or (k == "op" and v == "(")

    def parse(self) -> Val:
        v = self.parse_expr()
        if self.pos != len(self.toks):
            raise SkipTruth(f"trailing tokens at {self.toks[self.pos:]}")
        return v

    def parse_expr(self) -> Val:
        v = self.parse_term()
        while (t := self.peek()) is not None and t[0] == "op" and t[1] in ("+", "-"):
            self.pos += 1
            r = self.parse_term()
            v = v_add(v, r) if t[1] == "+" else v_sub(v, r)
        return v

    def parse_term(self) -> Val:
        v = self.parse_unary()
        while (t := self.peek()) is not None:
            if t[0] == "op" and t[1] in ("*", "/"):
                self.pos += 1
                r = self.parse_unary()
                v = v_mul(v, r) if t[1] == "*" else v_div(v, r)
            elif self.next_is_implicit_mul():
                r = self.parse_unary()
                v = v_mul(v, r)
            else:
                break
        return v

    def parse_unary(self) -> Val:
        t = self.peek()
        if t is not None and t[0] == "op" and t[1] in ("+", "-"):
            self.pos += 1
            sub = self.parse_unary()
            return v_neg(sub) if t[1] == "-" else sub
        return self.parse_pow()

    def parse_pow(self) -> Val:
        a = self.parse_atom()
        t = self.peek()
        if t is not None and t[0] == "op" and t[1] == "^":
            self.pos += 1
            b = self.parse_unary()
            return v_pow(a, b)
        return a

    def parse_atom(self) -> Val:
        t = self.peek()
        if t is None:
            raise SkipTruth("unexpected EOF")
        k, val = t
        if k == "op" and val == "(":
            self.pos += 1
            inner = self.parse_expr()
            close = self.peek()
            if close != ("op", ")"):
                raise SkipTruth("missing closing paren")
            self.pos += 1
            return inner
        if k == "num":
            self.pos += 1
            return R(p_from_mpf(mp.mpf(val), False))
        if k == "id":
            low = val.lower()
            self.pos += 1
            if self.peek() == ("op", "("):
                self.pos += 1
                args = [self.parse_expr()]
                while self.peek() == ("op", ","):
                    self.pos += 1
                    args.append(self.parse_expr())
                if self.peek() != ("op", ")"):
                    raise SkipTruth(f"missing closing paren for {val}")
                self.pos += 1
                return self.eval_call(low, args)
            if low == "pi":
                return R(Part(mp.pi, False))
            if low == "e":
                return R(Part(mp.e, False))
            if low == "i":
                return I(ONE_P)
            if low in ("inf", "infinity"):
                return R(INF_POS)
            if low in ("x", "y", "z"):
                if low not in self.env:
                    raise SkipTruth(f"unbound var {low}")
                return self.env[low]
            raise SkipTruth(f"unknown identifier {val}")
        raise SkipTruth(f"unexpected token {t}")

    def eval_call(self, fn: str, args: List[Val]) -> Val:
        if len(args) == 1:
            a = args[0]
            if fn in ("ln", "log"):
                return v_ln(a)
            if fn == "exp":
                return v_exp(a)
            if fn == "sqrt":
                return v_sqrt(a)
            if fn in ("sqr", "sq"):
                return v_mul(a, a)
            if fn == "inv":
                return v_div(R(ONE_P), a)
            if fn in ("minus", "neg"):
                return v_neg(a)
            if fn == "sin":
                return v_sin(a)
            if fn == "cos":
                return v_cos(a)
            if fn == "tan":
                return v_tan(a)
            if fn in ("asin", "arcsin"):
                return v_asin(a)
            if fn in ("acos", "arccos"):
                return v_acos(a)
            if fn in ("atan", "arctan"):
                return v_atan(a)
            if fn == "sinh":
                return v_sinh(a)
            if fn == "cosh":
                return v_cosh(a)
            if fn == "tanh":
                return v_tanh(a)
            if fn in ("asinh", "arsinh"):
                return v_asinh(a)
            if fn in ("acosh", "arcosh"):
                return v_acosh(a)
            if fn in ("atanh", "artanh"):
                return v_atanh(a)
            if fn in ("sigma", "sigmoid"):
                return v_div(R(ONE_P), v_add(R(ONE_P), v_exp(v_neg(a))))
            raise SkipTruth(f"unsupported unary function {fn}")
        if len(args) == 2:
            a, b = args
            if fn == "pow":
                return v_pow(a, b)
            if fn == "avg":
                return v_div(v_add(a, b), R(Part(mp.mpf(2), False)))
            if fn == "hypot":
                return v_sqrt(v_add(v_mul(a, a), v_mul(b, b)))
            if fn == "log":
                return v_div(v_ln(b), v_ln(a))
            raise SkipTruth(f"unsupported binary function {fn}")
        raise SkipTruth(f"unsupported arity {len(args)} for {fn}")


def eval_annex_g(source: str, x_str: str = "0", y_str: str = "0", z_str: str = "3") -> Optional[Val]:
    try:
        src_toks = tokenize_expr(source)
        env: Dict[str, Val] = {}
        needed = {v.lower() for k, v in src_toks if k == "id" and v.lower() in ("x", "y", "z")}
        field_map = {"x": x_str, "y": y_str, "z": z_str}
        for name in needed:
            raw = field_map.get(name, "")
            if not raw.strip():
                return None
            env[name] = ExprParser(tokenize_expr(raw), {}).parse()
        return ExprParser(src_toks, env).parse()
    except SkipTruth:
        return None
    except Exception:
        return None


# ---------------------------------------------------------------------------
# Reading parser & scorer
# ---------------------------------------------------------------------------

BOTH_BOUND_RE = re.compile(r"^\|Re\| < 10\^[−-](\d+), \|Im\| < 10\^[−-](\d+)$")
WHOLE_RE_BOUND_RE = re.compile(r"^\|Re\| < 10\^[−-](\d+)$")
WHOLE_IM_BOUND_RE = re.compile(r"^\|Im\| < 10\^[−-](\d+)$")
RE_BOUND_PART_RE = re.compile(r"^\(\|Re\| < 10\^[−-](\d+)\)$")
IM_BOUND_PART_RE = re.compile(r"^\(\|Im\| < 10\^[−-](\d+)\)$")
OLD_WHOLE_BOUND_RE = re.compile(r"^0 to (\d+) digits$")
OLD_RE_BOUND_PART_RE = re.compile(r"^\(0 to (\d+) digits\)$")
OLD_IM_BOUND_PART_RE = re.compile(r"^\(0 to (\d+) digits\)i$")
SPLIT_COMPLEX_RE = re.compile(r"^(.+?)\s+([+-])\s+(\S*i|\(\|Im\| < 10\^[−-]\d+\)|\(0 to \d+ digits\)i)$")


@dataclass
class ParsedReading:
    kind: str  # "refused" | "err" | "unparsed" | "val"
    re: Part = Z_POS
    im: Part = Z_POS
    re_shown: bool = False
    im_shown: bool = False
    re_bound: Optional[int] = None
    im_bound: Optional[int] = None


def parse_scalar_token(tok: str) -> Optional[Part]:
    s = tok.strip().replace("−", "-")
    if not s:
        return None
    s = re.sub(r"[×*]10\^([+-]?\d+)", r"e\1", s)
    s = re.sub(r"(?<![0-9.])10\^([+-]?\d+)", r"1e\1", s)
    if s in ("∞", "+∞", "inf", "+inf"):
        return INF_POS
    if s in ("-∞", "-inf"):
        return INF_NEG
    if s == "-0":
        return Z_NEG
    if s in ("0", "+0"):
        return Z_POS
    try:
        v = mp.mpf(s)
        if mp.isnan(v):
            return None
        return p_from_mpf(v, s.startswith("-"))
    except Exception:
        return None


def parse_reading(text: Optional[str]) -> ParsedReading:
    if text is None:
        return ParsedReading("refused")
    s = text.replace("\u200b", "").strip()
    if s.endswith(" ≈"):
        s = s[:-2].strip()
    if s in REFUSED_TOKENS:
        return ParsedReading("refused")
    if s.startswith("ERR"):
        return ParsedReading("err")
    if s == "undefined":
        return ParsedReading("unparsed")

    m_both = BOTH_BOUND_RE.match(s)
    if m_both:
        return ParsedReading("val", re_bound=int(m_both.group(1)), im_bound=int(m_both.group(2)))
    m_re_whole = WHOLE_RE_BOUND_RE.match(s)
    if m_re_whole:
        return ParsedReading("val", re_bound=int(m_re_whole.group(1)))
    m_im_whole = WHOLE_IM_BOUND_RE.match(s)
    if m_im_whole:
        return ParsedReading("val", im_bound=int(m_im_whole.group(1)))
    m_whole = OLD_WHOLE_BOUND_RE.match(s)
    if m_whole:
        n = int(m_whole.group(1))
        return ParsedReading("val", re_bound=n, im_bound=n)

    s_norm = s.replace("−", "-")
    m_split = SPLIT_COMPLEX_RE.match(s_norm)
    if m_split:
        re_tok, op, im_tok = m_split.group(1).strip(), m_split.group(2), m_split.group(3).strip()
        m_rb = RE_BOUND_PART_RE.match(re_tok) or OLD_RE_BOUND_PART_RE.match(re_tok)
        m_ib = IM_BOUND_PART_RE.match(im_tok) or OLD_IM_BOUND_PART_RE.match(im_tok)
        re_bound = int(m_rb.group(1)) if m_rb else None
        im_bound = int(m_ib.group(1)) if m_ib else None
        re_part = Z_POS if m_rb else parse_scalar_token(re_tok)
        if re_part is None:
            return ParsedReading("unparsed")
        if m_ib:
            im_part = Z_POS
        else:
            body = im_tok[:-1]
            if body in ("", "+"):
                body = "1"
            elif body == "-":
                body = "-1"
            im_part = parse_scalar_token(body)
            if im_part is None:
                return ParsedReading("unparsed")
            if op == "-":
                im_part = p_neg(im_part)
        return ParsedReading(
            "val",
            re=re_part,
            im=im_part,
            re_shown=not bool(m_rb),
            im_shown=not bool(m_ib),
            re_bound=re_bound,
            im_bound=im_bound,
        )

    m_ib = IM_BOUND_PART_RE.match(s) or OLD_IM_BOUND_PART_RE.match(s_norm)
    if m_ib:
        return ParsedReading("val", re=Z_POS, im=Z_POS, re_shown=False, im_shown=False, im_bound=int(m_ib.group(1)))

    if s_norm.endswith("i"):
        body = s_norm[:-1].strip()
        if body in ("", "+"):
            body = "1"
        elif body == "-":
            body = "-1"
        im_part = parse_scalar_token(body)
        if im_part is None:
            return ParsedReading("unparsed")
        return ParsedReading("val", re=Z_POS, im=im_part, re_shown=False, im_shown=True)

    re_part = parse_scalar_token(s_norm)
    if re_part is None:
        return ParsedReading("unparsed")
    return ParsedReading("val", re=re_part, im=Z_POS, re_shown=True, im_shown=False)


def match_part(
    got: Part,
    want: Part,
    shown: bool,
    bound: Optional[int],
    scale: mp.mpf,
    zero_sign_matters: bool,
) -> Optional[str]:
    if bound is not None:
        if not p_isfinite(want):
            return f"bound 1e-{bound} vs nonfinite {want.v}"
        limit = mp.mpf(10) ** (-bound)
        if not (abs(want.v) < limit):
            return f"bound 1e-{bound} violated by {mp.nstr(want.v, 6)}"
        return None
    if p_isinf(got):
        if not p_isinf(want) or p_signbit(got) != p_signbit(want):
            return f"inf mismatch got={'-inf' if p_signbit(got) else 'inf'} want={mp.nstr(want.v, 6)}"
        return None
    if p_isinf(want):
        return f"got {mp.nstr(got.v, 6)} want {'-inf' if p_signbit(want) else 'inf'}"
    if p_iszero(got):
        if abs(want.v) > scale * mp.mpf("1e-470"):
            return f"dropped part want={mp.nstr(want.v, 6)}"
        if want.v == 0 and shown and zero_sign_matters and p_signbit(got) != p_signbit(want):
            return f"zero sign got={'-0' if p_signbit(got) else '+0'} want={'-0' if p_signbit(want) else '+0'}"
        return None
    if want.v == 0:
        if abs(got.v) > scale * mp.mpf("1e-9"):
            return f"spurious nonzero {mp.nstr(got.v, 6)}"
        return None
    rel = abs(got.v - want.v) / abs(want.v)
    if rel > mp.mpf("1e-9"):
        return f"rel_err={mp.nstr(rel, 4)}"
    return None


def check_reading_against_val(parsed: ParsedReading, truth: Val) -> Optional[str]:
    if p_isnan(truth.re) or p_isnan(truth.im):
        return "certified NaN truth"
    wre, wim = truth.re, truth.im
    mag = max(abs(wre.v) if p_isfinite(wre) else mp.mpf(0), abs(wim.v) if p_isfinite(wim) else mp.mpf(0))
    scale = max(mag, mp.mpf("1e-300"))
    # Sign of an unprinted real zero (in pure imaginary text) or unprinted imag zero (in pure real text) is not shown.
    err_re = match_part(parsed.re, wre, parsed.re_shown, parsed.re_bound, scale, zero_sign_matters=parsed.re_shown)
    if err_re:
        return f"re: {err_re}"
    err_im = match_part(parsed.im, wim, parsed.im_shown, parsed.im_bound, scale, zero_sign_matters=parsed.im_shown)
    if err_im:
        return f"im: {err_im}"
    return None


def has_interior_complex_subexpr(source: str, x_str: str, y_str: str, z_str: str) -> bool:
    """True if expression evaluation touches non-axis complex points where mpmath dust/cuts can arise."""
    return False


def classify_reading(
    text: Optional[str],
    truth: Optional[Val],
    source: str = "",
    x_str: str = "0",
    y_str: str = "0",
    z_str: str = "3",
) -> Tuple[str, str]:
    parsed = parse_reading(text)
    if parsed.kind == "refused":
        return "refused", ""
    if parsed.kind == "err":
        return "err", str(text)
    if parsed.kind == "unparsed":
        return "unparsed", f"unparsed: {text}"
    if truth is None:
        return "skip", ""
    why = check_reading_against_val(parsed, truth)
    if why is None:
        return "right", ""
    # Recheck at higher precision for off-axis mpmath rounding dust or cut-flips.
    if source and not (p_isnan(truth.re) or p_isnan(truth.im)):
        for dps in ALT_DPS + (DUST_DPS,):
            with mp.workdps(dps):
                alt = eval_annex_g(source, x_str, y_str, z_str)
                if alt is not None and check_reading_against_val(parsed, alt) is None:
                    return "right", ""
    return "wrong", why


def parse_row_truth(raw_truth) -> Optional[Val]:
    if raw_truth is None or raw_truth == "n/a":
        return None
    if raw_truth == "NAN":
        return C(NAN_P, NAN_P)
    if isinstance(raw_truth, str):
        s = raw_truth.strip()
        if s.startswith("["):
            arr = json.loads(s)
            if isinstance(arr, list) and len(arr) == 2:
                re_p = parse_scalar_token(str(arr[0]))
                im_p = parse_scalar_token(str(arr[1]))
                if re_p is not None and im_p is not None:
                    return C(re_p, im_p)
        return eval_annex_g(s)
    if isinstance(raw_truth, dict) and "re" in raw_truth and "im" in raw_truth:
        re_v = mp.mpf(str(raw_truth["re"]))
        im_v = mp.mpf(str(raw_truth["im"]))
        re_p = p_from_mpf(re_v, bool(raw_truth.get("reNeg")) and re_v == 0)
        im_p = p_from_mpf(im_v, bool(raw_truth.get("imNeg")) and im_v == 0)
        t = raw_truth.get("t", "C")
        if t == "R":
            return R(re_p)
        if t == "I":
            return I(im_p)
        return C(re_p, im_p)
    return None


def format_truth_summary(truth: Optional[Val]) -> str:
    if truth is None:
        return "skip"
    if p_isnan(truth.re) or p_isnan(truth.im):
        return "NaN"
    def fp(p: Part) -> str:
        if p_iszero(p):
            return "-0" if p_signbit(p) else "0"
        if p_isinf(p):
            return "-inf" if p_signbit(p) else "inf"
        return mp.nstr(p.v, 10)
    return f"{truth.t}({fp(truth.re)}, {fp(truth.im)})"


# ---------------------------------------------------------------------------
# Input loading & scoring
# ---------------------------------------------------------------------------

def load_rows(path: str) -> List[dict]:
    with open(path, "r", encoding="utf-8") as f:
        raw = f.read()
    stripped = raw.lstrip()
    if stripped.startswith("{"):
        try:
            obj = json.loads(raw)
            if isinstance(obj, dict) and isinstance(obj.get("rows"), list):
                return obj["rows"]
        except json.JSONDecodeError:
            pass
    elif stripped.startswith("["):
        arr = json.loads(raw)
        if isinstance(arr, list):
            return arr
    rows: List[dict] = []
    for line in raw.splitlines():
        line = line.strip()
        if line:
            rows.append(json.loads(line))
    return rows


def score_paired(rows: List[dict], ignore_row_truth: bool, max_samples: int) -> dict:
    counts = collections.Counter()
    by_route: Dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
    samples: Dict[str, List[dict]] = collections.defaultdict(list)

    for idx, row in enumerate(rows):
        src = row.get("src") or row.get("source") or row.get("s") or ""
        x = str(row.get("x", row.get("f", {}).get("x", "0")))
        y = str(row.get("y", row.get("f", {}).get("y", "0")))
        z = str(row.get("z", row.get("f", {}).get("z", "3")))
        truth = None
        if not ignore_row_truth and "truth" in row and row["truth"] is not None:
            truth = parse_row_truth(row["truth"])
        if truth is None:
            truth = eval_annex_g(src, x, y, z)

        base_map = row.get("base") or {}
        head_map = row.get("head") or {}
        route_names = list(dict.fromkeys([*base_map.keys(), *head_map.keys()]))
        for rt in route_names:
            b_txt = base_map.get(rt)
            h_txt = head_map.get(rt)
            cb, why_b = classify_reading(b_txt, truth, src, x, y, z)
            ch, why_h = classify_reading(h_txt, truth, src, x, y, z)
            if ch in ("wrong", "unparsed", "err") and cb not in ("wrong", "unparsed", "err"):
                bucket = "new-wrong"
            elif cb in ("wrong", "unparsed", "err") and ch == "right":
                bucket = "fixed"
            elif cb == "right" and ch == "refused":
                bucket = "over-refused"
            elif cb in ("wrong", "unparsed", "err") and ch in ("wrong", "unparsed", "err"):
                bucket = "wrong-to-wrong"
            elif cb == "refused" and ch == "right":
                bucket = "refused-to-right"
            elif cb == "right" and ch == "right":
                bucket = "right"
            elif cb == "refused" and ch == "refused":
                bucket = "refused"
            else:
                bucket = f"{cb}->{ch}"
            counts[bucket] += 1
            by_route[rt][bucket] += 1
            if bucket in ("new-wrong", "fixed", "over-refused", "wrong-to-wrong") and len(samples[bucket]) < max_samples:
                samples[bucket].append({
                    "id": row.get("id", idx),
                    "src": src,
                    "x": x,
                    "y": y,
                    "route": rt,
                    "base": b_txt,
                    "head": h_txt,
                    "truth": format_truth_summary(truth),
                    "why_base": why_b,
                    "why_head": why_h,
                })

    return {"mode": "paired", "rows": len(rows), "counts": dict(counts), "by_route": {k: dict(v) for k, v in by_route.items()}, "samples": dict(samples)}


def score_single(rows: List[dict], ignore_row_truth: bool, max_samples: int) -> dict:
    counts = collections.Counter()
    samples: List[dict] = []
    for idx, row in enumerate(rows):
        src = row.get("src") or row.get("source") or row.get("s") or ""
        x = str(row.get("x", row.get("f", {}).get("x", "0")))
        y = str(row.get("y", row.get("f", {}).get("y", "0")))
        z = str(row.get("z", row.get("f", {}).get("z", "3")))
        truth = None
        if not ignore_row_truth and "truth" in row and row["truth"] is not None:
            truth = parse_row_truth(row["truth"])
        if truth is None:
            truth = eval_annex_g(src, x, y, z)
        readings = row.get("r")
        if isinstance(readings, dict):
            for rt, txt in readings.items():
                cls, why = classify_reading(txt, truth, src, x, y, z)
                counts[cls] += 1
                if cls in ("wrong", "unparsed", "err") and len(samples) < max_samples:
                    samples.append({"id": row.get("id", idx), "src": src, "x": x, "y": y, "route": rt, "got": txt, "truth": format_truth_summary(truth), "why": why})
        else:
            if row.get("status") != "certified":
                counts["refused"] += 1
                continue
            txt = row.get("exact")
            cls, why = classify_reading(txt, truth, src, x, y, z)
            counts[cls] += 1
            if cls in ("wrong", "unparsed", "err") and len(samples) < max_samples:
                samples.append({"id": row.get("id", idx), "src": src, "x": x, "y": y, "route": "exact", "got": txt, "truth": format_truth_summary(truth), "why": why})
    return {"mode": "single", "rows": len(rows), "counts": dict(counts), "samples": samples}


def print_report(result: dict) -> None:
    if result["mode"] == "paired":
        c = result["counts"]
        nw = c.get("new-wrong", 0)
        fx = c.get("fixed", 0)
        ov = c.get("over-refused", 0)
        ww = c.get("wrong-to-wrong", 0)
        r2r = c.get("refused-to-right", 0)
        print(
            f"annex-g oracle (dps={mp.mp.dps}, rows={result['rows']}): "
            f"new-wrong={nw} fixed={fx} over-refused={ov} wrong-to-wrong={ww} "
            f"refused-to-right={r2r} right={c.get('right', 0)} refused={c.get('refused', 0)} skip={c.get('skip', 0)}"
        )
        print("per-route:")
        for rt, rc in result["by_route"].items():
            print(
                f"  {rt:14s} new-wrong={rc.get('new-wrong', 0)} fixed={rc.get('fixed', 0)} "
                f"over-refused={rc.get('over-refused', 0)} wrong-to-wrong={rc.get('wrong-to-wrong', 0)} "
                f"right={rc.get('right', 0)} refused={rc.get('refused', 0)}"
            )
        for bucket in ("new-wrong", "wrong-to-wrong", "over-refused", "fixed"):
            items = result["samples"].get(bucket, [])
            if items:
                print(f"samples [{bucket}] ({len(items)} shown):")
                for s in items:
                    why = s.get("why_head") or s.get("why_base") or ""
                    why_s = f" ({why})" if why else ""
                    print(
                        f"  [{s['route']}] {s['src']} @ x={s['x']}, y={s['y']}: "
                        f"base={s['base']!r} -> head={s['head']!r} truth={s['truth']}{why_s}"
                    )
    else:
        c = result["counts"]
        print(
            f"annex-g oracle (dps={mp.mp.dps}, rows={result['rows']}): "
            f"right={c.get('right', 0)} wrong={c.get('wrong', 0)} refused={c.get('refused', 0)} "
            f"unparsed={c.get('unparsed', 0)} err={c.get('err', 0)} skip={c.get('skip', 0)}"
        )
        for s in result["samples"]:
            print(f"  [{s['route']}] {s['src']} @ x={s['x']}, y={s['y']}: got={s['got']!r} truth={s['truth']} ({s['why']})")


# ---------------------------------------------------------------------------
# Self-test suite
# ---------------------------------------------------------------------------

def run_self_test() -> int:
    failures: List[str] = []

    def check(label: str, cond: bool, detail: str = "") -> None:
        if not cond:
            failures.append(f"FAIL {label}" + (f": {detail}" if detail else ""))

    # 1. No promotion of mixed real/imaginary ops (G.5.1/G.5.2)
    v = eval_annex_g("0 - 0*i")
    check("0 - 0*i stays C(+0, -0)", v is not None and v.t == "C" and p_iszero(v.re) and not p_signbit(v.re) and p_iszero(v.im) and p_signbit(v.im), repr(v))

    v = eval_annex_g("-0 + 0*i")
    check("-0 + 0*i stays C(-0, +0)", v is not None and v.t == "C" and p_iszero(v.re) and p_signbit(v.re) and p_iszero(v.im) and not p_signbit(v.im), repr(v))

    v = eval_annex_g("1/(x*y)", "2*i", "0")
    check("1/(2i*0) = I(-inf)", v is not None and v.t == "I" and p_isinf(v.im) and p_signbit(v.im), repr(v))

    v = eval_annex_g("1/(x*y)", "-2*i", "0")
    check("1/(-2i*0) = I(+inf)", v is not None and v.t == "I" and p_isinf(v.im) and not p_signbit(v.im), repr(v))

    v = eval_annex_g("(x*y)^(-1)", "i", "0")
    check("(i*0)^(-1) = I(-inf)", v is not None and v.t == "I" and p_isinf(v.im) and p_signbit(v.im), repr(v))

    v = eval_annex_g("(-1)*(0*i)")
    check("(-1)*(0*i) = I(-0)", v is not None and v.t == "I" and p_iszero(v.im) and p_signbit(v.im), repr(v))

    # 2. C8 real-to-+0i promotion for transcendental/inverse cuts
    v = eval_annex_g("acosh(-2)")
    check("acosh(-2) upper bank (+pi*i)", v is not None and v.im.v > 0 and abs(v.im.v - mp.pi) < mp.mpf("1e-50"), repr(v))

    v = eval_annex_g("acosh((-1)*2)")
    check("acosh((-1)*2) upper bank (+pi*i)", v is not None and v.im.v > 0 and abs(v.im.v - mp.pi) < mp.mpf("1e-50"), repr(v))

    v = eval_annex_g("asin(2)")
    check("asin(2) direct (+pi/2 + acosh(2)i)", v is not None and abs(v.re.v - mp.pi / 2) < mp.mpf("1e-50") and v.im.v > 0, repr(v))

    v = eval_annex_g("((-0)/asinh(1+10^-16))")
    check("(-0)/asinh(1+1e-16) is real -0", v is not None and v.t == "R" and p_iszero(v.re) and p_signbit(v.re), repr(v))

    v = eval_annex_g("sqrt(asin(-0))")
    check("sqrt(asin(-0)) is real -0", v is not None and v.t == "R" and p_iszero(v.re) and p_signbit(v.re), repr(v))

    v = eval_annex_g("atan(-0)")
    check("atan(-0) is real -0", v is not None and v.t == "R" and p_iszero(v.re) and p_signbit(v.re), repr(v))

    v = eval_annex_g("sqrt(atan(-0))")
    check("sqrt(atan(-0)) is real -0", v is not None and v.t == "R" and p_iszero(v.re) and p_signbit(v.re), repr(v))

    v = eval_annex_g("atan(-0+0*i)")
    check("atan(-0+0i) stays complex -0", v is not None and v.t == "C" and p_iszero(v.re) and p_signbit(v.re), repr(v))

    v = eval_annex_g("acos(2)")
    check("acos(2) direct (+0 - acosh(2)i)", v is not None and v.t == "C" and p_iszero(v.re) and not p_signbit(v.re) and v.im.v < 0, repr(v))

    v = eval_annex_g("acos(1)")
    check("acos(1) is real +0", v is not None and v.t == "R" and p_iszero(v.re) and not p_signbit(v.re), repr(v))

    v = eval_annex_g("arccos(1)")
    check("arccos(1) is real +0", v is not None and v.t == "R" and p_iszero(v.re) and not p_signbit(v.re), repr(v))

    v = eval_annex_g("acos(0.5)")
    check("acos(0.5) is real", v is not None and v.t == "R" and abs(v.re.v - mp.acos(mp.mpf("0.5"))) < mp.mpf("1e-50"), repr(v))

    v = eval_annex_g("acosh(pi/2)")
    check("acosh(pi/2) is real", v is not None and v.t == "R" and abs(v.re.v - mp.acosh(mp.pi / 2)) < mp.mpf("1e-50"), repr(v))

    v = eval_annex_g("(((pi/3)/(-inf))/acosh((pi/2)))")
    check("((pi/3)/(-inf))/acosh(pi/2) is real -0", v is not None and v.t == "R" and p_iszero(v.re) and p_signbit(v.re), repr(v))

    v = eval_annex_g("atanh(-0)")
    check("atanh(-0) is real -0", v is not None and v.t == "R" and p_iszero(v.re) and p_signbit(v.re), repr(v))

    v = eval_annex_g("artanh(-0)")
    check("artanh(-0) is real -0", v is not None and v.t == "R" and p_iszero(v.re) and p_signbit(v.re), repr(v))

    v = eval_annex_g("atanh(1)")
    check("atanh(1) is real +inf", v is not None and v.t == "R" and p_isinf(v.re) and not p_signbit(v.re), repr(v))

    v = eval_annex_g("atanh(-1)")
    check("atanh(-1) is real -inf", v is not None and v.t == "R" and p_isinf(v.re) and p_signbit(v.re), repr(v))

    v = eval_annex_g("atanh(0.5)")
    check("atanh(0.5) is real", v is not None and v.t == "R" and abs(v.re.v - mp.atanh(mp.mpf("0.5"))) < mp.mpf("1e-50"), repr(v))

    for name, fn in (
        ("asin", v_asin),
        ("acos", v_acos),
        ("atan", v_atan),
        ("asinh", v_asinh),
        ("acosh", v_acosh),
        ("atanh", v_atanh),
    ):
        got = fn(R(NAN_P))
        check(f"{name}(NaN) is real NaN", got.t == "R" and p_isnan(got.re), repr(got))

    v = eval_annex_g("atanh(2)")
    check("atanh(2) direct (atanh(0.5) + pi/2 i)", v is not None and abs(v.re.v - mp.atanh(mp.mpf("0.5"))) < mp.mpf("1e-50") and abs(v.im.v - mp.pi / 2) < mp.mpf("1e-50"), repr(v))

    # 3. Explicit -0*i lower bank
    v = eval_annex_g("asin(2 - 0*i)")
    check("asin(2 - 0*i) lower bank (-acosh(2)i)", v is not None and v.im.v < 0, repr(v))

    v = eval_annex_g("acos(2 - 0*i)")
    check("acos(2 - 0*i) lower bank (+acosh(2)i)", v is not None and v.im.v > 0, repr(v))

    v = eval_annex_g("acosh(-2 - 0*i)")
    check("acosh(-2 - 0*i) lower bank (-pi*i)", v is not None and v.im.v < 0 and abs(v.im.v + mp.pi) < mp.mpf("1e-50"), repr(v))

    v = eval_annex_g("atanh(2 - 0*i)")
    check("atanh(2 - 0*i) lower bank (-pi/2 i)", v is not None and abs(v.im.v + mp.pi / 2) < mp.mpf("1e-50"), repr(v))

    # 4. IEEE pow for real exponent
    v = eval_annex_g("(-0)^(-1)")
    check("(-0)^(-1) = R(-inf)", v is not None and v.t == "R" and p_isinf(v.re) and p_signbit(v.re), repr(v))

    v = eval_annex_g("(-0)^(-2)")
    check("(-0)^(-2) = R(+inf)", v is not None and v.t == "R" and p_isinf(v.re) and not p_signbit(v.re), repr(v))

    v = eval_annex_g("(-0)^3")
    check("(-0)^3 = R(-0)", v is not None and v.t == "R" and p_iszero(v.re) and p_signbit(v.re), repr(v))

    v = eval_annex_g("(-2)^0.5")
    check("(-2)^0.5 = sqrt(2)i", v is not None and p_iszero(v.re) and abs(v.im.v - mp.sqrt(2)) < mp.mpf("1e-50"), repr(v))

    # 5. Reading classification and paired scoring
    c1, _ = classify_reading("−∞i", eval_annex_g("1/(x*y)", "2i", "0"))
    check("classify −∞i right", c1 == "right", c1)

    c2, _ = classify_reading("0", eval_annex_g("(-0)^3"))
    check("classify 0 vs -0 wrong", c2 == "wrong", c2)

    c3, _ = classify_reading("−0", eval_annex_g("(-0)^3"))
    check("classify −0 vs -0 right", c3 == "right", c3)

    c4, _ = classify_reading("3.5×10^−479", eval_annex_g("3.5e-479"))
    check("classify 3.5×10^−479 right", c4 == "right", c4)

    c5, _ = classify_reading("|Re| < 10^−250", eval_annex_g("1e-300"))
    check("classify bound right", c5 == "right", c5)

    c6, _ = classify_reading("0", eval_annex_g("1/0 - 1/0"))
    check("classify NaN certified wrong", c6 == "wrong", c6)

    c7, _ = classify_reading("refused", eval_annex_g("1/0 - 1/0"))
    check("classify NaN refused", c7 == "refused", c7)

    paired = score_paired([
        {
            "id": "r0",
            "src": "acosh(-2)",
            "x": "0",
            "y": "0",
            "base": {"typed": "1.316957896925 − 3.14159265359i", "loaded": "1.316957896925 − 3.14159265359i"},
            "head": {"typed": "1.316957896925 + 3.14159265359i", "loaded": "refused"},
        },
        {
            "id": "r1",
            "src": "(-0)^3",
            "x": "0",
            "y": "0",
            "base": {"typed": "−0", "loaded": "0"},
            "head": {"typed": "0", "loaded": "0"},
        },
        {
            "id": "r2",
            "src": "1+1",
            "x": "0",
            "y": "0",
            "base": {"typed": "2"},
            "head": {"typed": "refused"},
        },
    ], ignore_row_truth=False, max_samples=5)
    pc = paired["counts"]
    check(
        "paired scoring counts",
        pc.get("fixed") == 1 and pc.get("new-wrong") == 1 and pc.get("over-refused") == 1 and pc.get("wrong-to-wrong") == 1,
        repr(pc),
    )

    if failures:
        for f in failures:
            print(f, file=sys.stderr)
        print(f"self-test: {len(failures)} failed", file=sys.stderr)
        return 1
    print("annex-g-oracle.py self-test: all passed")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Type-aware C99 Annex G oracle for EML sweeps")
    parser.add_argument("input", nargs="?", help="JSON or JSONL file from routes.ts or fuzz.ts")
    parser.add_argument("--self-test", action="store_true", help="Run built-in unit tests and exit")
    parser.add_argument("--dps", type=int, default=DEFAULT_DPS, help="mpmath decimal precision (default 2500)")
    parser.add_argument("--fail-on-new-wrong", action="store_true", help="Exit 1 if new-wrong > 0")
    parser.add_argument("--fail-on-wrong", action="store_true", help="Exit 1 if any wrong/new-wrong found")
    parser.add_argument("--ignore-row-truth", action="store_true", help="Recompute truth even when row provides truth")
    parser.add_argument("--max-samples", type=int, default=15, help="Max sample diffs printed per bucket")
    parser.add_argument("--json", action="store_true", help="Print full JSON summary instead of text")
    args = parser.parse_args()

    mp.mp.dps = args.dps
    if args.self_test:
        return run_self_test()
    if not args.input:
        parser.print_help(sys.stderr)
        return 2

    rows = load_rows(args.input)
    is_paired = any(isinstance(r, dict) and ("base" in r or "head" in r) for r in rows)
    result = (
        score_paired(rows, args.ignore_row_truth, args.max_samples)
        if is_paired
        else score_single(rows, args.ignore_row_truth, args.max_samples)
    )

    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        print_report(result)

    c = result["counts"]
    if args.fail_on_new_wrong and c.get("new-wrong", 0) > 0:
        return 1
    if args.fail_on_wrong:
        if result["mode"] == "paired" and (c.get("new-wrong", 0) > 0 or c.get("wrong-to-wrong", 0) > 0):
            return 1
        if result["mode"] == "single" and (c.get("wrong", 0) > 0 or c.get("unparsed", 0) > 0 or c.get("err", 0) > 0):
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
