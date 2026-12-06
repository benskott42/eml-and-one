#!/usr/bin/env python3
"""Near-branch-cut test vectors for the eml-and-one ball-engine calculator (read-only on the repo).

Every expression string is in the syntax lib/eml/parse.ts accepts (ln/log, asin/acos/atan/asinh/acosh/atanh,
sqrt, pow/^, hypot, binary log(base,value), i, pi, exp, sin, 10^(-300)).
Expected values are computed by evaluating the *expression string itself* with mpmath at dps=3000,
then re-checked at dps=4000, against an independent closed-form limit table, and against a direct
mpc(a, +-eps) construction (no cancellation), and against a moderate perturbation (1e-30).

Usage: python3 near_cut_vectors.py [--md OUT.md] [--json OUT.json]
"""
import json, re, sys, argparse
import mpmath as mp
from mpmath import mpf, mpc
mp.mp.dps = 3000   # before any constant below is built (10^300 etc. must be exact at 3000 digits)

DM = "((pi-exp(-2000))-pi)"   # = -exp(-2000), tiny NEGATIVE
DP = "((pi+exp(-2000))-pi)"   # = +exp(-2000), tiny POSITIVE
D0 = "(pi-pi)"                # exact 0
WRAPS = [("plain", "{f}"), ("+1", "{f}+1"), ("*1", "{f}*1"), ("-1", "{f}-1"),
         ("(+sin(10^(-300)))*1", "({f}+sin(10^(-300)))*1")]
WRAPF = {  # python-side image of each wrapper, for the closed-form check
    "plain": lambda v: v, "+1": lambda v: v + 1, "*1": lambda v: v * 1, "-1": lambda v: v - 1,
    "(+sin(10^(-300)))*1": lambda v: (v + mp.sin(mpf(10) ** -300)) * 1,
}

# ---------------------------------------------------------------- evaluator for the engine's expression syntax
TOK = re.compile(r"\s*(?:(\d+\.?\d*(?:[eE][+-]?\d+)?)|([A-Za-z]+)|(\*\*|[-+*/^(),]))")

def make_env():
    I = mpc(0, 1)
    def hyp(a, b): return mp.sqrt(a * a + b * b)
    def logb(b, v): return mp.log(v) / mp.log(b)       # library: cdiv(Log(value), Log(base))
    return dict(I=I, PI=mp.pi, E=mp.e, N=lambda s: mpf(s), exp=mp.exp, ln=mp.log, log=None, sqrt=mp.sqrt,
                asin=mp.asin, acos=mp.acos, atan=mp.atan, asinh=mp.asinh, acosh=mp.acosh, atanh=mp.atanh,
                sin=mp.sin, arcsin=mp.asin, arccos=mp.acos, arctan=mp.atan, arsinh=mp.asinh, arcosh=mp.acosh, artanh=mp.atanh, hypot=hyp, logb=logb, pow=lambda a, b: a ** b)

def translate(src):
    out, pos = [], 0
    toks = []
    s = src.strip().replace("√", "sqrt")
    while pos < len(s):
        m = TOK.match(s, pos)
        if not m: raise ValueError(f"cannot tokenize {src!r} at {pos}")
        pos = m.end(); toks.append(m)
    for k, m in enumerate(toks):
        num, ident, op = m.groups()
        if num: out.append(f"N('{num}')")
        elif ident:
            nxt = toks[k + 1].group(3) if k + 1 < len(toks) else None
            if ident == "i": out.append("I")
            elif ident == "pi": out.append("PI")
            elif ident == "e": out.append("E")
            elif ident == "log" and nxt == "(":
                # unary log == ln, binary log(b,x): decide by comma at depth 1
                depth, j, comma = 0, k + 1, False
                while j < len(toks):
                    t = toks[j].group(3)
                    if t == "(": depth += 1
                    elif t == ")":
                        depth -= 1
                        if depth == 0: break
                    elif t == "," and depth == 1: comma = True
                    j += 1
                out.append("logb" if comma else "ln")
            else: out.append(ident)
        elif op == "^": out.append("**")
        else: out.append(op)
    return " ".join(out)

def evaluate(src, dps):
    with mp.workdps(dps):
        return eval(translate(src), {"__builtins__": {}}, make_env())

# ---------------------------------------------------------------- closed-form one-sided limits (independent of mpmath's branch code)
def cl_ln(a, s):   return mp.log(-a) + s * mp.j * mp.pi                       # a<0
def cl_sqrt(a, s): return s * mp.j * mp.sqrt(-a)                              # a<0
def cl_pow(p):     return lambda a, s: mp.exp(p * (mp.log(-a) + s * mp.j * mp.pi))
def cl_asin(a, s):  return (mp.pi / 2 + s * mp.j * mp.acosh(a)) if a > 1 else (-mp.pi / 2 + s * mp.j * mp.acosh(-a))
def cl_acos(a, s):  return mp.pi / 2 - cl_asin(a, s)
def cl_atanh(a, s): return mp.log(abs((a + 1) / (a - 1))) / 2 + s * mp.j * mp.pi / 2
def cl_acosh(a, s): return (mp.acosh(-a) + s * mp.j * mp.pi) if a < -1 else s * mp.j * mp.acos(a)   # a<1
# imaginary-axis cuts: s is the sign of the REAL part, b the imaginary coordinate
def cl_atan(b, s):  return s * mp.pi / 2 + mp.j * mp.log(abs((b + 1) / (b - 1))) / 2
def cl_asinh(b, s): return s * mp.acosh(abs(b)) + mp.j * mp.sign(b) * mp.pi / 2

def lim_logb(base_a, val_a, sb, sv):   # log(b,v) with b=base_a+i sb 0, v=val_a+i sv 0, both negative reals (or positive)
    def L(a, s): return (mp.log(-a) + s * mp.j * mp.pi) if a < 0 else mp.log(a)
    return L(val_a, sv) / L(base_a, sb)

# ---------------------------------------------------------------- families
# axis 'im': perturb Im of the argument:   f(a + i*D)        (cuts on the real axis)
# axis 're': perturb Re of the argument:   f(D + i*b)        (cuts on the imaginary axis |b|>1)
F = []
def fam(name, call, axis, cl, pts, why_up, why_dn, note=""):
    F.append(dict(name=name, call=call, axis=axis, cl=cl, pts=pts, why_up=why_up, why_dn=why_dn, note=note))

# pt = (label, a_str, a_value, wraps(list of wrap labels), do_exact)
ALLW = [w[0] for w in WRAPS]
def P(label, a, val, wraps=("plain",), exact=False): return (label, a, mpf(val), list(wraps), exact)

fam("ln", lambda x: f"ln({x})", "im", cl_ln,
    [P("a=-4 interior", "-4", -4, ALLW, True), P("a=-0.25 (|a|<1)", "-0.25", "-0.25"),
     P("a=-10^300 large", "-10^300", -mpf(10) ** 300, ["plain", "(+sin(10^(-300)))*1"], True),
     P("a=-10^(-300) tiny", "-10^(-300)", -mpf(10) ** -300)],
    "Im arg=+eps>0: above the cut, ln -> ln|a|+i*pi", "Im arg=-eps<0: below the cut, ln -> ln|a|-i*pi")
fam("log (unary alias of ln)", lambda x: f"log({x})", "im", cl_ln,
    [P("a=-4", "-4", -4, ["plain", "+1"], True)],
    "alias of ln: above the cut -> +i*pi", "alias of ln: below the cut -> -i*pi")
fam("sqrt", lambda x: f"sqrt({x})", "im", cl_sqrt,
    [P("a=-4 interior", "-4", -4, ALLW, True), P("a=-0.25 (|a|<1)", "-0.25", "-0.25"),
     P("a=-10^300 large", "-10^300", -mpf(10) ** 300, ["plain", "(+sin(10^(-300)))*1"], True),
     P("a=-10^(-300) tiny", "-10^(-300)", -mpf(10) ** -300)],
    "above the negative axis sqrt = +i*sqrt|a| (Re>=0, Im>0)", "below the negative axis sqrt = -i*sqrt|a|")
fam("sqrt (prefix √ form)", lambda x: f"√({x})", "im", cl_sqrt,
    [P("a=-4", "-4", -4)], "same as sqrt: +i*2", "same as sqrt: -i*2")
for pname, pstr, pval, pts in [
    ("1/2", "(1/2)", mpf(1) / 2, [P("a=-4 interior", "-4", -4, ALLW, True), P("a=-0.25", "-0.25", "-0.25"),
                                P("a=-10^300 large", "-10^300", -mpf(10) ** 300, ["plain", "(+sin(10^(-300)))*1"], True),
                                P("a=-10^(-300) tiny", "-10^(-300)", -mpf(10) ** -300)]),
    ("0.5 (decimal literal)", "0.5", mpf("0.5"), [P("a=-4", "-4", -4)]),
    ("1/3", "(1/3)", mpf(1) / 3, [P("a=-8", "-8", -8, ["plain", "*1", "(+sin(10^(-300)))*1"], True), P("a=-2", "-2", -2)]),
    ("2/3", "(2/3)", mpf(2) / 3, [P("a=-8", "-8", -8, ["plain", "+1"], True)]),
    ("-1/2", "(-1/2)", mpf(-1) / 2, [P("a=-4", "-4", -4, ["plain", "+1"], True)]),
    ("101/2 (large odd/2)", "(101/2)", mpf(101) / 2, [P("a=-4", "-4", -4, ["plain", "*1"], True)]),
    ("1+i (complex exponent)", "(1+i)", mpc(1, 1), [P("a=-2", "-2", -2, ["plain", "+1"], True)]),
]:
    fam(f"pow ^({pname})", (lambda ps: lambda x: f"({x})^{ps}")(pstr), "im", cl_pow(pval), pts,
        "base above the negative axis: Arg=+pi, a^p = exp(p(ln|a|+i*pi))",
        "base below the negative axis: Arg=-pi, a^p = exp(p(ln|a|-i*pi))")
fam("pow(x,y) function form", lambda x: f"pow({x},1/2)", "im", cl_pow(mpf(1) / 2),
    [P("a=-4", "-4", -4, ["plain"], True)], "same as ^: +2i", "same as ^: -2i")
fam("pow x**y spelling", lambda x: f"({x})**(1/2)", "im", cl_pow(mpf(1) / 2),
    [P("a=-4", "-4", -4)], "same as ^: +2i", "same as ^: -2i")
for ex, val in [("3", 3), ("(-2)", -2), ("(4/2)", 2)]:
    fam(f"pow ^{ex} CONTROL (integer exponent, no jump)", (lambda e: lambda x: f"({x})^{e}")(ex), "im",
        (lambda v: lambda a, s: a ** v)(val), [P("a=-2", "-2", -2, ["plain", "+1"], True)],
        "integer power: continuous across the axis, value real up to O(eps)", "integer power: continuous, real up to O(eps)",
        note="control: no side-dependence; a certified value off the real axis by more than O(eps) is wrong")
fam("asin", lambda x: f"asin({x})", "im", cl_asin,
    [P("a=2 (x>1)", "2", 2, ALLW, True), P("a=-2 (x<-1)", "-2", -2, ["plain", "*1", "(+sin(10^(-300)))*1"], True),
     P("a=10^300 large", "10^300", mpf(10) ** 300, ["plain", "(+sin(10^(-300)))*1"], True),
     P("a=-10^300 large", "-10^300", -mpf(10) ** 300)],
    "above the cut: asin(x+i0)=+-pi/2 + i*acosh|x| (Im>0 on both cuts)", "below the cut: Im<0 on both cuts")
fam("arcsin (long name)", lambda x: f"arcsin({x})", "im", cl_asin, [P("a=2", "2", 2)],
    "alias of asin", "alias of asin")
fam("acos", lambda x: f"acos({x})", "im", cl_acos,
    [P("a=2 (x>1)", "2", 2, ALLW, True), P("a=-2 (x<-1)", "-2", -2, ["plain", "*1", "(+sin(10^(-300)))*1"], True),
     P("a=10^300 large", "10^300", mpf(10) ** 300, ["plain", "(+sin(10^(-300)))*1"], True),
     P("a=-10^300 large", "-10^300", -mpf(10) ** 300)],
    "acos=pi/2-asin: above the cut Im<0 (opposite sign to asin)", "below the cut Im>0")
fam("atan (cuts on imaginary axis)", lambda x: f"atan({x})", "re", cl_atan,
    [P("b=2 (b>1)", "2", 2, ALLW, True), P("b=-2 (b<-1)", "(-2)", -2, ["plain", "*1", "(+sin(10^(-300)))*1"], True),
     P("b=10^300 large", "10^300", mpf(10) ** 300, ["plain", "(+sin(10^(-300)))*1"], True),
     P("b=-10^300 large", "(-10^300)", -mpf(10) ** 300)],
    "Re arg=+eps>0: right of the cut, Re atan -> +pi/2 on both cuts", "Re arg=-eps<0: left of the cut, Re atan -> -pi/2")
fam("asinh (cuts on imaginary axis)", lambda x: f"asinh({x})", "re", cl_asinh,
    [P("b=2 (b>1)", "2", 2, ALLW, True), P("b=-2 (b<-1)", "(-2)", -2, ["plain", "*1", "(+sin(10^(-300)))*1"], True),
     P("b=10^300 large", "10^300", mpf(10) ** 300, ["plain", "(+sin(10^(-300)))*1"], True),
     P("b=-10^300 large", "(-10^300)", -mpf(10) ** 300)],
    "Re arg=+eps>0: right of the cut, Re asinh -> +acosh|b| (Im=+-pi/2 by sign b)", "Re arg=-eps<0: left of the cut, Re asinh -> -acosh|b|")
fam("acosh (cut = whole real axis left of 1)", lambda x: f"acosh({x})", "im", cl_acosh,
    [P("a=-2 (x<-1)", "-2", -2, ALLW, True), P("a=0.5 (-1<x<1)", "0.5", "0.5", ALLW, True),
     P("a=0 (centre of (-1,1))", "0", 0, ["plain", "+1"], True),
     P("a=-10^300 large", "-10^300", -mpf(10) ** 300, ["plain", "(+sin(10^(-300)))*1"], True)],
    "above the cut: Im>0 (x<-1: +pi; |x|<1: +i*acos x)", "below the cut: Im<0 (x<-1: -pi; |x|<1: -i*acos x)")
fam("atanh", lambda x: f"atanh({x})", "im", cl_atanh,
    [P("a=2 (x>1)", "2", 2, ALLW, True), P("a=-2 (x<-1)", "-2", -2, ["plain", "*1", "(+sin(10^(-300)))*1"], True),
     P("a=10^300 large", "10^300", mpf(10) ** 300, ["plain", "(+sin(10^(-300)))*1"], True),
     P("a=-10^300 large", "-10^300", -mpf(10) ** 300)],
    "above the cut: Im(atanh)=+pi/2 on both cuts", "below the cut: Im(atanh)=-pi/2 on both cuts")
fam("arcosh (long name)", lambda x: f"arcosh({x})", "im", cl_acosh, [P("a=-2", "-2", -2)], "alias of acosh", "alias of acosh")
fam("artanh (long name)", lambda x: f"artanh({x})", "im", cl_atanh, [P("a=2", "2", 2)], "alias of atanh", "alias of atanh")

# ---- hypot (engine-defined: principal sqrt(x^2+y^2); cut where x^2+y^2 is a negative real) and binary log
HYP = []
def hyp_rows():
    rows = []
    for lab, xs, mk, W in [("x=3i+d, y=1: x^2+y^2=-8+6i*d", "3*i", lambda d: (mpc(0, 3) + d, mpf(1)), -8),
                           ("x=10^150 i+d, y=1: sum=-10^300+1+2*10^150 i*d", "10^150*i", lambda d: (mpc(0, mpf(10) ** 150) + d, mpf(1)), None)]:
        for sgn, D, why in [(+1, DP, "d=+eps: x^2+y^2 gets Im=+tiny, above the negative axis, sqrt -> +i*sqrt|W|"),
                            (-1, DM, "d=-eps: below the negative axis, sqrt -> -i*sqrt|W|")]:
            for wl, wt in WRAPS if lab.startswith("x=3") else [WRAPS[0], WRAPS[4]]:
                rows.append(dict(fn="hypot (complex args: principal sqrt(x^2+y^2))", pt=lab, side=sgn, wrap=wl,
                                 src=wt.format(f=f"hypot({D}+{xs},1)"), why=why,
                                 limit=lambda s=sgn, w=W: s * mp.j * (mp.sqrt(8) if w == -8 else mp.sqrt(mpf(10) ** 300 - 1))))
    return rows

def logb_rows():
    rows = []
    cases = [("log(2, v), v=-4+i*d", "log(2,{v})", None, (-4,), lambda a, sv, sb: lim_logb(mpf(2), mpf(-4), 1, sv), "Im v=+-eps: value ln(v)/ln2 = 2 +- i*pi/ln2", "v"),
             ("log(b, 2), b=-4+i*d", "log({v},2)", None, (-4,), lambda a, sv, sb: lim_logb(mpf(-4), mpf(2), sv, 1), "Im b=+-eps: value ln2/(ln4 +- i*pi)", "b"),
             ("log(10, v), v=-10^300+i*d", "log(10,{v})", None, (-10**300,), lambda a, sv, sb: lim_logb(mpf(10), -mpf(10) ** 300, 1, sv), "large |v|, same Arg=+-pi", "v"),
             ("log(e, v), v=-4+i*d", "log(e,{v})", None, (-4,), lambda a, sv, sb: lim_logb(mp.e, mpf(-4), 1, sv), "base e: equals ln(v)", "v")]
    for lab, tpl, _, _, lim, why, which in cases:
        a = "-4" if "10^300" not in lab else "-10^300"
        for sgn, D in [(+1, DP), (-1, DM)]:
            for wl, wt in [WRAPS[0], WRAPS[1], WRAPS[4]] if lab.startswith("log(2") else [WRAPS[0]]:
                v = f"{a}+i*{D}" if tpl.count("{v}") else None
                src = wt.format(f=tpl.format(v=v))
                rows.append(dict(fn="log(base,value) binary", pt=lab, side=sgn, wrap=wl, src=src,
                                 why=f"{'+' if sgn>0 else '-'}eps on the Im of the {'value' if which=='v' else 'base'} -> Arg {'+' if sgn>0 else '-'}pi; {why}",
                                 limit=(lambda a_=None, s=sgn, l=lim: l(a_, s, s))))
    # both on cut, opposite sides
    rows.append(dict(fn="log(base,value) binary", pt="log(b,v) b above, v below", side=0, wrap="plain",
                     src=f"log(-4+i*{DP},-4+i*{DM})", why="b=-4+i*eps (Arg +pi), v=-4-i*eps (Arg -pi): (ln4-i*pi)/(ln4+i*pi), modulus 1, Im<0",
                     limit=lambda: (mp.log(4) - mp.j * mp.pi) / (mp.log(4) + mp.j * mp.pi)))
    rows.append(dict(fn="log(base,value) binary", pt="log(b,v) b below, v above", side=0, wrap="plain",
                     src=f"log(-4+i*{DM},-4+i*{DP})", why="b below (Arg -pi), v above (+pi): (ln4+i*pi)/(ln4-i*pi), modulus 1, Im>0",
                     limit=lambda: (mp.log(4) + mp.j * mp.pi) / (mp.log(4) - mp.j * mp.pi)))
    return rows

# ---------------------------------------------------------------- row construction
def arg_str(fm, a, D):
    return f"{a}+i*{D}" if fm["axis"] == "im" else f"{D}+i*{a}"

def fmt(x, nd=12):
    if x == 0: return "0"
    return mp.nstr(x, nd, strip_zeros=False) if abs(x) >= mpf(10) ** -100 else mp.nstr(x, nd) + " (<1e-100)"

def sidename(fm, s):
    return {"im": {1: "above (Im arg=+eps)", -1: "below (Im arg=-eps)", 0: "on the cut"}, "re": {1: "right (Re arg=+eps)", -1: "left (Re arg=-eps)", 0: "on the cut"}}[fm["axis"]][s]

def build_rows():
    rows = []
    for fm in F:
        for (lab, a, aval, wraps, exact) in fm["pts"]:
            for sgn, D in [(+1, DP), (-1, DM)] + ([(0, D0)] if exact else []):
                for wl, wt in WRAPS:
                    if wl not in wraps: continue
                    if sgn == 0 and wl != "plain": continue
                    src = wt.format(f=fm["call"](arg_str(fm, a, D)))
                    why = fm["why_up"] if sgn > 0 else fm["why_dn"] if sgn < 0 else "exact zero perturbation: ON the cut, value is a convention (DLMF: two-valued on the cut)"
                    rows.append(dict(fn=fm["name"], pt=lab, side=sgn, wrap=wl, src=src, why=why, axis=fm["axis"],
                                     a=aval, cl=fm["cl"], note=fm["note"]))
    for r in hyp_rows() + logb_rows():
        r["axis"] = "x"; rows.append(r)
    for k, r in enumerate(rows): r["id"] = f"nc{k:03d}"
    return rows

def limit_of(r):
    """closed-form one-sided limit of the PLAIN function, wrapped"""
    if "cl" in r:
        return WRAPF[r["wrap"]](mpmathify(r["cl"](r["a"], r["side"])))
    lim = r["limit"]
    try: v = lim()
    except TypeError: v = lim()
    return WRAPF[r["wrap"]](mpmathify(v))

def mpmathify(v): return mpc(v) if not isinstance(v, mpc) else v

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--md", default="/workspace/eml-and-one-cuts/near-cut-vectors.md")
    ap.add_argument("--json", default="/workspace/eml-and-one-cuts/near-cut-vectors.json")
    args = ap.parse_args()
    mp.mp.dps = 3000
    # sanity: tiny parts have the signs we claim
    eps = mp.exp(-2000)
    dm, dp, d0 = evaluate(DM, 3000), evaluate(DP, 3000), evaluate(D0, 3000)
    assert dm < 0 and dp > 0 and d0 == 0 and abs(dm + eps) < mpf(10) ** -2900 and abs(dp - eps) < mpf(10) ** -2900
    rows = build_rows()
    problems = []
    for r in rows:
        v3 = mpmathify(evaluate(r["src"], 3000))
        with mp.workdps(4000): v4 = mpmathify(evaluate(r["src"], 4000))
        r["re"], r["im"] = fmt(v3.real), fmt(v3.imag)
        with mp.workdps(4000):
            same = all(mp.nstr(x, 12) == mp.nstr(y, 12) for x, y in [(v3.real, v4.real), (v3.imag, v4.imag)])
        if not same: problems.append((r["id"], "3000 vs 4000 digits disagree", r["src"]))
        r["v"] = v3
        # closed form (skip exact rows: limit is two-sided there)
        if r["side"] != 0 or r["axis"] == "x" and r["side"] == 0:
            try:
                lv = limit_of(r)
                tol = mpf(10) ** -700 * (1 + abs(lv)) if abs(r.get("a", 1)) > mpf(10) ** -100 else mpf(10) ** -500   # O(eps/|a|) correction for the tiny-|a| points
                if abs(v3 - lv) > tol: problems.append((r["id"], f"closed form {mp.nstr(lv,12)} != mpmath {mp.nstr(v3,12)}", r["src"]))
            except Exception as ex:
                problems.append((r["id"], f"closed-form error {ex}", r["src"]))
        # direct construction, no cancellation, and a moderate perturbation
        if r["axis"] in ("im", "re") and r["side"] != 0:
            fmx = next(f for f in F if f["name"] == r["fn"])
            for e_, tag in [(eps, "direct eps"), (mpf(10) ** -30, "1e-30")]:
                a = r["a"]
                z = mpc(a, r["side"] * e_) if r["axis"] == "im" else mpc(r["side"] * e_, a)
                direct = direct_eval(r, z)
                if tag == "direct eps":
                    ok = all(mp.nstr(x, 12) == mp.nstr(y, 12) for x, y in [(v3.real, direct.real), (v3.imag, direct.imag)])
                else:
                    ok = True if ("control" in r["note"] or abs(a) < mpf(10) ** -100) else abs(v3 - direct) < mpf(10) ** -25 * (1 + abs(direct))
                if not ok: problems.append((r["id"], f"{tag} cross-check differs: {mp.nstr(direct,12)} vs {mp.nstr(v3,12)}", r["src"]))
    # exact rows: which side does the convention pick?
    for r in rows:
        if r["side"] == 0 and r["axis"] in ("im", "re"):
            up, dn = r["cl"](r["a"], 1), r["cl"](r["a"], -1)
            up, dn = WRAPF[r["wrap"]](mpmathify(up)), WRAPF[r["wrap"]](mpmathify(dn))
            tol = mpf(10) ** -100
            eqU, eqD = abs(r["v"] - up) < tol, abs(r["v"] - dn) < tol
            r["conv"] = "no jump (both sides agree)" if eqU and eqD else "UPPER/RIGHT limit" if eqU else "LOWER/LEFT limit" if eqD else "NEITHER limit (!)"
            if r["conv"].startswith("NEITHER"): problems.append((r["id"], "exact-on-cut value equals neither limit", r["src"]))
            r["other"] = fmt(dn.real) + " + " + fmt(dn.imag) + "i" if eqU and not eqD else fmt(up.real) + " + " + fmt(up.imag) + "i" if eqD and not eqU else ""
    write_json(rows, args.json)
    write_md(rows, problems, args.md)
    print(f"{len(rows)} rows, {len(problems)} problems")
    for p in problems: print("PROBLEM", p)
    return 0 if not problems else 1

def direct_eval(r, z):
    """evaluate the row's function (with its wrapper) on z built directly, no exp(-2000) cancellation"""
    D = DP if r["side"] > 0 else DM
    fmx = next(f for f in F if f["name"] == r["fn"])
    a_str = next(p[1] for p in fmx["pts"] if p[0] == r["pt"])
    arg = arg_str(fmx, a_str, D)
    assert arg in r["src"], (arg, r["src"])
    env = make_env(); env["z"] = z
    with mp.workdps(3000):
        return mpmathify(eval(translate(r["src"].replace(arg, "z")), {"__builtins__": {}}, env))

# ---------------------------------------------------------------- output
def write_json(rows, path):
    out = [dict(id=r["id"], src=r["src"], fn=r["fn"], point=r["pt"], wrap=r["wrap"], side=r["side"], re=r["re"], im=r["im"],
                convention=r.get("conv")) for r in rows]
    json.dump(out, open(path, "w"), indent=1)

def side_text(r):
    if r["axis"] == "x": return {1: "above", -1: "below", 0: "mixed"}[r["side"]]
    if r["side"] == 0: return "ON cut: " + r.get("conv", "")
    fm = next(f for f in F if f["name"] == r["fn"])
    return sidename(fm, r["side"])

def load_status():
    import os
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "near-cut-runs", "engine_status.json")
    return json.load(open(p)) if os.path.exists(p) else None

def write_md(rows, problems, path):
    ST = load_status()
    L = []
    A = L.append
    A("# Near-cut test vectors for eml-and-one (ball engine)\n")
    A("Generated by `near_cut_vectors.py` (this directory). Read-only on the repo: library.ts / parse.ts / complex.ts read from `origin/main` @ 6b8f131 via `git show`.\n")
    A("**Perturbation spellings** (all evaluated at mp.dps=3000, recomputed at 4000):\n")
    A(f"- `D-` = `{DM}` = −e^(−2000) ≈ −1.0e−869 (tiny negative; checked `< 0`)")
    A(f"- `D+` = `{DP}` = +e^(−2000) ≈ +1.0e−869 (tiny positive; checked `> 0`)")
    A(f"- `D0` = `{D0}` = exactly 0 (on the cut)\n")
    A("Real-axis cuts (ln, sqrt, pow, asin, acos, acosh, atanh, hypot, log): `f(a+i*D±)`. Imaginary-axis cuts (atan, asinh): `f(D±+i*b)` — perturbation is in the REAL part.\n")
    A("Expected values are the mpmath evaluation of the expression string itself (principal branches). Components with |x|<1e-100 print with `(<1e-100)`. Most are O(e^−2000)≈1e−869 leftovers whose sign is real (they come from the perturbation) but may legitimately be displayed as 0; a few are 1e−300 from the `sin(10^(-300))` wrapper or from 1/a at a=10^300.\n")
    A("## Checks run on every row\n")
    A("1. mpmath @3000 digits vs @4000 digits: same 12 digits for Re and Im (tiny parts included).")
    A("2. Independent closed-form one-sided limit table (ln|a|±iπ, π/2±i·acosh, ±π/2, … derived by hand from the DLMF logarithmic forms, not from mpmath's branch code): agrees to 700 digits.")
    A("3. Same function on a directly built `mpc(a, ±e^−2000)` (no cancellation) agrees to 12 digits; and on a 1e−30 perturbation agrees to 25 digits (continuity, control rows excepted).")
    A("4. Exact-on-cut (`D0`) rows: mpmath's value equals exactly one of the two one-sided limits (or both, for controls); which one is recorded in the *side* column.\n")
    A(f"**Problems found by the checks: {len(problems)}**\n" + "".join(f"- {p}\n" for p in problems))
    A(NONOBVIOUS_TEXT(rows, ST))
    A("## Conventions (mpmath vs library.ts vs DLMF vs C99)\n")
    A(CONVENTIONS_TEXT())
    cur = None
    A("\n## Reproduce\n")
    A("`python3 near_cut_vectors.py` regenerates this file and `near-cut-vectors.json` (id, src, expected Re/Im strings). Engine pass: `git archive <sha> | tar -x -C <dir>`, symlink node_modules, then `tsx ac5-conformance/driver.mts <dir> near-cut-runs/cases.json out.jsonl K N` and `python3 near-cut-runs/compare_engine.py` (writes `engine_status.json`, which this script reads for the main/#195 columns).\n")
    A("## Rows\n")
    A("`side`: which side of the cut the argument is on; for ±-wrapped rows the wrapper is `plain`, `+1`, `*1`, `-1`, `(+sin(10^(-300)))*1`. Expected value is `Re + Im i`.\n")
    for r in rows:
        if r["fn"] != cur:
            cur = r["fn"]
            A(f"\n### {cur}\n")
            A("| id | expression | expected (12 digits) | side | sign reasoning |" + (" main | #195 |" if ST else ""))
            A("|---|---|---|---|---|" + ("---|---|" if ST else ""))
        exp_ = f"{r['re']} {'+' if not r['im'].startswith('-') else '−'} {r['im'].lstrip('-')}i" if True else ""
        why = r["why"]
        if r["side"] == 0:
            why += "; REFUSE ACCEPTABLE. If certified it must equal this value" + (f" (other-side limit {r['other']} is WRONG under the library convention)" if r.get("other") else "")
        elif r.get("note"): why += "; " + r["note"]
        if r["wrap"] != "plain": why += f" [wrapper {r['wrap']}]"
        A(f"| {r['id']} | `{r['src']}` | {exp_} | {side_text(r)} | {why} |" + (f" {ST['main'][r['id']]} | {ST['p195'][r['id']]} |" if ST else ""))
    open(path, "w").write("\n".join(L) + "\n")


def _find(rows, src):
    for r in rows:
        if r["src"] == src: return r
    raise KeyError(src)

def _row(rows, src, comment):
    r = _find(rows, src)
    im = r["im"]; sgn = "−" if im.startswith("-") else "+"
    return f"- **{r['id']}** `{src}` → {r['re']} {sgn} {im.lstrip('-')}i — {comment}"

def NONOBVIOUS_TEXT(rows, ST):
    f = lambda a, D: f"{a}+i*{D}"
    g = lambda fn, a, D: f"{fn}({a}+i*{D})"
    h = lambda fn, D, b: f"{fn}({D}+i*{b})"
    out = ["## Non-obvious rows (where naive intuition or the IEEE signed-zero convention gives another sign)\n"]
    L = [
     _row(rows, g("atanh", "2", DP) + "+1", "chief-of-staff bug #2. Im is **+**π/2 above the cut (limit of ½(ln(1+z)−ln(1−z)): ln(1−z)=ln(−1−iε)=−iπ). Engine @main and @#195 print −π/2."),
     _row(rows, g("atanh", "2", D0), "on the cut mpmath AND library.ts give **−**iπ/2 (the limit from BELOW), not the +iπ/2 that C99 `catanh(2+0i)` gives and that ½·ln((1+z)/(1−z)) gives. See Conventions."),
     _row(rows, g("atanh", "-2", DP), "x<−1: Im is again +π/2 for +ε (same sign as ε on BOTH cuts), but Re = −0.549 (atanh is odd); exact-cut value for x=−2 is the UPPER limit (+π/2), x=2 is the LOWER limit (−π/2)."),
     _row(rows, g("asin", "2", DP), "x>1, +ε: Im>0, but the exact-cut value asin(2) = π/2 − 1.317i (mpmath, library) is the limit from BELOW. +0⇒upper is wrong for x>1."),
     _row(rows, g("asin", "-2", DP), "x<−1 is the mirror: exact-cut value −π/2 + 1.317i is the UPPER limit, so the exact value agrees with the +ε side here but not for x>1."),
     _row(rows, g("acos", "2", DP), "acos = π/2 − asin: +ε gives Im<0 (opposite to asin); exact acos(2) = +1.317i (Re exactly 0, Im>0) is the BELOW limit. Re is ~0 (O(ε)), not π/2."),
     _row(rows, g("acos", "-2", DM), "x<−1, −ε: Re = π, Im = +1.317."),
     _row(rows, g("acosh", "0.5", DP), "|x|<1 is a cut too (cut = whole real axis left of 1): pure imaginary +i·acos(0.5)=+1.047i, Re≈0 — not a real number although acosh(0.5) 'looks' defined."),
     _row(rows, g("acosh", "0", DM), "centre of the inner cut: −iπ/2 for −ε (+iπ/2 for +ε and on the cut)."),
     _row(rows, g("acosh", "-2", DM), "x<−1: Re = +1.317 (positive), Im = −π for −ε, +π for +ε and on the cut."),
     _row(rows, h("atan", DP, "2"), "cuts are on the imaginary axis: perturb Re. +ε ⇒ Re = +π/2; Im = ½ln3 = 0.549."),
     _row(rows, h("atan", DP, "(-2)"), "b<−1, +ε: Re = **+**π/2 (sign of ε) with Im = −0.549; but the exact-cut value atan(−2i) = −π/2 − 0.549i is the LEFT limit, opposite to +ε."),
     _row(rows, h("asinh", DP, "2"), "Re = +acosh 2 = +1.317 (sign of ε), Im = +π/2 (sign of b, not of ε)."),
     _row(rows, h("asinh", DM, "(-2)"), "b<−1, −ε: Re = −1.317, Im = −π/2; on the exact cut asinh(−2i) = −1.317 − π/2·i is the LEFT limit (same as −ε here, opposite for +ε)."),
     _row(rows, g("ln", "-4", DM) + "*1", "Im = −π (below the cut) although principal ln(−4) = ln4 + iπ exactly on the cut: a 2π jump between ±ε. (bug #1 family.)"),
     _row(rows, "(" + g("ln", "-4", DM) + "+sin(10^(-300)))*1", "chief-of-staff bug #1 — fixed in #195, still wrong @main."),
     _row(rows, "(" + f("-4", DP) + ")^(101/2)", "x^(101/2) of −4∓: ∓2^101·i ≈ 2.5e30 i (sign flips with ε, huge magnitude, Re≈0)."),
     _row(rows, "(" + f("-8", DP) + ")^(1/3)", "principal cube root of −8 is 1+√3·i, **not** −2 (real cube root); below the cut it is 1−√3·i."),
     _row(rows, "(" + f("-8", DP) + ")^(2/3)", "−2 + 3.464i (Re negative); the 'real' (∛−8)² = 4 is not the principal value."),
     _row(rows, "(" + f("-4", DP) + ")^(-1/2)", "−0.5i above the cut (+0.5i below): opposite sign convention to sqrt."),
     _row(rows, "(" + f("-2", DP) + ")^(4/2)", "CONTROL: 4/2 is the integer 2, so no jump — value 4 (Im = −4ε tiny). A refusal or a ±i·4·… answer would be wrong."),
     _row(rows, "sqrt(" + f("-4", DM) + ")", "Re = 0 (O(ε)), Im = −2 below the cut; exact-cut sqrt(−4) = +2i (upper)."),
     _row(rows, f"hypot({DP}+3*i,1)", "engine-defined hypot of complex args = principal √(x²+y²); x²+y² = −8+6iε sits on the negative axis, so the answer is ±i·2√2 — NOT a positive 'length'. mpmath has no complex hypot; the library defines it as sqrt(x²+y²)."),
     _row(rows, f"log(-4+i*{DP},-4+i*{DM})", "both base and value on the cut, on opposite sides: (ln4−iπ)/(ln4+iπ), modulus 1, Im<0. Float64 reference collapses both to the same side and returns 1."),
     _row(rows, f"log(2,{f('-4', DM)})", "binary log: base 2, value below the cut: 2 − iπ/ln2 = 2 − 4.532i."),
    ]
    out += L
    out.append("")
    if ST:
        out.append("### Engine pass (bonus: the same strings run through the real ball engine)\n")
        for tag, name in [("main", "origin/main 6b8f131"), ("p195", "PR #195 head 449ff00")]:
            vals = list(ST[tag].values())
            nok = sum(v == "ok" for v in vals); nref = sum(v == "refuse" for v in vals); nw = [k for k, v in ST[tag].items() if v.startswith("WRONG")]
            out.append(f"- **{name}**: {nok} certified-correct, {nref} refused, **{len(nw)} certified WRONG** ({', '.join(nw) if nw else 'none'})")
        out.append("\nThe main/#195 columns in the tables below are `ok` (certified, matches to 1e−6 relative), `refuse` (engine declined: acceptable everywhere in this file), or `WRONG(re,im)` (certified a value that disagrees with the expected one; this is the bug signal). Engine run: `ac5-conformance/driver.mts` (compileExpression + ballExactReport, maxNodes 80000, 30 s deadline) on `git archive` copies of those commits, no checkout in the repo.\n")
    return "\n".join(out)

def CONVENTIONS_TEXT():
    with mp.workdps(60):
        a = mpc(2, 0)
        alt = mp.log((1 + a) / (1 - a)) / 2          # DLMF 4.37.? principal-log-of-quotient form
        diff = (mp.log(1 + a) - mp.log(1 - a)) / 2   # difference-of-logs form
        mpm = mp.atanh(a)
    return f"""- **mpmath vs library.ts: no mismatch found on any principal value.** On all 35 exact-on-cut rows (D0) mpmath equals the library's own float64 reference (`complex.ts` via `parse.referenceExpression` at origin/main, script `near-cut-runs/floatref.mts`) to 1e−9, and equals one of the two one-sided limits (recorded per row). (The 2 mixed-side `log(b,v)` rows are not on-cut rows; float64 cannot hold ε and returns 1 there.) Library docs (`library.ts` comments at tArcsin/tArsinh/artanhAboveOne, `complex.ts` header) state the same convention: *continuous counter-clockwise about the branch point* (Kahan's CCC), i.e. cut [1,∞) takes the BELOW limit, (−∞,−1] and (−∞,1) take the ABOVE limit, i·b with b>1 takes the RIGHT limit and b<−1 the LEFT limit.
- **mpmath has no signed zero** (`mpc(a,0)` always has +0): rows can only pin the *exact* zero via `(pi-pi)`, which is a mathematical 0. The CCC convention (not the sign of a zero) decides the exact-cut value, so the exact rows are 'refuse acceptable'; if the engine does certify, it must give the value in the table.
- **DLMF does not pick a side on the cuts**: §4.23 and §4.37 (opened this turn: dlmf.nist.gov/4.23, /4.37) say each principal function 'is two-valued on the corresponding cuts' and give the on-cut values as ± forms (e.g. 4.37 arctanh x = ±½πi + ½ln((x+1)/(x−1)) for x∈(−∞,−1)∪(1,∞)). So the exact-on-cut value is a convention (CCC, as mpmath and the library use), not a theorem; only the ±ε rows have a forced answer.
- **atanh(2) formula trap**: ½·ln((1+z)/(1−z)) at z=2 gives {mp.nstr(alt, 12)} (Im=+π/2, other bank), ½(ln(1+z)−ln(1−z)) gives {mp.nstr(diff, 12)} and mpmath.atanh(2) = {mp.nstr(mpm, 12)} (Im=−π/2). library.ts says it deliberately follows the difference-of-logs form / mpmath; a circuit using the quotient form puts x>1 on the wrong bank for a +0 imaginary part, and any rewrite that moves between the two forms flips the sign (that is bug #2's shape).
- **C99/IEEE signed-zero convention differs from CCC on the cuts [1,∞) of asin/acos/atanh**: with a +0 imaginary part C99 selects the UPPER limit (library.ts's own comment says C99 `catanh(2+0i)` returns +iπ/2). CCC/mpmath/library choose the LOWER limit there. I did not open the C99 text this turn; the claim for catanh is from the library comment, the asin/acos side is the same rule applied to the closed forms in this file. For ln/sqrt/pow/acosh/(−∞,−1] cuts the two agree on +0.
- **No acot/asec/acsc/asech/acoth/arccsc in library.ts** (searched `acot|asec|acsc|arccot|sech|cot` in library.ts and parse.ts at origin/main: no hits), so no rows for them. `min/max/abs/avg/sqr/sigma/inv/tan/sin/cos/sinh/cosh/tanh/exp` have no branch cut (tan/sigma/inv have poles only).
- **`hypot` and binary `log`**: library `hypot(a,b)` for non-real args is `√(a²+b²)` (principal), binary `log(b,x)` is Log(x)/Log(b); rows follow those definitions (mpmath's `hypot` is real-only, so the Python evaluator uses sqrt(a²+b²)).
- **`eml` internal log** uses Arg=−π on the negative axis (complex.ts header: the paper's choice) while user-level `ln`/`log` is principal (+π): this is internal; every row here is a user-level expression."""

if __name__ == "__main__":
    sys.exit(main())
