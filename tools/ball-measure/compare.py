#!/usr/bin/env python3
"""
Compare today's engine and the ball-only decision (tools/ball-measure/measure.ts)
against 2,500-digit mpmath, and print the tables for docs/design/ball-measure.md.

Usage:
  python tools/ball-measure/compare.py out/*.json [--md report-tables.md] [--rows rows.json]

A certificate is wrong by the same rule as tools/fuzz/oracle.py: whole-value
relative error above 1e-10, a part certified as 0 while the true part is above
1e-470 of the value, or a nonzero part off by more than 1e-10 of itself. Infinite
parts must match in sign. For the ball side there is one more test, stricter than
the displayed text: the true value must lie inside one of the candidate balls
(|Re W - v| <= r and |Im W - v| <= r, exact parts equal to 2,400 digits; an
exact 0 contains any |W part| <= 1e-1000, which covers mpmath's residue of an exact 0).
"""
import json
import os
import re
import statistics
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "fuzz"))
import mpmath as mp  # noqa: E402
from oracle import ENV, eval_mp  # noqa: E402  (tools/fuzz/oracle.py; sets dps=2500)

mp.mp.dps = 2500
ENV.update({"arcsin": mp.asin, "arccos": mp.acos, "arctan": mp.atan, "arsinh": mp.asinh, "arcosh": mp.acosh, "artanh": mp.atanh})
TINY = mp.mpf("1e-2400")
# mpmath's own residue of an exact 0 (sin(pi) at 2500 digits is ~1e-2502, its sqrt ~1e-1251).
ZERO_ABS = mp.mpf("1e-1000")
SIGNED_ZERO = re.compile(r"(?<![\d.])-0(?![\d.])|-\(0\)|\(-\(?0")


def to_mpf(text):
    if text in ("Infinity", "+Infinity"):
        return mp.inf
    if text == "-Infinity":
        return -mp.inf
    if text == "NaN":
        return mp.nan
    return mp.mpf(text)


def part_ok(g, w, scale):
    """g: certified part, w: true part. Returns None when fine, else a reason."""
    if mp.isinf(w) or mp.isinf(g):
        return None if (mp.isinf(w) and mp.isinf(g) and mp.sign(w) == mp.sign(g)) else f"inf mismatch got {mp.nstr(g, 6)} want {mp.nstr(w, 6)}"
    if g == 0:
        return None if abs(w) <= scale * mp.mpf("1e-470") else f"dropped part {mp.nstr(w, 6)}"
    if abs(w) <= ZERO_ABS and abs(g) > ZERO_ABS:
        return f"nonzero {mp.nstr(g, 6)} for a true 0"
    if w == 0:
        return None if abs(g) <= ZERO_ABS else f"nonzero {mp.nstr(g, 6)} for a true 0"
    err = abs(g - w) / abs(w)
    return None if err <= mp.mpf("1e-10") else f"rel_err={mp.nstr(err, 4)}"


def cert_check(re_s, im_s, want):
    gr, gi = to_mpf(re_s), to_mpf(im_s)
    wr, wi = want.real, want.imag
    if mp.isnan(wr) or mp.isnan(wi):
        return "unchecked"
    finite = [abs(x) for x in (wr, wi) if mp.isfinite(x)]
    scale = max(max(finite) if finite else mp.mpf(1), mp.mpf("1e-300"))
    if mp.isfinite(wr) and mp.isfinite(wi) and mp.isfinite(gr) and mp.isfinite(gi):
        err = abs(mp.mpc(gr, gi) - want) / max(abs(want), mp.mpf("1e-300"))
        if err > mp.mpf("1e-10"):
            return f"rel_err={mp.nstr(err, 4)}"
    for name, gp, wp in (("re", gr, wr), ("im", gi, wi)):
        why = part_ok(gp, wp, scale)
        if why:
            return f"{name}: {why}"
    return None


def comp_contains(c, w):
    v, r = to_mpf(c["v"]), to_mpf(c["r"])
    if c["exact"] or r == 0:
        if mp.isinf(v) or mp.isinf(w):
            return mp.isinf(v) and mp.isinf(w) and mp.sign(v) == mp.sign(w)
        return abs(v - w) <= TINY * max(abs(w), mp.mpf(1)) or (v == 0 and abs(w) <= ZERO_ABS)
    if mp.isinf(w):
        return False
    return abs(w - v) <= r


def contains(balls, want):
    return any(comp_contains(b["re"], want.real) and comp_contains(b["im"], want.imag) for b in balls)


def pct(xs, q):
    xs = sorted(xs)
    if not xs:
        return 0
    k = min(len(xs) - 1, max(0, int(round(q * (len(xs) - 1)))))
    return xs[k]


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    md_out = sys.argv[sys.argv.index("--md") + 1] if "--md" in sys.argv else None
    rows_out = sys.argv[sys.argv.index("--rows") + 1] if "--rows" in sys.argv else None
    flags_in = sys.argv[sys.argv.index("--flags") + 1] if "--flags" in sys.argv else None
    flags = {}
    if flags_in:
        args.remove(flags_in)
        with open(flags_in, encoding="utf-8") as f:
            flags = json.load(f)
    pure_in = sys.argv[sys.argv.index("--pure") + 1] if "--pure" in sys.argv else None
    pure = {}
    if pure_in:
        args.remove(pure_in)
        for pp in pure_in.split(","):
            with open(pp, encoding="utf-8") as f:
                for pr in json.load(f)["rows"]:
                    pure[(pr["corpus"], pr["source"])] = pr["ball"]
    if md_out in args:
        args.remove(md_out)
    if rows_out in args:
        args.remove(rows_out)
    rows = []
    for path in args:
        with open(path, encoding="utf-8") as f:
            rows.extend(json.load(f)["rows"])

    out = []
    for r in rows:
        t, b = r["today"], r["ball"]
        try:
            want = eval_mp(r["source"])
        except Exception as exc:  # noqa: BLE001
            want = None
            oerr = type(exc).__name__
        rec = {"corpus": r["corpus"], "category": r["category"], "source": r["source"], "t": t["status"], "b": b["status"], "t_text": t.get("text"), "b_text": b.get("text"), "t_ms": t.get("ms", 0), "b_ms": b.get("ms", 0), "b_reason": b.get("reason"), "b_parts": (b.get("parts") or [None])[0], "b_exact": b.get("anyExact"), "b_prec": b.get("prec"), "b_digits": b.get("digits")}
        fl = flags.get(r["source"], {})
        rec["shortcut"] = bool(fl.get("shortcut")) or bool(fl.get("unver"))
        rec["shortcut_kinds"] = fl.get("shortcut", [])
        # mpmath has no signed zero: a literal -0 can change a sign or a branch it cannot see.
        rec["negzero"] = bool(SIGNED_ZERO.search(r["source"]))
        if want is None:
            rec["oracle"] = f"unavailable ({oerr})"
        else:
            rec["oracle"] = mp.nstr(want, 15)
            if t["status"] in ("certified", "singular") and "re" in t:
                rec["t_wrong"] = cert_check(t["re"], t["im"], want)
            if b["status"] in ("certified", "short"):
                rec["b_wrong"] = cert_check(b["re"], b["im"], want)
                rec["b_contains"] = contains(b["balls"], want) if not (mp.isnan(want.real) or mp.isnan(want.imag)) else None
        p = pure.get((r["corpus"], r["source"]))
        if p is not None:
            rec.update({"p": p["status"], "p_text": p.get("text"), "p_ms": p.get("ms", 0), "p_reason": p.get("reason"), "p_parts": (p.get("parts") or [None])[0]})
            if want is not None and p["status"] in ("certified", "short"):
                rec["p_wrong"] = cert_check(p["re"], p["im"], want)
                rec["p_contains"] = contains(p["balls"], want) if not (mp.isnan(want.real) or mp.isnan(want.imag)) else None
        out.append(rec)

    def real_wrong(x, key):
        w = x.get(key)
        return bool(w) and w != "unchecked" and not x["negzero"]

    def tc(x):  # today certifies (not singular: a flagged value is not a certificate)
        return x["t"] == "certified"

    def bc(x):
        return x["b"] == "certified"

    lines = []
    corpora = ["golden", "fuzz", "open"]
    lines.append("| Corpus | Rows | Both certify | …agree (both correct) | …disagree | Ball refuses, today certifies (correct / wrong) | Ball certifies, today refuses | Ball short (<12 digits) | Neither | Ball wrong certs | Ball containment misses |")
    lines.append("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    for corp in corpora + ["all"]:
        rs = [x for x in out if corp == "all" or x["corpus"] == corp]
        if not rs:
            continue
        both = [x for x in rs if tc(x) and bc(x)]
        agree = [x for x in both if not x.get("t_wrong") and not x.get("b_wrong") and "unavailable" not in x["oracle"] and x.get("t_wrong") != "unchecked"]
        lost = [x for x in rs if tc(x) and not bc(x)]
        lost_ok = [x for x in lost if not x.get("t_wrong")]
        lost_bad = [x for x in lost if real_wrong(x, "t_wrong")]
        gained = [x for x in rs if bc(x) and not tc(x)]
        short = [x for x in rs if x["b"] == "short"]
        neither = [x for x in rs if not tc(x) and not bc(x)]
        bwrong = [x for x in rs if real_wrong(x, "b_wrong")]
        bmiss = [x for x in rs if x.get("b_contains") is False and not x["negzero"]]
        lines.append(f"| {corp} | {len(rs)} | {len(both)} | {len(agree)} | {len(both) - len(agree)} | {len(lost)} ({len(lost_ok)} / {len(lost_bad)}) | {len(gained)} | {len(short)} | {len(neither)} | {len(bwrong)} | {len(bmiss)} |")
    lines.append("")
    lines.append("| Corpus | Today wrong certs | Today singular | Today unverified | Today error/timeout | Ball refused | Oracle unavailable |")
    lines.append("| --- | --- | --- | --- | --- | --- | --- |")
    for corp in corpora + ["all"]:
        rs = [x for x in out if corp == "all" or x["corpus"] == corp]
        if not rs:
            continue
        lines.append(f"| {corp} | {sum(1 for x in rs if tc(x) and real_wrong(x, 't_wrong'))} | {sum(1 for x in rs if x['t'] == 'singular')} | {sum(1 for x in rs if x['t'] == 'unverified')} | {sum(1 for x in rs if x['t'] == 'error')} | {sum(1 for x in rs if x['b'] == 'refused')} | {sum(1 for x in rs if 'unavailable' in x['oracle'])} |")
    lines.append("")
    lines.append("| Corpus | Today median ms | Today p95 ms | Ball median ms | Ball p95 ms |")
    lines.append("| --- | --- | --- | --- | --- |")
    for corp in corpora + ["all"]:
        rs = [x for x in out if corp == "all" or x["corpus"] == corp]
        if not rs:
            continue
        tm = [x["t_ms"] for x in rs]
        bm = [x["b_ms"] for x in rs]
        lines.append(f"| {corp} | {statistics.median(tm):.0f} | {pct(tm, 0.95):.0f} | {statistics.median(bm):.0f} | {pct(bm, 0.95):.0f} |")
    lines.append("")

    def listing(title, rs, fmt, limit=60):
        lines.append(f"### {title} ({len(rs)})")
        lines.append("")
        for x in rs[:limit]:
            lines.append(f"- {fmt(x)}")
        if len(rs) > limit:
            lines.append(f"- … {len(rs) - limit} more")
        lines.append("")

    # Variant: the ball refuses a circuit that holds a series shortcut or an unverified mark.
    lines.append("Ball with a structural refusal of series-shortcut / unverified circuits (no new heuristic: the ball has no remainder term for them):")
    lines.append("")
    lines.append("| Corpus | Ball certifies | Ball wrong certs | Containment misses | Certs lost vs raw ball |")
    lines.append("| --- | --- | --- | --- | --- |")
    for corp in corpora + ["all"]:
        rs = [x for x in out if corp == "all" or x["corpus"] == corp]
        if not rs:
            continue
        keep = [x for x in rs if bc(x) and not x["shortcut"]]
        lines.append(f"| {corp} | {len(keep)} | {sum(1 for x in keep if real_wrong(x, 'b_wrong'))} | {sum(1 for x in keep if x.get('b_contains') is False and not x['negzero'])} | {sum(1 for x in rs if bc(x) and x['shortcut'])} |")
    lines.append("")
    blost = [x for x in out if tc(x) and not bc(x)]
    breasons = {}
    for x in blost:
        k = x.get("b_reason") or x["b"]
        if x.get("b_parts"):
            k += " " + "/".join(v.split(":")[0] for v in (x["b_parts"]["re"], x["b_parts"]["im"]))
        breasons[k] = breasons.get(k, 0) + 1
    lines.append("As-is ball refuses where today certifies, by reason (ball reason, then re/im part class at the last precision):")
    lines.append("")
    for k, v in sorted(breasons.items(), key=lambda kv: -kv[1]):
        lines.append(f"- {k}: {v}")
    lines.append("")
    if pure:
        lines.append("Pure ball (builder facts ignored, see pure.ts), against today:")
        lines.append("")
        lines.append("| Corpus | Rows | Pure certifies | Both certify, correct | Pure refuses, today certifies (correct / wrong) | Pure certifies, today refuses | Pure wrong certs | Containment misses | …of them in shortcut circuits | Pure median ms | Pure p95 ms |")
        lines.append("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
        for corp in corpora + ["all"]:
            rs = [x for x in out if (corp == "all" or x["corpus"] == corp) and "p" in x]
            if not rs:
                continue
            pc = [x for x in rs if x["p"] == "certified"]
            pw = [x for x in rs if real_wrong(x, "p_wrong") or (x.get("p_contains") is False and not x["negzero"])]
            lines.append(f"| {corp} | {len(rs)} | {len(pc)} | {sum(1 for x in pc if tc(x) and not real_wrong(x, 'p_wrong') and not real_wrong(x, 't_wrong'))} | {sum(1 for x in rs if tc(x) and x['p'] != 'certified')} ({sum(1 for x in rs if tc(x) and x['p'] != 'certified' and not real_wrong(x, 't_wrong'))} / {sum(1 for x in rs if tc(x) and x['p'] != 'certified' and real_wrong(x, 't_wrong'))}) | {sum(1 for x in pc if not tc(x))} | {sum(1 for x in rs if real_wrong(x, 'p_wrong'))} | {sum(1 for x in rs if x.get('p_contains') is False and not x['negzero'])} | {sum(1 for x in pw if x['shortcut'])} | {statistics.median([x['p_ms'] for x in rs]):.0f} | {pct([x['p_ms'] for x in rs], 0.95):.0f} |")
        lines.append("")
        pwl = [x for x in out if "p" in x and ((x.get("p_wrong") and x["p_wrong"] != "unchecked") or x.get("p_contains") is False)]
        listing("Pure ball wrong certificates or containment misses", pwl, lambda x: f"`{x['source']}` ({x['corpus']}/{x['category']}): pure `{x['p_text']}`, oracle `{x['oracle']}`, {x.get('p_wrong') or 'text ok'}, contains={x.get('p_contains')}, shortcut={x['shortcut_kinds'] or x['shortcut']}, literal-0={x['negzero']}", 200)
        plost = [x for x in out if "p" in x and tc(x) and x["p"] != "certified"]
        reasons = {}
        for x in plost:
            k = x.get("p_reason") or x["p"]
            if x.get("p_parts"):
                k += " " + "/".join(v.split(":")[0] for v in (x["p_parts"]["re"], x["p_parts"]["im"]))
            reasons[k] = reasons.get(k, 0) + 1
        lines.append("Pure refuses where today certifies, by reason (ball reason, then re/im part class at the last precision):")
        lines.append("")
        for k, v in sorted(reasons.items(), key=lambda kv: -kv[1]):
            lines.append(f"- {k}: {v}")
        lines.append("")
        listing("Pure refuses, today certifies (sample)", plost, lambda x: f"`{x['source']}` ({x['corpus']}): today `{x['t_text']}`; pure {x['p']} {x.get('p_reason') or ''} parts={x.get('p_parts')}", 80)
    bwrong = [x for x in out if (x.get("b_wrong") and x["b_wrong"] != "unchecked") or x.get("b_contains") is False]
    listing("Ball wrong certificates or containment misses", bwrong, lambda x: f"`{x['source']}` ({x['corpus']}/{x['category']}): ball `{x['b_text']}` [{x['b']}, P={x['b_prec']}, exact-layer={x['b_exact']}, shortcut={x['shortcut_kinds'] or x['shortcut']}, literal-0={x['negzero']}], oracle `{x['oracle']}`, {x.get('b_wrong') or 'text ok'}, contains={x.get('b_contains')}", 200)
    twrong = [x for x in out if tc(x) and x.get("t_wrong") and x["t_wrong"] != "unchecked"]  # literal -0 rows included, marked
    listing("Today wrong certificates", twrong, lambda x: f"`{x['source']}` ({x['corpus']}{', literal -0' if x['negzero'] else ''}): today `{x['t_text']}`, oracle `{x['oracle']}`, {x['t_wrong']}; ball {x['b']} `{x['b_text'] or x['b_reason']}`", 200)
    gained = [x for x in out if bc(x) and not tc(x)]
    listing("Ball certifies, today refuses", gained, lambda x: f"`{x['source']}` ({x['corpus']}): ball `{x['b_text']}`{' WRONG' if x.get('b_wrong') else ''}, today {x['t']} `{x['t_text'] or ''}`, oracle `{x['oracle']}`", 200)
    lost = [x for x in out if tc(x) and not bc(x)]
    listing("Ball refuses, today certifies", lost, lambda x: f"`{x['source']}` ({x['corpus']}/{x['category']}): today `{x['t_text']}`{' (WRONG: ' + x['t_wrong'] + ')' if x.get('t_wrong') else ''}; ball {x['b']} {x['b_reason'] or ''} P={x['b_prec']} parts={x['b_parts']}", 400)
    dis = [x for x in out if tc(x) and bc(x) and (x.get("t_wrong") or x.get("b_wrong") or "unavailable" in x["oracle"])]
    listing("Both certify but not both checked correct", dis, lambda x: f"`{x['source']}`: today `{x['t_text']}` ({x.get('t_wrong')}), ball `{x['b_text']}` ({x.get('b_wrong')}), oracle `{x['oracle']}`", 100)
    text_diff = [x for x in out if tc(x) and bc(x) and x["t_text"] != x["b_text"] and not x.get("t_wrong") and not x.get("b_wrong")]
    listing("Both certify and are correct, different text", text_diff, lambda x: f"`{x['source']}`: today `{x['t_text']}`, ball `{x['b_text']}`", 60)

    text = "\n".join(lines)
    print(text)
    if md_out:
        with open(md_out, "w", encoding="utf-8") as f:
            f.write(text + "\n")
    if rows_out:
        with open(rows_out, "w", encoding="utf-8") as f:
            json.dump(out, f)


if __name__ == "__main__":
    main()
