#!/usr/bin/env python3
"""
The four scoreboard numbers for the flagged ball engine (docs/design/ball-measure.md),
from measure.ts runs with --ball engine, against 2,500-digit mpmath (tools/fuzz/oracle.py).

  1. ball wrong certificates (must be 0)
  2. cases today certifies wrongly that the ball fixes (certifies right, or refuses)
  3. cases the ball refuses that today certifies correctly
  4. timing, median and p95, both engines

"Certifies" means the screen shows a value: certified or singular for today, any
non-refused report for the ball. The wrong rule is compare.py's (oracle.py's). A ball
part shown as "|Re| < 10^−N" / "|Im| < 10^−N" is also checked as a bound: the true part must be below
10^(-N) in absolute value.

Usage: python tools/ball-measure/scoreboard.py out/*.json [--list] [--md table.md]
"""
import json
import os
import statistics
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from compare import SIGNED_ZERO, cert_check, eval_mp, mp, pct  # noqa: E402

# Round 12 is pinned to this oracle. A different mpmath changes the two inf artifacts.
if getattr(mp, "__version__", None) != "1.4.1":
    sys.exit(f"scoreboard.py requires mpmath 1.4.1, found {getattr(mp, '__version__', 'unknown')}")

args = [a for a in sys.argv[1:] if not a.startswith("--")]
md = sys.argv[sys.argv.index("--md") + 1] if "--md" in sys.argv else None
if md:
    args.remove(md)
# --today a.json,b.json: take today's rows from an earlier run (a ball-only rerun used --no-today).
today_in = sys.argv[sys.argv.index("--today") + 1] if "--today" in sys.argv else None
if today_in:
    args.remove(today_in)

rows = []
for path in args:
    with open(path, encoding="utf-8") as f:
        rows.extend(json.load(f)["rows"])


def shows(x):
    # Today's "undefined" is its refusal of an indeterminate form, not a value.
    return x["status"] in ("certified", "singular") and x.get("text") != "undefined"


out = []
earlier = {}
if today_in:
    for path in today_in.split(","):
        with open(path, encoding="utf-8") as f:
            for er in json.load(f)["rows"]:
                earlier[(er["corpus"], er["source"])] = er["today"]
for r in rows:
    t, b = r["today"], r["ball"]
    if t.get("status") == "skipped":
        t = earlier.get((r["corpus"], r["source"]), t)
    rec = {"corpus": r["corpus"], "source": r["source"], "t": t, "b": b, "negzero": bool(SIGNED_ZERO.search(r["source"]))}
    try:
        want = eval_mp(r["source"])
    except Exception as exc:  # noqa: BLE001
        want = None
        rec["oracle"] = f"unavailable ({type(exc).__name__})"
    if want is not None:
        rec["oracle"] = mp.nstr(want, 15)
        # "undefined" is today's refusal of an indeterminate form, not a value; mpmath extends ∞ arithmetic differently.
        if shows(t) and "re" in t and t.get("text") != "undefined":
            rec["t_wrong"] = cert_check(t["re"], t["im"], want)
        if shows(b) and "re" in b:
            zb = b.get("zeroBound") or {}
            # A bound part claims only |part| < 10^-N, checked below; the value check reads the true part there.
            bre = mp.nstr(want.real, 60) if "re" in zb else b["re"]
            bim = mp.nstr(want.imag, 60) if "im" in zb else b["im"]
            why = cert_check(bre, bim, want)
            for name, w in (("re", want.real), ("im", want.imag)):
                if name in zb and not (mp.isnan(w)) and not abs(w) < mp.mpf(10) ** (-zb[name]):
                    why = f"{name}: bound 10^-{zb[name]} misses {mp.nstr(w, 6)}"
            rec["b_wrong"] = why
    out.append(rec)


def wrong(x, k):
    w = x.get(k)
    return bool(w) and w != "unchecked" and not x["negzero"]


def neg_wrong(x, k):
    w = x.get(k)
    return bool(w) and w != "unchecked" and x["negzero"]


lines = ["| Corpus | Rows | Ball wrong | (literal −0, by hand) | Today wrong | …ball fixes | Ball refuses, today right | Ball certifies, today refuses | Today median / p95 ms | Ball median / p95 ms |", "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |"]
for corp in ["golden", "fuzz", "open", "all"]:
    rs = [x for x in out if corp == "all" or x["corpus"] == corp]
    if not rs:
        continue
    bw = [x for x in rs if wrong(x, "b_wrong")]
    tw = [x for x in rs if wrong(x, "t_wrong")]
    fixed = [x for x in tw if not (shows(x["b"]) and x.get("b_wrong"))]
    lost = [x for x in rs if shows(x["t"]) and not x.get("t_wrong") and "unavailable" not in x["oracle"] and not shows(x["b"])]
    gained = [x for x in rs if shows(x["b"]) and not shows(x["t"])]
    tm = [x["t"].get("ms", 0) for x in rs]
    bm = [x["b"].get("ms", 0) for x in rs]
    nz = sum(1 for x in rs if neg_wrong(x, "b_wrong"))
    lines.append(f"| {corp} | {len(rs)} | {len(bw)} | {nz} | {len(tw)} | {len(fixed)} | {len(lost)} | {len(gained)} | {statistics.median(tm):.0f} / {pct(tm, 0.95):.0f} | {statistics.median(bm):.0f} / {pct(bm, 0.95):.0f} |")
text = "\n".join(lines)
print(text)
if "--list" in sys.argv:
    print("\nBall wrong:")
    for x in out:
        if x.get("b_wrong") and x["b_wrong"] != "unchecked":
            print(f"- `{x['source']}` ({x['corpus']}): ball `{x['b'].get('text')}`, oracle {x['oracle']}, {x['b_wrong']}{' [literal -0]' if x['negzero'] else ''}")
    print("\nToday wrong:")
    for x in out:
        if wrong(x, "t_wrong"):
            print(f"- `{x['source']}`: today `{x['t'].get('text')}`, ball `{x['b'].get('text') if shows(x['b']) else x['b']['status']}`, oracle {x['oracle']}, {x['t_wrong']}")
    print("\nBall refuses, today right:")
    for x in out:
        if shows(x["t"]) and not x.get("t_wrong") and "unavailable" not in x["oracle"] and not shows(x["b"]):
            print(f"- `{x['source']}` ({x['corpus']}): today `{x['t'].get('text')}`, ball {x['b']['status']} {x['b'].get('reason', '')}")
    from collections import Counter
    print("\nRefusal reasons (ball refuses, today right):")
    for k, v in Counter((x["b"].get("reason") or x["b"]["status"]) for x in out if shows(x["t"]) and not x.get("t_wrong") and "unavailable" not in x["oracle"] and not shows(x["b"])).most_common():
        print(f"- {k}: {v}")
if md:
    with open(md, "w", encoding="utf-8") as f:
        f.write(text + "\n")
