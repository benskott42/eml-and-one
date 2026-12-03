#!/usr/bin/env python3
"""Ball-says-less counts for one measure.ts JSON that holds both engines.

Requires mpmath 1.4.1, the same oracle as the round-12 listing. One JSON path
(a file with a "rows" array), not a directory:

  python3 tools/ball-measure/gap.py docs/design/ball-engine-round12.json
  python3 tools/ball-measure/gap.py --rows docs/design/ball-engine-round12.json

Counts are unique sources. --rows repeats those counts, then one tab-separated
line per source (class, source, point text, ball text): W1, then W2, then W3,
first JSON occurrence within each class.

W1. The ball prints a bound and point's printed part is a finite nonzero.
W2. The ball prints a bound and the 2,500-digit oracle part has absolute value
    at most compare.ZERO_ABS (10^-1000). The oracle value, not point's printed 0.
W3. Both engines certify, the ball has no bound, and the ball's longest printed
    mantissa is 1, 2, or 3 digits shorter than point's.
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from compare import ZERO_ABS, eval_mp, mp  # noqa: E402

if getattr(mp, "__version__", None) != "1.4.1":
    sys.exit(f"gap.py requires mpmath 1.4.1, found {getattr(mp, '__version__', 'unknown')}")

argv = sys.argv[1:]
show_rows = False
if argv and argv[0] == "--rows":
    show_rows = True
    argv = argv[1:]
if len(argv) != 1 or argv[0].startswith("-"):
    sys.exit("usage: python3 tools/ball-measure/gap.py [--rows] <rows.json>")

with open(argv[0], encoding="utf-8") as fh:
    rows = json.load(fh)["rows"]

# A printed mantissa: digits of the coefficient, not the ×10^ exponent.
LITERAL = re.compile(r"[−-]?(?:\d+\.\d+|\d+)(?:×10\^[−-]?\d+)?")


def shows(report):
    return report["status"] in ("certified", "singular") and report.get("text") != "undefined"


def mantissa_digits(literal):
    coefficient = literal.split("×10^")[0]
    return len(re.sub(r"[^0-9]", "", coefficient).lstrip("0"))


def printed_digits(text):
    return max((mantissa_digits(literal) for literal in LITERAL.findall(text or "")), default=0)


def point_part(report, part):
    text = report.get(part)
    if text in (None, "Infinity", "-Infinity", "NaN"):
        return None
    return mp.mpf(text)


w1, w2, w3 = set(), set(), set()
listed = {"W1": [], "W2": [], "W3": []}


def keep(bucket, label, source, point_text, ball_text):
    if source in bucket:
        return
    bucket.add(source)
    listed[label].append((source, "" if point_text is None else point_text, "" if ball_text is None else ball_text))


for row in rows:
    today, ball, source = row["today"], row["ball"], row["source"]
    if not (shows(today) and shows(ball) and today["status"] == "certified" and ball["status"] == "certified"):
        continue
    bound = ball.get("zeroBound") or {}
    if bound:
        try:
            want = eval_mp(source)
        except Exception:  # noqa: BLE001
            continue
        for part in ("re", "im"):
            if part not in bound:
                continue
            printed = point_part(today, part)
            if printed is not None and printed != 0:
                keep(w1, "W1", source, today.get("text"), ball.get("text"))
            true = want.real if part == "re" else want.imag
            if not mp.isnan(true) and abs(true) <= ZERO_ABS:
                keep(w2, "W2", source, today.get("text"), ball.get("text"))
        continue
    shorter = printed_digits(today.get("text")) - printed_digits(ball.get("text"))
    if 1 <= shorter <= 3:
        keep(w3, "W3", source, today.get("text"), ball.get("text"))

print(f"mpmath {mp.__version__}")
print(f"rows {len(rows)}")
print(f"W1 {len(w1)}")
print(f"W2 {len(w2)}")
print(f"W3 {len(w3)}")
if show_rows:
    print("class\tsource\tpoint\tball")
    for label in ("W1", "W2", "W3"):
        for source, point_text, ball_text in listed[label]:
            print(f"{label}\t{source}\t{point_text}\t{ball_text}")
