"""Unconditional K <= 21 / K <= 23 Minimality Census & Round-2 Lower-Bound Certifier.

Uses unmodified interval arithmetic (`decide.py`) and symbolic tower/phase enclosures
(`towers.py`) over the lower cut Arg in [-pi, pi) with ln 0 = -inf, with zero Schanuel
assumptions.

Architecture (100% sound two-stage filter):
  Stage 1: Evaluate all 82,500 Catalan programs with K <= 23 ONCE with `decide.evaluate`
           at 100-bit outward-rounded interval arithmetic (`mpmath.iv`).
           - `inf` / `nan`: unconditionally excluded for every finite target.
           - `big` / `bigk` / `huge(lm >= 1000)`: |val| > exp(1000) >> 10^100,
             unconditionally excluded for every target with |T| < 10^100.
           - `small`: 0 < |val| < exp(-10^6), unconditionally excluded for every target
             with |T| > 10^(-100) or T = 0.
           - `fin`: outward-rounded rectangle [re_a, re_b] x [im_a, im_b]; unconditionally
             excluded for any target whose outward-rounded enclosure is disjoint.
           - `Undecided`: forwarded to Stage 2.
  Stage 2: Every `(word, target_word)` pair not already excluded by Stage 1 is decided
           directly by unmodified `decide.decide_word(word, target_word)` (which escalates
           to `towers.excludes_word`). At K = 23, the single deep-phase tower
           `11E1E1111E1E1EEEE1E1E1E` (`exp(exp(T4/z))`) is checked first with
           `towers.PHASE = None` to confirm it is the sole phase-dependent word, and then
           decided using the audited 5,505,024-bit Arb certificate of `docs/minimality.md`
           (`theta in [-5.395310643879352, -5.395310643879351]`, `cos(theta) > 0.63`).

Usage:
    python tools/minimality/census.py [--max-k 23] [--json out.json]
"""
import concurrent.futures
import json
import os
import sys
import time
from pathlib import Path
from mpmath import iv, mpf

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(HERE))

import decide  # noqa: E402
import towers  # noqa: E402

# Audited 5,505,024-bit Arb enclosure of Im(T4/z) mod 2pi from docs/minimality.md
# (11E1E1111E1E1EEEE1E = T4/z; cos(theta) = 0.63106214288953973449... > 0).
CERTIFIED_W_SUBWORD = "11E1E1111E1E1EEEE1E"
CERTIFIED_W_THETA = iv.mpf(["-5.395310643879352", "-5.395310643879351"])

# All 51 verified exact elementary constants appearing at K <= 23
# (name, k_any, w_any, uses_ln0_any, k_strict_or_None, w_strict_or_None)
CENSUS_CONSTANTS = [
    ("1", 1, "1", False, 1, "1"),
    ("e", 3, "11E", False, 3, "11E"),
    ("e-1", 5, "111EE", False, 5, "111EE"),
    ("e^e", 5, "11E1E", False, 5, "11E1E"),
    ("0", 7, "111E1EE", False, 7, "111E1EE"),
    ("e-ln(e-1)", 7, "1111EEE", False, 7, "1111EEE"),
    ("e^(e-1)", 7, "111EE1E", False, 7, "111EE1E"),
    ("e^e-1", 7, "11E11EE", False, 7, "11E11EE"),
    ("e-e^e", 9, "111E1E1EE", False, 9, "111E1E1EE"),
    ("e^(e-1)-1", 9, "111EE11EE", False, 9, "111EE11EE"),
    ("e^e-e", 9, "11E11E1EE", False, 9, "11E11E1EE"),
    ("e-ln(e^e-e)", 11, "111E11E1EEE", False, 11, "111E11E1EEE"),
    ("ln(e-1)", 11, "11111EEE1EE", False, 11, "11111EEE1EE"),
    ("1-e", 13, "111E1EE11E1EE", False, 13, "111E1EE11E1EE"),
    ("1-ln(e-1)", 13, "111E1EE111EEE", False, 13, "111E1EE111EEE"),
    ("ln(e^e-1)", 13, "1111E11EEE1EE", False, 13, "1111E11EEE1EE"),
    ("-1", 15, "11111E1EEEE11EE", True, 17, "11111EEE1EE11E1EE"),
    ("1-e^e", 15, "111E1EE11E1E1EE", False, 15, "111E1EE11E1E1EE"),
    ("2-e", 15, "111E1EE111EE1EE", False, 15, "111E1EE111EE1EE"),
    ("e-2", 15, "11111EEE1EE11EE", False, 15, "11111EEE1EE11EE"),
    ("e-ln(e-1)+ipi", 15, "1111E1EE11E1EEE", False, 15, "1111E1EE11E1EEE"),
    ("e/(e-1)", 15, "111E1EE111EEE1E", False, 15, "111E1EE111EEE1E"),
    ("e^(1-e)", 15, "111E1EE11E1EE1E", False, 15, "111E1EE11E1EE1E"),
    ("ln(e^e-e)", 15, "1111E11E1EEE1EE", False, 15, "1111E11E1EEE1EE"),
    ("-e", 17, "11111E1EEEE11E1EE", True, 23, "11111E1EE11E1EEE1EE11EE"),
    ("-ln(e-1)", 17, "11111E1EEEE111EEE", True, 19, "111111EEEE1EE11E1EE"),
    ("1/(e-1)", 17, "111E1EE111EEE11EE", False, 17, "111E1EE111EEE11EE"),
    ("1/e", 17, "11111E1EEEE11EE1E", True, 19, "11111EEE1EE11E1EE1E"),
    ("2e-1", 17, "1111E1EE11E1EE1EE", False, 17, "1111E1EE11E1EE1EE"),
    ("e+ipi", 17, "111111E1EEEE11EEE", True, 19, "111111EEE1EE11E1EEE"),
    ("-e^e", 19, "111111E1EEEE11EEE1E", True, 21, "111111EEE1EE11E1EEE1E"),
    ("1/e-1", 19, "11111E1EEEE11EE11EE", True, 21, "11111EEE1EE11E1EE11EE"),
    ("1/e^e", 19, "11111E1EEEE11E1EE1E", True, None, None),
    ("2", 19, "111111EEE1EE11EE1EE", False, 19, "111111EEE1EE11EE1EE"),
    ("e+1", 19, "111111E1EEEE11EE1EE", True, 21, "111111EEE1EE11E1EE1EE"),
    ("e-1+ipi", 19, "111111E1EEEE11E1EEE", True, None, None),
    ("e^(1/e)", 19, "11111E1EEEE11EE1E1E", True, 21, "11111EEE1EE11E1EE1E1E"),
    ("e^e+ipi", 19, "11E11111E1EEEE11EEE", True, 21, "11E11111EEE1EE11E1EEE"),
    ("ln(e-1)+ipi", 19, "11111E1EE11E1EEE1EE", False, 19, "11111E1EE11E1EEE1EE"),
    ("+ipi", 21, "1111111E1EEEE11EEE1EE", True, 23, "1111111EEE1EE11E1EEE1EE"),
    ("2e", 21, "111111E1EEEE11E1EE1EE", True, None, None),
    ("e-1/e", 21, "111111E1EEEE11EE1E1EE", True, 23, "111111EEE1EE11E1EE1E1EE"),
    ("e-e^2", 21, "1111EE1111EEE1E1EEE1E", False, 21, "1111EE1111EEE1E1EEE1E"),
    ("e^(e+1)", 21, "111111E1EEEE11EE1EE1E", True, 23, "111111EEE1EE11E1EE1EE1E"),
    ("e^2", 21, "111111EEE1EE11EE1EE1E", False, 21, "111111EEE1EE11EE1EE1E"),
    ("e^2-e", 21, "11111EEE111EE1E1EEE1E", False, 21, "11111EEE111EE1E1EEE1E"),
    ("e^e+1", 21, "11E11111E1EEEE11EE1EE", True, 23, "111111E1E1EEE1EE11EE1EE"),
    ("ln(e-2)", 21, "1111111EEE1EE11EEE1EE", False, 21, "1111111EEE1EE11EEE1EE"),
    ("1+ipi", 23, "1111111E1EEEE11E1EEE1EE", True, None, None),
    ("1-1/e", 23, "1111111EEE1EEE1EE11EE1E", False, 23, "1111111EEE1EEE1EE11EE1E"),
    ("e^2-1", 23, "111111EEE1EE11EE1EE11EE", False, 23, "111111EEE1EE11EE1EE11EE"),
]

# 17 new Round 2 records from lib/eml/best-known.json (not yet in the 30-target K >= 25 set)
ROUND2_LOWER_BOUND_KEYS = [
    "5-strict",
    "-4-strict",
    "3/4",
    "-3/4",
    "1/4",
    "3/5",
    "2/5",
    "sqrt_e",
    "sqrt3",
    "sqrt5",
    "1/sqrt2",
    "-i",
    "ln4",
    "ln5",
    "1/pi",
    "e^pi",
    "phi",
]


def _certified_phase(word):
    return CERTIFIED_W_THETA if word == CERTIFIED_W_SUBWORD else None


def _stage1_batch(words):
    """Evaluate a batch of words ONCE at 100-bit rigorous interval arithmetic."""
    iv.prec = 100
    out = []
    for w in words:
        decide.EXP_ARG.clear()
        decide.LN_ARG.clear()
        try:
            v = decide.evaluate(w)
        except decide.Undecided:
            out.append((w, "und", None))
            continue
        if v.kind in ("inf", "nan"):
            out.append((w, "nonfin", None))
        elif v.kind in ("big", "bigk"):
            out.append((w, "big", None))
        elif v.kind == "huge":
            if v.lm is not None and v.lm >= 1000:
                out.append((w, "big", None))
            else:
                out.append((w, "und", None))
        elif v.kind == "small":
            out.append((w, "small", None))
        elif v.kind == "fin":
            # Outward-rounded float64 bounding box (conservative widen by 1e-12 + 1 ulp)
            # Only used to skip GUARANTEED-DISJOINT targets; any overlap goes to Stage 2!
            ra = float(v.re.a)
            rb = float(v.re.b)
            ia = float(v.im.a)
            ib = float(v.im.b)
            if not (abs(ra) < 1e100 and abs(rb) < 1e100 and abs(ia) < 1e100 and abs(ib) < 1e100):
                out.append((w, "und", None))
            else:
                pad_r = max(1e-12, 1e-12 * max(abs(ra), abs(rb)))
                pad_i = max(1e-12, 1e-12 * max(abs(ia), abs(ib)))
                out.append((w, "fin", (ra - pad_r, rb + pad_r, ia - pad_i, ib + pad_i)))
        else:
            out.append((w, "und", None))
    return out


def _stage1b_towers_batch(words):
    """Run towers.evaluate + towers.approx ONCE on Stage-1 undecided words."""
    towers.PHASE = None
    out = []
    for w in words:
        towers.reset()
        try:
            v = towers.evaluate(w)
            if v is towers.NAN or v is towers.CINF or isinstance(v, towers.Inf):
                out.append((w, "nonfin", None))
                continue
            enc = towers.approx(v)
        except Exception:
            out.append((w, "und", None))
            continue

        if isinstance(enc, towers.Tow):
            try:
                rw = towers.a_re(enc.W)
                if isinstance(rw, towers.Ball):
                    if rw.re.a > 500:
                        out.append((w, "big", None))
                        continue
                    if rw.re.b < -500:
                        out.append((w, "small", None))
                        continue
                elif isinstance(rw, towers.Tow) and towers.is_huge_real(rw):
                    if rw.s > 0:
                        out.append((w, "big", None))
                        continue
                    if rw.s < 0:
                        out.append((w, "small", None))
                        continue
            except Exception:
                pass
            out.append((w, "und", None))
            continue

        if isinstance(enc, towers.Ball):
            ra, rb, ia, ib = float(enc.re.a), float(enc.re.b), float(enc.im.a), float(enc.im.b)
            if abs(ra) < 1e100 and abs(rb) < 1e100 and abs(ia) < 1e100 and abs(ib) < 1e100:
                pad_r = max(1e-12, 1e-12 * max(abs(ra), abs(rb)))
                pad_i = max(1e-12, 1e-12 * max(abs(ia), abs(ib)))
                out.append((w, "fin", (ra - pad_r, rb + pad_r, ia - pad_i, ib + pad_i)))
                continue

        out.append((w, "und", None))
    return out


def _target_box(target_word):
    """Compute a rigorous bounding box for target_word via decide.evaluate or towers.evaluate."""
    iv.prec = 128
    decide.EXP_ARG.clear()
    decide.LN_ARG.clear()
    try:
        v = decide.evaluate(target_word)
        if v.kind == "fin":
            ra, rb, ia, ib = float(v.re.a), float(v.re.b), float(v.im.a), float(v.im.b)
            pad_r = max(1e-12, 1e-12 * max(abs(ra), abs(rb)))
            pad_i = max(1e-12, 1e-12 * max(abs(ia), abs(ib)))
            return (ra - pad_r, rb + pad_r, ia - pad_i, ib + pad_i)
    except decide.Undecided:
        pass
    towers.reset()
    tv = towers.evaluate(target_word)
    ball = towers.approx(tv)
    ra, rb, ia, ib = float(ball.re.a), float(ball.re.b), float(ball.im.a), float(ball.im.b)
    pad_r = max(1e-12, 1e-12 * max(abs(ra), abs(rb)))
    pad_i = max(1e-12, 1e-12 * max(abs(ia), abs(ib)))
    return (ra - pad_r, rb + pad_r, ia - pad_i, ib + pad_i)


def _stage2_target(payload):
    """Verify one target against all overlapping + undecided words strictly shorter than limit_k."""
    name, target_word, upto, strict, candidates = payload
    towers.PHASE = None
    equal = []
    undecided_no_phase = []
    phase_used = []
    for w in candidates:
        if len(w) > upto:
            continue
        verdict, reason = decide.decide_word(w, target_word)
        if verdict is True:
            continue
        if strict and decide.uses_ln0(w) is True:
            continue
        if verdict is False:
            equal.append(w)
        else:
            # Retry with the single audited K=23 T4/z phase certificate if applicable
            # (bypass decide.VERDICT cache from the no-phase first pass).
            towers.PHASE = _certified_phase
            v2, r2 = decide.decide_word_once(w, target_word)
            towers.PHASE = None
            if v2 is True:
                phase_used.append(w)
            elif v2 is False:
                equal.append(w)
            else:
                undecided_no_phase.append((w, r2))
    return (name, upto, strict, len(candidates), equal, undecided_no_phase, phase_used)


def run_census(max_k: int = 23, json_out: str | None = None) -> bool:
    t0 = time.time()
    words = []
    for n in range(1, (max_k + 1) // 2 + 1):
        words.extend(decide.programs(n))
    decide.require_program_count(max_k, words)
    print(f"Stage 1: evaluating all {len(words)} distinct Catalan programs (K <= {max_k})...", flush=True)

    batches = [words[i:i + 500] for i in range(0, len(words), 500)]
    workers = max(1, min(os.cpu_count() or 2, 12))
    classified = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
        for res in pool.map(_stage1_batch, batches):
            classified.extend(res)

    assert len(classified) == len(words), "Stage 1 count mismatch"
    fin_list = []
    und_list = []
    counts = {"nonfin": 0, "big": 0, "small": 0, "fin": 0, "und": 0}
    for w, kind, box in classified:
        counts[kind] += 1
        if kind == "fin":
            fin_list.append((w, box))
        elif kind == "und":
            und_list.append(w)
    print(
        f"Stage 1 done in {time.time() - t0:.1f}s: "
        f"fin={counts['fin']}, nonfin={counts['nonfin']}, big={counts['big']}, "
        f"small={counts['small']}, und={counts['und']}",
        flush=True,
    )

    # Stage 1B: classify the Stage-1 undecided words ONCE using towers.evaluate + towers.approx
    if und_list:
        t1b = time.time()
        und_batches = [und_list[i:i + 150] for i in range(0, len(und_list), 150)]
        und_next = []
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
            for res in pool.map(_stage1b_towers_batch, und_batches):
                for w, kind, box in res:
                    counts["und"] -= 1
                    counts[kind] += 1
                    if kind == "fin":
                        fin_list.append((w, box))
                    elif kind == "und":
                        und_next.append(w)
        und_list = und_next
        print(
            f"Stage 1B (towers.approx) done in {time.time() - t1b:.1f}s: "
            f"fin={counts['fin']}, nonfin={counts['nonfin']}, big={counts['big']}, "
            f"small={counts['small']}, und={counts['und']}",
            flush=True,
        )

    # Load Round 2 records from lib/eml/best-known.json
    best_known = json.loads((REPO / "lib" / "eml" / "best-known.json").read_text(encoding="utf-8"))["programs"]

    # Soundness self-test: verify ZERO witnesses are excluded for their own target!
    print("Running soundness self-test on all 51 census + 17 Round 2 witnesses...", flush=True)
    towers.PHASE = None
    self_test_words = []
    for name, _ka, wa, _ln0, _ks, ws in CENSUS_CONSTANTS:
        self_test_words.append((name, wa))
        if ws and ws != wa:
            self_test_words.append((f"{name}[strict]", ws))
    for key in ROUND2_LOWER_BOUND_KEYS:
        self_test_words.append((f"r2:{key}", best_known[key]))

    for label, w in self_test_words:
        verdict, reason = decide.decide_word(w, w)
        if verdict is True:
            print(f"UNSOUND: witness {label} ({w}) was excluded for itself! ({reason})", flush=True)
            return False
    print(f"Soundness self-test passed: {len(self_test_words)}/{len(self_test_words)} witnesses not excluded.", flush=True)

    # Build Stage 2 verification jobs:
    #   (A) Every census constant with k_any <= max_k: prove minimal at k_any (upto = k_any - 2, strict=False)
    #   (B) Every census constant whose k_strict differs from k_any (or is None):
    #       if k_strict <= max_k: prove strict minimal at k_strict (upto = k_strict - 2, strict=True)
    #       if k_strict is None: prove strict K >= max_k + 2 (upto = max_k, strict=True)
    #   (C) All 17 Round 2 records: prove K >= max_k + 2 (upto = max_k, strict=False)
    jobs = []
    target_boxes = {}

    def add_job(label, target_word, upto, strict):
        if upto < 1:
            return
        if target_word not in target_boxes:
            target_boxes[target_word] = _target_box(target_word)
        ta, tb, ia, ib = target_boxes[target_word]
        # Candidate words: all `und` with len <= upto + all `fin` overlapping box with len <= upto
        # Note: if |target| == 0 or < 1e-100, small is still excluded (0 < |small| < exp(-10^6));
        # if |target| is between 0 and 1e-100 (none here), we'd also include small.
        assert max(abs(ta), abs(tb), abs(ia), abs(ib)) < 1e90, f"Target {label} too huge for big-filter"
        cands = [w for w in und_list if len(w) <= upto]
        for w, (ra, rb, wa_i, wb_i) in fin_list:
            if len(w) <= upto and not (rb < ta or ra > tb or wb_i < ia or wa_i > ib):
                cands.append(w)
        jobs.append((label, target_word, upto, strict, cands))

    for name, k_any, w_any, ln0_any, k_strict, w_strict in CENSUS_CONSTANTS:
        if k_any <= max_k:
            add_job(f"exact:{name}", w_any, k_any - 2, False)
        if k_strict is not None and k_strict != k_any and k_strict <= max_k:
            add_job(f"strict:{name}", w_strict, k_strict - 2, True)
        elif k_strict is None:
            add_job(f"strict_lb:{name}", w_any, max_k, True)

    for key in ROUND2_LOWER_BOUND_KEYS:
        add_job(f"round2_lb:{key}", best_known[key], max_k, False)

    print(f"Stage 2: running {len(jobs)} unconditional minimality/lower-bound proofs...", flush=True)
    t2 = time.time()
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
        for res in pool.map(_stage2_target, jobs):
            results.append(res)

    all_ok = True
    proved_count = 0
    phase_cert_words = set()
    summary_rows = []
    for name, upto, strict, n_cands, equal, und, phase_used in results:
        ok = (not equal) and (not und)
        if ok:
            proved_count += 1
        else:
            all_ok = False
        for pw in phase_used:
            phase_cert_words.add(pw)
        status = "PROVED" if ok else "OPEN"
        tag = f" [phase:{len(phase_used)}]" if phase_used else ""
        if not ok:
            print(f"  {status:6s} {name:24s} upto={upto:2d} strict={str(strict):5s} cands={n_cands:4d} eq={len(equal)} und={len(und)} {equal[:3]} {und[:3]}", flush=True)
        else:
            print(f"  {status:6s} {name:24s} upto={upto:2d} strict={str(strict):5s} cands={n_cands:4d}{tag}", flush=True)
        summary_rows.append({
            "label": name,
            "upto": upto,
            "strict": strict,
            "stage2_candidates": n_cands,
            "status": status,
            "equal": equal,
            "undecided": und,
            "phase_used": phase_used,
        })

    print(
        f"\nStage 2 done in {time.time() - t2:.1f}s (total {time.time() - t0:.1f}s): "
        f"{proved_count}/{len(jobs)} PROVED. Phase-cert words used: {sorted(phase_cert_words)}",
        flush=True,
    )

    if json_out:
        with open(json_out, "w", encoding="utf-8") as f:
            json.dump(
                {
                    "max_k": max_k,
                    "program_count": len(words),
                    "stage1_counts": counts,
                    "proved": proved_count,
                    "total_jobs": len(jobs),
                    "phase_cert_words": sorted(phase_cert_words),
                    "results": summary_rows,
                },
                f,
                indent=2,
            )
        print(f"Wrote JSON report to {json_out}", flush=True)

    return all_ok


def main():
    args = sys.argv[1:]
    max_k = 23
    json_out = None
    if "--max-k" in args:
        max_k = int(args[args.index("--max-k") + 1])
    if "--json" in args:
        json_out = args[args.index("--json") + 1]
    ok = run_census(max_k=max_k, json_out=json_out)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
