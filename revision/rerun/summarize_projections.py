#!/usr/bin/env python3
"""Summarize the projection experiment per run, so that the archived results stay small.

Usage: python3 revision/rerun/summarize_projections.py [results dir]   (default: results/)
Reads results/projection/<set>/<method>/<instance>.tsv (one row per projection, S * A rows)
and writes results/projection_summary.tsv with one row per run:
  set, method, instance, rows, median_time_us (over the projections with status ok),
  has_ref, n_compared, max_dev, n_bad, max_cons,
where the last four quantities compare every projection with the same projection of the
reference method (our exact algorithms "fast" for l1/l2, "reference" for KL/Burg) exactly as
analyze.accuracy does. analyze.py and export_medians.py use this file when the per-projection
files are absent, and they then produce the same tables. The results archive contains this
summary but not the per-projection files: the script then finds no runs and leaves the summary
as it is.
"""
import math
import os
import statistics as st
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import analyze as A  # noqa: E402


def fmt(x):
    return "%.17g" % x


def main():
    res = sys.argv[1] if len(sys.argv) > 1 else A.RES
    A.RES = res
    out = os.path.join(res, "projection_summary.tsv")
    lines = ["\t".join(["set", "method", "instance", "rows", "median_time_us", "has_ref",
                        "n_compared", "max_dev", "n_bad", "max_cons"])]
    for s in A.SETS:
        data = A.per_instance_rows("projection", s)
        ref = data.get("reference" if s in ("kl", "burg") else "fast", {})
        for method in sorted(data):
            for tag in sorted(data[method]):
                rows = data[method][tag]
                times = [A.fnum(r["time_us"]) for r in rows if r.get("status") == "ok"]
                med = st.median(times) if times else math.nan
                worst, n, bad, cons = 0.0, 0, 0, 0.0
                has_ref = tag in ref
                if has_ref:
                    for r, q in zip(rows, ref[tag]):
                        if r.get("status") != "ok" or q.get("status") != "ok":
                            bad += r.get("status") != "ok"
                            continue
                        v, w = A.fnum(r["value"]), A.fnum(q["value"])
                        if math.isnan(v) or math.isnan(w):
                            continue
                        worst = max(worst, abs(v - w))
                        n += 1
                        c = A.fnum(r.get("cons_res"))
                        if not math.isnan(c):
                            cons = max(cons, c)
                lines.append("\t".join([s, method, tag, str(len(rows)), fmt(med), str(int(has_ref)),
                                        str(n), fmt(worst), str(bad), fmt(cons)]))
    if len(lines) == 1:
        sys.exit("no per-projection files under %s: %s is left unchanged"
                 % (os.path.join(res, "projection"), out))
    with open(out, "w") as fh:
        fh.write("\n".join(lines) + "\n")
    print("wrote %s (%d runs)" % (out, len(lines) - 1))


if __name__ == "__main__":
    main()
