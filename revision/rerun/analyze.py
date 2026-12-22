#!/usr/bin/env python3
"""Medians and accuracies for Section 6 and Appendix B of the revised manuscript.

Reads revision/rerun/results/{projection,bellman,vi}/<set>/<method>/<instance>.* and writes
the text summary revision/rerun/tables/summary.txt (export_medians.py and make_tables.py
produce the JSON file and the LaTeX rows from the same functions). Aggregation as in the paper:
per instance, the median over its projections (S*A) or Bellman samples (100); for synthetic
instances, the median over the 10 replications of each (S, A); value iteration: one run per
instance, median over the replications that the method solved ("---" if none), as in the
submitted paper. Accuracy: maximum absolute deviation from the reference
(our exact values for l1/l2, high-accuracy certified values for KL/Burg).
Usage: python3 revision/rerun/analyze.py
"""
import glob
import math
import os
import re
import statistics as st
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
OUT = os.path.join(HERE, "tables")
SETS = ["l1", "l2", "kl", "burg"]
NAN = float("nan")


def group_of(tag):
    m = re.match(r"syn_S(\d+)_A(\d+)_r(\d+)", tag)
    if m:
        return ("syn", int(m.group(1)), int(m.group(2)))
    return ("bench", tag, 0)


def read_tsv(path):
    rows = []
    with open(path) as fh:
        header = None
        for line in fh:
            if line.startswith("#"):
                continue
            parts = line.rstrip("\n").split("\t")
            if header is None:
                header = parts
            else:
                rows.append(dict(zip(header, parts)))
    return rows


def fnum(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return NAN


def read_summary(path):
    d = {}
    with open(path) as fh:
        for line in fh:
            if "=" in line and not line.startswith("#"):
                k, v = line.strip().split("=", 1)
                d[k] = v
    return d


def per_instance_rows(exp, s):
    """{method: {tag: rows}} for the projection and Bellman experiments."""
    out = {}
    for path in glob.glob(os.path.join(RES, exp, s, "*", "*.tsv")):
        method = path.split(os.sep)[-2]
        tag = os.path.basename(path)[:-4]
        out.setdefault(method, {})[tag] = read_tsv(path)
    return out


def median_ok(values):
    vals = [v for v in values if not math.isnan(v)]
    return st.median(vals) if vals else NAN


def summarize_timing(data):
    """{method: {group: median over instances of the per-instance median time}}."""
    res = {}
    for method, insts in data.items():
        per_group = {}
        for tag, rows in insts.items():
            times = [fnum(r["time_us"]) for r in rows if r.get("status") == "ok"]
            if not times:
                continue
            per_group.setdefault(group_of(tag), []).append(st.median(times))
        res[method] = {g: st.median(v) for g, v in per_group.items()}
    return res


def accuracy(data, ref_method):
    """{method: (max |value - reference|, number of compared values, number of failed runs,
    max constraint residual)} over all instances."""
    ref = data.get(ref_method, {})
    res = {}
    for method, insts in data.items():
        worst, n, bad, cons = 0.0, 0, 0, 0.0
        for tag, rows in insts.items():
            if tag not in ref:
                continue
            for r, q in zip(rows, ref[tag]):
                if r.get("status") != "ok" or q.get("status") != "ok":
                    bad += r.get("status") != "ok"
                    continue
                v, w = fnum(r["value"]), fnum(q["value"])
                if math.isnan(v) or math.isnan(w):
                    continue
                worst = max(worst, abs(v - w))
                n += 1
                c = fnum(r.get("cons_res"))
                if not math.isnan(c):
                    cons = max(cons, c)
        res[method] = (worst, n, bad, cons)
    return res


SOLVERS = ("cplex", "gurobi", "mosek")


def residual_measured(exp, s, method):
    """The constraint residual b^T p - beta is measured only where a method returns a primal
    solution of the projection problem: for the solvers and for our 2-norm projection."""
    return exp == "projection" and (method in SOLVERS or (s == "l2" and method == "fast"))


def projection_summary(s):
    """{method: {tag: row}} from results/projection_summary.tsv (summarize_projections.py)."""
    path = os.path.join(RES, "projection_summary.tsv")
    out = {}
    if os.path.exists(path):
        for r in read_tsv(path):
            if r["set"] == s:
                out.setdefault(r["method"], {})[r["instance"]] = r
    return out


def timing_and_accuracy(exp, s):
    """Timing medians and accuracy of one experiment and set: from the per-call files, or, for
    the projection experiment of the archived results, from results/projection_summary.tsv."""
    data = per_instance_rows(exp, s)
    ref = "reference" if s in ("kl", "burg") else "fast"
    if data:
        return summarize_timing(data), accuracy(data, ref)
    summ = projection_summary(s) if exp == "projection" else {}
    if not summ:
        return None, None
    timing, acc = {}, {}
    for method, insts in summ.items():
        per_group = {}
        worst, n, bad, cons = 0.0, 0, 0, 0.0
        for tag, r in insts.items():
            t = fnum(r["median_time_us"])
            if not math.isnan(t):
                per_group.setdefault(group_of(tag), []).append(t)
            if r["has_ref"] == "1":
                worst = max(worst, fnum(r["max_dev"]))
                n += int(r["n_compared"])
                bad += int(r["n_bad"])
                cons = max(cons, fnum(r["max_cons"]))
        timing[method] = {g: st.median(v) for g, v in per_group.items()}
        acc[method] = (worst, n, bad, cons)
    return timing, acc


def vi_tables():
    res = {}
    for s in SETS:
        res[s] = {}
        for path in glob.glob(os.path.join(RES, "vi", s, "*", "*.summary")):
            method = path.split(os.sep)[-2]
            tag = os.path.basename(path)[:-8]
            d = read_summary(path)
            ref_v = os.path.join(RES, "vi", s, "reference", tag + ".v")
            own_v = path[:-8] + ".v"
            err = NAN
            if os.path.exists(ref_v) and os.path.exists(own_v):
                a = [float(x) for x in open(ref_v)]
                b = [float(x) for x in open(own_v)]
                if len(a) == len(b) and a:
                    err = max(abs(x - y) for x, y in zip(a, b))
            res[s].setdefault(method, {})[tag] = (d.get("status"), fnum(d.get("seconds")),
                                                  int(d.get("iterations", "0") or 0), err)
    return res


def main():
    os.makedirs(OUT, exist_ok=True)
    lines = []
    for exp in ["projection", "bellman"]:
        for s in SETS:
            timing, acc = timing_and_accuracy(exp, s)
            if timing is None:
                continue
            lines.append(f"== {exp} {s}")
            groups = sorted({g for m in timing.values() for g in m}, key=str)
            methods = sorted(timing)
            lines.append("group\t" + "\t".join(methods))
            for g in groups:
                lines.append(str(g) + "\t" + "\t".join(
                    f"{timing[m].get(g, NAN):.4g}" for m in methods))
            for m in methods:
                worst, n, bad, cons = acc.get(m, (NAN, 0, 0, NAN))
                residual = (f", max constraint residual={cons:.3g}"
                            if residual_measured(exp, s, m) else "")
                lines.append(f"accuracy {m}: max|value-ref|={worst:.3g} over {n} "
                             f"(errors {bad}){residual}")
    vi = vi_tables()
    for s, methods in vi.items():
        if not methods:
            continue
        lines.append(f"== vi {s}")
        names = sorted(methods)
        groups = sorted({group_of(t) for m in methods.values() for t in m}, key=str)
        lines.append("group\t" + "\t".join(names))
        for g in groups:
            cells = []
            for m in names:
                vals = [v for t, v in methods[m].items() if group_of(t) == g]
                ok = [v[1] for v in vals if v[0] in ("ok", "target")]
                # Rule of the submitted paper (tests/runtime/value-iteration/table_summary_*.py):
                # the median over the instances that the method solved (solver errors and
                # timeouts are left out); "---" only if it solved none. "(k/n)" marks groups
                # in which only k of the n instances were solved.
                if ok:
                    cells.append(f"{st.median(ok):.4g}" +
                                 (f" ({len(ok)}/{len(vals)})" if len(ok) < len(vals) else ""))
                else:
                    cells.append("---" if vals else "")
            lines.append(str(g) + "\t" + "\t".join(cells))
        for m in names:
            # Accuracy over the runs that the method solved (status ok, or target for the
            # first-order method): failed and timed-out runs leave partial value vectors.
            errs = [v[3] for v in methods[m].values()
                    if v[0] in ("ok", "target") and not math.isnan(v[3])]
            stat = {}
            for v in methods[m].values():
                stat[v[0]] = stat.get(v[0], 0) + 1
            lines.append(f"accuracy {m}: max ||v - v_ref|| = {max(errs) if errs else NAN:.3g} "
                         f"over {len(errs)} solved runs, "
                         f"status {dict(sorted(stat.items(), key=lambda kv: str(kv[0])))}")
    text = "\n".join(lines) + "\n"
    with open(os.path.join(OUT, "summary.txt"), "w") as fh:
        fh.write(text)
    sys.stdout.write(text)


if __name__ == "__main__":
    main()
