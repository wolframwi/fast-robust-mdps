#!/usr/bin/env python3
"""Export the medians and accuracies of the re-run as JSON (input of make_tables.py and
make_figures.py), using the functions of analyze.py.

Usage: python3 revision/rerun/export_medians.py [out.json]   (default: tables/medians.json)

Keys "exp|set|method|g0|g1|g2", with (g0, g1, g2) = ("syn", S, A) or ("bench", name, 0):
  projection, bellman: median time_us over the instances of the group (per instance, the
                       median over its projections or Bellman samples);
  vi:                  [median seconds over the solved runs, number solved, number of runs,
                        number still running].
"acc_projection|set|method", "acc_bellman|set|method": [max |value - reference|, number of
compared calls, number of failed calls, max constraint residual].
"accuracy" -> "set|method": VI accuracy over the solved runs (status ok/target): max and
median of ||v - v_ref||_inf, their number, the worst instance, the runs above 0.0099
(= lambda / (1 - lambda) * 1e-4 for lambda = 0.99) and the status counts.
"""
import json
import math
import os
import statistics as st
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import analyze as A  # noqa: E402


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "tables", "medians.json")
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    out = {}
    for exp in ("projection", "bellman"):
        for s in A.SETS:
            timing, acc = A.timing_and_accuracy(exp, s)
            if timing is None:
                continue
            for m, groups in timing.items():
                for g, v in groups.items():
                    out["|".join([exp, s, m] + [str(x) for x in g])] = v
            for m, (worst, n, bad, cons) in acc.items():
                # the residual is null where the method returns no primal solution
                out["acc_" + exp + "|" + s + "|" + m] = [
                    worst, n, bad, cons if A.residual_measured(exp, s, m) else None]

    vi = A.vi_tables()
    acc = {}
    for s, methods in vi.items():
        for m, runs in methods.items():
            groups = {}
            for t, v in runs.items():
                groups.setdefault(A.group_of(t), []).append(v)
            for g, vals in groups.items():
                ok = [v[1] for v in vals if v[0] in ("ok", "target")]
                running = sum(1 for v in vals if not v[0])
                out["|".join(["vi", s, m] + [str(x) for x in g])] = [
                    st.median(ok) if ok else None, len(ok), len(vals), running]
            errs = sorted(((v[3], t) for t, v in runs.items()
                           if v[0] in ("ok", "target") and not math.isnan(v[3])), reverse=True)
            stat = {}
            for v in runs.values():
                stat[str(v[0])] = stat.get(str(v[0]), 0) + 1
            acc[s + "|" + m] = {
                "max": errs[0][0] if errs else None,
                "median": st.median([e for e, _ in errs]) if errs else None,
                "n": len(errs),
                "worst": errs[0][1] if errs else None,
                "above": [[t, e] for e, t in errs if e > 0.0099],
                "status": stat,
            }
    out["accuracy"] = acc
    with open(path, "w") as fh:
        json.dump(out, fh, indent=0, sort_keys=True)
    print("wrote %s (%d keys)" % (path, len(out)))


if __name__ == "__main__":
    main()
