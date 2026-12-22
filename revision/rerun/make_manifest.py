#!/usr/bin/env python3
"""Job manifest for the experiments of the revised manuscript.

One line per job: id, phase, priority, experiment, set, method, instance, amb, out, time
limit (s) and extra arguments. Phases: 0 = high-accuracy reference value iterations;
1 = our methods, homotopy and the reference projections/Bellman updates (quick);
2 = solvers; 3 = first-order method of Grand-Clement and Kroer, which stops at the accuracy
that our value iteration reached on the same instance (needs phases 0 and 1; the lines are
only written once these results exist, so the manifest is generated again for phase 3).
Usage: python3 make_manifest.py [gurobi] > manifest.tsv
"""
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
INST = os.path.join(ROOT, "instances")
RES = os.path.join(ROOT, "revision", "rerun", "results")

METHODS = {
    "projection": {"l1": ["fast", "cplex", "gurobi", "mosek"],
                   "l2": ["fast", "cplex", "gurobi", "mosek"],
                   "kl": ["fast", "mosek", "reference"],
                   "burg": ["fast", "mosek", "reference"]},
    "bellman": {"l1": ["fast", "cplex", "gurobi", "mosek", "homotopy"],
                "l2": ["fast", "cplex", "gurobi", "mosek"],
                "kl": ["fast", "mosek", "reference"],
                "burg": ["fast", "mosek", "reference"]},
    "vi": {"l1": ["fast", "cplex", "gurobi", "mosek", "homotopy"],
           "l2": ["fast", "cplex", "gurobi", "mosek"],
           "kl": ["fast", "mosek"],
           "burg": ["fast", "mosek"]},
}
SOLVERS = {"cplex", "gurobi", "mosek"}


def instances():
    out = []
    syn = os.path.join(INST, "synthetic", "baseline")
    for dirpath, _, files in os.walk(syn):
        if "nominal.mdp" in files:
            m = re.search(r"S=(\d+)/A=(\d+)/rep=(\d+)", dirpath)
            S, A, r = int(m.group(1)), int(m.group(2)), int(m.group(3))
            out.append((f"syn_S{S}_A{A}_r{r}", dirpath, S, A))
    bench = os.path.join(INST, "benchmarks")
    for name in sorted(os.listdir(bench)):
        d = os.path.join(bench, name)
        f = os.path.join(d, "nominal.mdp")
        if os.path.exists(f):
            with open(f) as fh:
                head = fh.read(200).split()
            out.append((name, d, int(head[0]), int(head[1])))
    return sorted(out)


def main():
    exclude = set(sys.argv[1:])  # e.g. "gurobi" to leave out a solver
    rows = []
    jid = 0
    for tag, d, S, A in instances():
        amb = os.path.join(d, "moderate.amb")
        size = float(S) * A * S
        # phase 0: reference value iterations (all sets)
        for st in ["l1", "l2", "kl", "burg"]:
            jid += 1
            rows.append([jid, 0, size, "vi", st, "reference", d, amb,
                         os.path.join(RES, "vi", st, "reference", tag), 86400, ""])
        for exp, sets in METHODS.items():
            for st, methods in sets.items():
                for m in methods:
                    if m in exclude:
                        continue
                    jid += 1
                    if exp == "vi":
                        limit = 86400
                        prio = size * (1000.0 if m in SOLVERS else 1.0)
                    else:
                        limit = 6 * 3600
                        prio = size * (10.0 if m in SOLVERS else 0.1)
                    phase = 2 if m in SOLVERS else 1
                    rows.append([jid, phase, prio, exp, st, m, d, amb,
                                 os.path.join(RES, exp, st, m, tag), limit, ""])
        # phase 3: first-order method of Grand-Clement and Kroer (KL and unit-weight l2), q = 0
        # (fastest in our pilots; the recommended q = 2 needs ~900 epochs of growing length at
        # lambda = 0.99), stopped at the final error of our value iteration on this instance.
        for st in ["kl", "l2"]:
            ref = os.path.join(RES, "vi", st, "reference", tag) + ".v"
            own = os.path.join(RES, "vi", st, "fast", tag) + ".v"
            if not (os.path.exists(ref) and os.path.exists(own)):
                continue
            a = [float(x) for x in open(ref)]
            b = [float(x) for x in open(own)]
            target = max(abs(x - y) for x, y in zip(a, b))
            jid += 1
            rows.append([jid, 3, size, "vi", st, "fom", d, amb,
                         os.path.join(RES, "vi", st, "fom", tag), 86400,
                         f"--ref {ref} --fom-q 0 --fom-target {target:.17g} --tol 0"])
    print("id\tphase\tpriority\texperiment\tset\tmethod\tinstance\tamb\tout\ttime_limit\textra")
    for r in rows:
        print("\t".join(str(x) for x in r))


if __name__ == "__main__":
    main()
