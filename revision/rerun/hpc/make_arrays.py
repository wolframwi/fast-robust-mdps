#!/usr/bin/env python3
"""Split manifest.tsv into PBS job arrays for Imperial's CX3 (revision r1).

short.list: one line per array index, a comma-separated list of manifest ids that run one
  after another on the same node: all projection (or Bellman) runs of one set and instance,
  and the fast and homotopy value iterations of one set and instance.
long.list:  one solver value iteration per line, longest first (24-hour limit).
fom.list:   one first-order run per line (phase 3; written when present in the manifest).
Phase 0 (reference value iterations, untimed) ran on a workstation and is left out.
Usage: python3 make_arrays.py ../manifest.tsv
"""
import collections
import os
import sys

SOLVERS = {"cplex", "gurobi", "mosek"}


def main():
    path = sys.argv[1]
    with open(path) as fh:
        header = fh.readline().rstrip("\n").split("\t")
        jobs = [dict(zip(header, line.rstrip("\n").split("\t"))) for line in fh]
    short = collections.OrderedDict()
    long, fom = [], []
    order = {"fast": 0, "reference": 1, "homotopy": 2, "cplex": 3, "gurobi": 4, "mosek": 5}
    for j in jobs:
        ph = int(j["phase"])
        if ph == 0:
            continue
        tag = os.path.basename(j["out"])
        if j["method"] == "fom":
            fom.append(j)
        elif j["experiment"] == "vi" and j["method"] in SOLVERS:
            long.append(j)
        else:
            key = (j["experiment"], j["set"], tag)
            short.setdefault(key, []).append(j)
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "short.list"), "w") as fh:
        groups = sorted(short.values(), key=lambda g: -max(float(x["priority"]) for x in g))
        for g in groups:
            g.sort(key=lambda x: order.get(x["method"], 9))
            fh.write(",".join(x["id"] for x in g) + "\n")
    with open(os.path.join(here, "long.list"), "w") as fh:
        for j in sorted(long, key=lambda x: -float(x["priority"])):
            fh.write(j["id"] + "\n")
    with open(os.path.join(here, "fom.list"), "w") as fh:
        for j in sorted(fom, key=lambda x: -float(x["priority"])):
            fh.write(j["id"] + "\n")
    print(f"short groups: {len(short)} ({sum(len(g) for g in short.values())} runs); "
          f"long: {len(long)}; fom: {len(fom)}")


if __name__ == "__main__":
    main()
