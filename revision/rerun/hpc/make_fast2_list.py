#!/usr/bin/env python3
"""Write hpc/fast2.list: the manifest ids of all runs of our methods (method "fast":
projection, Bellman and VI experiments), one line per (set, instance) in the order
projection, Bellman, VI. Usage (from revision/rerun): python3 hpc/make_fast2_list.py
"""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
rows = []
with open(os.path.join(HERE, "..", "manifest.tsv")) as fh:
    header = fh.readline().rstrip("\n").split("\t")
    for line in fh:
        j = dict(zip(header, line.rstrip("\n").split("\t")))
        if j["method"] == "fast" and j["experiment"] in ("projection", "bellman", "vi"):
            rows.append(j)
order = {"projection": 0, "bellman": 1, "vi": 2}
groups = {}
for j in rows:
    groups.setdefault((j["set"], j["instance"]), []).append(j)
lines = []
for key in sorted(groups):
    js = sorted(groups[key], key=lambda j: order[j["experiment"]])
    lines.append(",".join(j["id"] for j in js))
with open(os.path.join(HERE, "fast2.list"), "w") as fh:
    fh.write("\n".join(lines) + "\n")
print("runs:", len(rows), "groups:", len(lines),
      "experiments:", {e: sum(1 for j in rows if j["experiment"] == e) for e in order})
