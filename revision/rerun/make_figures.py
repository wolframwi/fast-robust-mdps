#!/usr/bin/env python3
"""Figures of Section 6 from the JSON written by export_medians.py: median runtimes of the
projection problems (A = 10) and of the robust Bellman update (A = 10 and A = S) on the
synthetic instances, in the style of the submitted figures.

Usage: python3 revision/rerun/make_figures.py [medians.json] [out dir]
       (defaults: tables/medians.json and figures/); needs matplotlib.
"""
import json
import os
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "tables", "medians.json")
OUT = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, "figures")
D = json.load(open(SRC))
METHODS = {"l1": ["fast", "cplex", "gurobi", "mosek"], "l2": ["fast", "cplex", "gurobi", "mosek"],
           "kl": ["fast", "mosek"], "burg": ["fast", "mosek"]}


def series(exp, s, m, equal):
    pts = []
    for S in range(10, 101, 10):
        v = D.get("|".join([exp, s, m, "syn", str(S), str(S if equal else 10)]))
        if v is not None:
            pts.append((S, v))
    return pts


def plot(exp, s, methods, equal, scale, ylabel, title, name):
    fig, ax = plt.subplots(1, 1, figsize=(5, 4))
    for m in methods:
        pts = series(exp, s, m, equal)
        if pts:
            ax.plot([p[0] for p in pts], [p[1] * scale for p in pts], marker="o", label=m)
    ax.legend()
    if title:
        ax.set_title(title)
    ax.set_xlabel("S")
    ax.set_ylabel(ylabel)
    ax.grid(True, alpha=0.3)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, name))
    plt.close(fig)


def main():
    os.makedirs(OUT, exist_ok=True)
    for s, methods in METHODS.items():
        plot("projection", s, methods, False, 1.0, "Median time (us)", "",
             "%s_projection_runtime.pdf" % s)
        bm = methods + (["homotopy"] if s == "l1" else [])
        plot("bellman", s, bm, False, 1e-3, "Median time (ms)", "A=10",
             "%s_bellman_runtime_A10.pdf" % s)
        plot("bellman", s, bm, True, 1e-3, "Median time (ms)", "A=S",
             "%s_bellman_runtime_AS.pdf" % s)
    print("wrote figures to %s" % OUT)


if __name__ == "__main__":
    main()
