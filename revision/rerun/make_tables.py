#!/usr/bin/env python3
"""LaTeX rows of the result tables of Section 6 and Appendix B (and of the full comparison
with the first-order method) from the JSON written by export_medians.py.

Usage: python3 revision/rerun/make_tables.py [medians.json] [out dir]
       (defaults: tables/medians.json and tables/)
Each output file holds the rows of one tabular environment, from the header line to the final
\\hline \\hline. The first row after a horizontal line starts with \\Tstrut, a strut that keeps
exponents clear of the line (\\newcommand{\\Tstrut}{\\rule{0pt}{2.7ex}}). Times are medians in
seconds (value iteration), microseconds (projections) and milliseconds (Bellman updates).
Value iteration: the median over the instances that the method solved, "---" if it solved
none, and a superscript with the number of solved instances if it solved fewer than all of them.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "tables", "medians.json")
OUT = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, "tables")
D = json.load(open(SRC))

GROUPS = ([("syn", s, 10) for s in range(10, 101, 10)] + [None]
          + [("syn", s, s) for s in range(20, 101, 10)] + [None]
          + [("bench", b, 0) for b in (
              "blackjack", "capacity50", "chain10", "cliffwalking", "forest50", "frozenlake4x4",
              "frozenlake8x8", "gridworld25", "inventory50", "machine20", "openspiel_grid16",
              "perishable50", "riverswim20", "riverswim6", "taxi")])
SET_NAME = {"l1": "L1", "l2": "L2", "kl": "KL", "burg": "Burg"}
METHOD_NAME = {"fast": "Fast", "cplex": "CPLEX", "gurobi": "Gurobi", "mosek": "Mosek",
               "homotopy": "Homotopy", "fom": "FOM"}
NORMS = [("l1", "fast"), ("l1", "cplex"), ("l1", "gurobi"), ("l1", "mosek"),
         ("l1", "homotopy"), ("l2", "fast"), ("l2", "cplex"), ("l2", "gurobi"), ("l2", "mosek")]
DIVS = [("kl", "fast"), ("kl", "mosek"), ("burg", "fast"), ("burg", "mosek")]


def label(g):
    if g[0] == "syn":
        return "synthetic ($S=%d$, $A=%d$)" % (g[1], g[2])
    return g[1].replace("_", "$\\underline{~}$")


def num(x):
    if x is None or (isinstance(x, float) and math.isnan(x)):
        return "---"
    return "{:,.2f}".format(x)


def cell(exp, s, m, g, scale):
    v = D.get("|".join([exp, s, m] + [str(x) for x in g]))
    if v is None:
        return "---"
    if exp == "vi":
        med, k, n, _ = v
        if med is None:
            return "---"
        return num(med) + ("$^{%d}$" % k if k < n else "")
    return num(v * scale)


def table(exp, cols, scale, name):
    lines = ["Instance & " + " & ".join("%s %s" % (SET_NAME[s], METHOD_NAME[m]) for s, m in cols)
             + " \\\\", "\\hline"]
    strut = True  # the next row follows a horizontal line
    for g in GROUPS:
        if g is None:
            lines.append("\\hline")
            strut = True
            continue
        lines.append(("\\Tstrut " if strut else "") + label(g) + " & "
                     + " & ".join(cell(exp, s, m, g, scale) for s, m in cols) + " \\\\")
        strut = False
    lines[-1] += " \\hline \\hline"
    with open(os.path.join(OUT, name), "w") as fh:
        fh.write("\n".join(lines) + "\n")


def sci(x, digits=2):
    if x is None or (isinstance(x, float) and math.isnan(x)):
        return "---"
    if x == 0:
        return "0"
    e = int(math.floor(math.log10(abs(x))))
    mant = x / 10 ** e
    if round(mant, digits - 1) >= 10:
        mant, e = mant / 10, e + 1
    if e == 0:
        return "$%.*f$" % (digits - 1, mant)
    return "$%.*f \\cdot 10^{%d}$" % (digits - 1, mant, e)


def accuracy_table(name):
    """Maximum absolute deviation from the reference values, per set and method."""
    rows = [("l1", m) for m in ("fast", "cplex", "gurobi", "mosek", "homotopy")]
    rows += [("l2", m) for m in ("fast", "cplex", "gurobi", "mosek", "fom")]
    rows += [("kl", m) for m in ("fast", "mosek", "fom")] + [("burg", m) for m in ("fast", "mosek")]
    lines = ["Ambiguity set & Method & Projection & Residual & Bellman update & Value iteration "
             "\\\\", "\\hline"]
    prev = None
    for s, m in rows:
        if prev is not None and s != prev:
            lines.append("\\hline")
        cells = []
        ref = (s in ("l1", "l2") and m == "fast")
        for exp in ("projection", "bellman"):
            v = D.get("acc_%s|%s|%s" % (exp, s, m))
            cells.append("reference" if ref else (sci(v[0]) if v else ""))
            if exp == "projection":
                # constraint residual b^T p - beta of the primal solutions: measured for the
                # solvers and for our 2-norm projection (the others return no primal point)
                measured = m in ("cplex", "gurobi", "mosek") or (s == "l2" and m == "fast")
                cells.append(sci(max(v[3], 0.0)) if (v and measured) else "")
        a = D["accuracy"].get("%s|%s" % (s, m))
        cells.append(sci(a["max"], 3) if a else "")  # three digits: 0.0099 vs 0.0102
        setname = {"l1": "$\\ell_1$-norm", "l2": "$\\ell_2$-norm", "kl": "KL divergence",
                   "burg": "Burg entropy"}[s] if s != prev else ""
        mname = "First-order" if m == "fom" else METHOD_NAME[m]
        lines.append("%s%s & %s & %s \\\\" % ("\\Tstrut " if s != prev else "", setname, mname,
                                           " & ".join(cells)))
        prev = s
    lines[-1] += " \\hline \\hline"
    with open(os.path.join(OUT, name), "w") as fh:
        fh.write("\n".join(lines) + "\n")


def main():
    os.makedirs(OUT, exist_ok=True)
    table("vi", NORMS, 1.0, "vi_l1_l2.tex")
    table("vi", DIVS, 1.0, "vi_kl_burg.tex")
    table("vi", [("l2", "fast"), ("l2", "fom"), ("kl", "fast"), ("kl", "fom")], 1.0,
          "vi_fom.tex")
    table("projection", [c for c in NORMS if c[1] != "homotopy"], 1.0, "projection_l1_l2.tex")
    table("projection", DIVS, 1.0, "projection_kl_burg.tex")
    table("bellman", NORMS, 1e-3, "bellman_l1_l2.tex")
    table("bellman", DIVS, 1e-3, "bellman_kl_burg.tex")
    accuracy_table("accuracy.tex")
    print("wrote tables to %s" % OUT)


if __name__ == "__main__":
    main()
