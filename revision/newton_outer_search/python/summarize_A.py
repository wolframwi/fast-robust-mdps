"""Summary tables for experiment A (reads raw_A.csv, writes Markdown).

Usage: python summarize_A.py ../results/A/raw_A.csv > ../results/A/summary_A.md
"""

from __future__ import annotations

import sys

import numpy as np
import pandas as pd

BUDGET_ORDER = ["c=0.01", "c=0.1", "c=0.5", "c=0.9", "q=0.001", "q=0.01", "q=0.1",
                "q=0.5", "q=0.9", "abs=0.005"]


def agg(g: pd.DataFrame) -> pd.Series:
    nb, nn = g["n_bisect"], g["n_newton"]
    ratio = nb / nn.clip(lower=1)
    tol = g["eps_v"] * (1 + 1e-9) + 1e-12
    out = {
        "runs": len(g),
        "bisect med": nb.median(),
        "bisect mean": nb.mean(),
        "bisect max": nb.max(),
        "newton med": nn.median(),
        "newton mean": nn.mean(),
        "newton max": nn.max(),
        "ratio of means": nb.mean() / nn.mean(),
        "median ratio": ratio.median(),
        "min ratio": ratio.min(),
        "% runs ratio>=2": 100.0 * (ratio >= 2).mean(),
        "skipL mean": g["n_newton_skipL"].mean(),
        "active bisect mean": g["act_bisect"].mean(),
        "active newton mean": g["act_newton"].mean(),
        "active skipL mean": g["act_newton_skipL"].mean(),
        "active ratio": g["act_bisect"].mean() / max(g["act_newton"].mean(), 1e-12),
        "code-bisect mean": g["n_bisect_code"].mean(),
        "fail bisect": int((g["err_bisect"] > tol).sum()),
        "fail newton": int((g["err_newton"] > tol).sum()),
        "fail skipL": int((g["err_newton_skipL"] > tol).sum()),
        "bound viol.": int(g["bound_violations"].sum()),
    }
    return pd.Series(out)


def fmt(df: pd.DataFrame) -> str:
    df = df.copy()
    for c in df.columns:
        if df[c].dtype.kind == "f":
            df[c] = df[c].map(lambda x: f"{x:.2f}" if abs(x - round(x)) > 1e-9 else f"{int(round(x))}")
    return df.to_markdown()


def main():
    path = sys.argv[1]
    d = pd.read_csv(path)
    d["budget"] = pd.Categorical(d["budget"], BUDGET_ORDER, ordered=True)
    d["eps_v"] = d["eps"]  # copy: grouping columns are excluded from the groups
    print("# Experiment A: bisection vs safeguarded Newton (H-evaluations per outer search)")
    print()
    print(f"Source: `{path}`; {len(d)} runs = (instance, budget, eps) triples; "
          f"{d.groupby(['div', 'rows', 'payoff', 'S', 'A', 'rep']).ngroups} instances.")
    print()
    print("Columns: `bisect` = bisection on [L, U] with U = max_a b_a^T pbar_a; "
          "`newton` = safeguarded Newton (KL: includes the evaluation of f(L); Burg: "
          "f(L) = +inf, no evaluation); ratio = bisect/newton; `skipL` = Newton without "
          "evaluating f(L) (KL only; equal to newton for Burg); `code-bisect` = halvings of "
          "the repository bisection on [L, max_a max_i b_ai]; fail = |theta - theta*| > "
          "eps (1 + 1e-9) + 1e-12 "
          "against a brentq reference; bound viol. = iterations with t_N > theta* or "
          "u < theta* (tolerance 1e-12).")
    print()
    print("## 1. By divergence and eps (all budgets, sizes, rows, payoffs)")
    print()
    t = d.groupby(["div", "eps"], observed=True).apply(agg, include_groups=False)
    print(fmt(t))
    print()
    print("## 2. By divergence, budget and eps")
    print()
    cols = ["runs", "bisect med", "bisect mean", "newton med", "newton mean", "newton max",
            "ratio of means", "min ratio", "% runs ratio>=2", "skipL mean", "active ratio",
            "fail newton", "bound viol."]
    t = d.groupby(["div", "budget", "eps"], observed=True).apply(agg, include_groups=False)
    print(fmt(t[cols]))
    print()
    print("## 3. By divergence, S and A (eps = 1e-6, all budgets)")
    print()
    cols = ["runs", "bisect med", "bisect mean", "bisect max", "newton med", "newton mean",
            "newton max", "ratio of means", "min ratio", "skipL mean", "active ratio"]
    t = d[np.isclose(d["eps"], 1e-6)].groupby(["div", "S", "A"], observed=True).apply(
        agg, include_groups=False)
    print(fmt(t[cols]))
    print()
    print("## 4. By divergence, rows and payoff model (eps = 1e-6, all budgets)")
    print()
    t = d[np.isclose(d["eps"], 1e-6)].groupby(["div", "rows", "payoff"], observed=True).apply(
        agg, include_groups=False)
    print(fmt(t[cols]))
    print()
    print("## 5. Composition of the Newton evaluations (means; eps = 1e-6)")
    print()
    e = d[np.isclose(d["eps"], 1e-6)]
    t = e.groupby(["div", "budget"], observed=True)[["n_newton", "newton_steps", "mid_steps"]].mean()
    t["eval at L"] = np.where(t.index.get_level_values(0) == "kl", 1, 0)
    print(fmt(t))
    print()
    print("## 6. Accuracy (max |theta - theta*| / eps over all runs)")
    print()
    t = d.groupby(["div", "eps"], observed=True).apply(lambda g: pd.Series({
        "bisect": (g["err_bisect"] / g["eps_v"]).max(),
        "newton": (g["err_newton"] / g["eps_v"]).max(),
        "newton skipL": (g["err_newton_skipL"] / g["eps_v"]).max(),
        "median newton err/eps": (g["err_newton"] / g["eps_v"]).median(),
        "median bisect err/eps": (g["err_bisect"] / g["eps_v"]).median(),
    }), include_groups=False)
    print(t.to_markdown(floatfmt=".3g"))


if __name__ == "__main__":
    main()
