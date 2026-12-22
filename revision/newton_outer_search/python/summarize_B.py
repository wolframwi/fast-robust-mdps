"""Summary tables for experiment B (reads results/B/raw/*.csv, writes Markdown).

Usage: python summarize_B.py ../results/B/raw > ../results/B/summary_B.md
"""

from __future__ import annotations

import glob
import os
import re
import sys

import numpy as np
import pandas as pd

VMODE_ORDER = ["random", "vi0", "vi10", "vinear"]
METHODS = ["code", "bis", "newton", "skipL", "newtonacc"]


def family(inst: str) -> str:
    if "/benchmarks/" in inst:
        return "benchmarks"
    m = re.search(r"S=(\d+)/A=(\d+)", inst)
    S, A = int(m.group(1)), int(m.group(2))
    if S == 10:
        return "synthetic S=A=10"
    return "synthetic A=10" if A == 10 else "synthetic A=S"


def short(inst: str) -> str:
    if "/benchmarks/" in inst:
        return inst.rstrip("/").split("/")[-1]
    m = re.search(r"S=(\d+)/A=(\d+)", inst)
    return f"S={m.group(1)},A={m.group(2)}"


def load(raw_dir: str) -> pd.DataFrame:
    files = sorted(glob.glob(os.path.join(raw_dir, "*.csv")))
    d = pd.concat([pd.read_csv(f) for f in files], ignore_index=True)
    d["family"] = d["instance"].map(family)
    d["name"] = d["instance"].map(short)
    d["vmode"] = pd.Categorical(d["vmode"], VMODE_ORDER, ordered=True)
    tol = d["eps"] * (1 + 1e-6) + 1e-9
    for m in METHODS:
        d[f"{m}_err"] = (d[f"{m}_val"] - d["theta_ref"]).abs()
        d[f"{m}_fail"] = d[f"{m}_err"] > tol
    d["trivial"] = (d["U"] - d["L"]) <= d["eps"]
    d["has_error"] = d["error"].notna() & (d["error"].astype(str).str.len() > 0)
    return d


def agg(g: pd.DataFrame) -> pd.Series:
    o = {"samples": len(g), "trivial %": 100 * g["trivial"].mean()}
    for m in METHODS:
        o[f"evals {m}"] = g[f"{m}_evals"].mean()
    for m in ["code", "newton", "skipL"]:
        o[f"active {m}"] = g[f"{m}_active"].mean()
    for m in METHODS:
        o[f"us {m}"] = g[f"{m}_us"].mean()
    o["evals code/newton"] = g["code_evals"].mean() / max(g["newton_evals"].mean(), 1e-12)
    o["time code/newton"] = g["code_us"].mean() / g["newton_us"].mean()
    o["time code/skipL"] = g["code_us"].mean() / g["skipL_us"].mean()
    o["time bis/newton"] = g["bis_us"].mean() / g["newton_us"].mean()
    nt = g[~g["trivial"]]
    o["median per-update time code/newton"] = (nt["code_us"] / nt["newton_us"]).median()
    o["% updates newton faster than code"] = 100 * (nt["newton_us"] < nt["code_us"]).mean()
    o["fails"] = int(sum(g[f"{m}_fail"].sum() for m in ["code", "bis", "newton", "skipL"]))
    o["fails newton_acc"] = int(g["newtonacc_fail"].sum())
    o["time code/newton_acc"] = g["code_us"].mean() / g["newtonacc_us"].mean()
    o["exceptions"] = int(g["has_error"].sum())
    return pd.Series(o)


def fmt(df: pd.DataFrame, digits=2) -> str:
    df = df.copy()
    for c in df.columns:
        if df[c].dtype.kind == "f":
            df[c] = df[c].map(lambda x: f"{x:.{digits}f}" if np.isfinite(x) else "nan")
    return df.to_markdown()


def main():
    raw = sys.argv[1]
    d = load(raw)
    print("# Experiment B: outer search inside the C++ code (paper instances)")
    print()
    print(f"{len(d)} Bellman updates from {d['instance'].nunique()} instances "
          f"({sorted(d['div'].unique())}); epsilon = {[float(e) for e in sorted(d['eps'].unique())]}; "
          "kappa = 0.005 (moderate.amb).")
    print()
    print("Methods: `code` = unchanged repository bisection (fast_bellman::solve_robust_"
          "bellman_state + unchanged fast_kl/fast_burg projection) on [L, max_a max_i b_ai]; "
          "`bis` = bisection on [L, U], U = max_a b_a^T pbar_a; `newton` = safeguarded Newton "
          "(KL: evaluates f(L); Burg: f(L) = +inf); `skipL` = Newton without the evaluation at L "
          "(KL; = newton for Burg). bis/newton/skipL use line-by-line copies of the repository "
          "projections that also return the multiplier. `evals` = H-evaluations (each = A "
          "projections), `active` = projections with positive value (the inner bisection on "
          "alpha runs; the others return after an O(S) check), `us` = mean wall-clock per "
          "Bellman update (each the median of 3 interleaved repeats), ratios are ratios of "
          "means. `newtonacc` = diagnostic: safeguarded Newton with machine-precision "
          "projections. fails = updates with |theta - theta_ref| > eps (1 + 1e-6) + 1e-9, counted "
          "over code, bis, "
          "newton and skipL (reference: bisection with eps = max(1e-11, 64 DBL_EPSILON max|b|) "
          "and machine-precision projections).")
    print()
    print("## 1. By divergence, value function and instance family")
    print()
    cols = ["samples", "trivial %", "evals code", "evals bis", "evals newton", "evals skipL",
            "active code", "active newton", "active skipL", "us code", "us bis", "us newton",
            "us skipL", "evals code/newton", "time code/newton", "time code/skipL",
            "time bis/newton", "median per-update time code/newton",
            "% updates newton faster than code", "evals newtonacc", "us newtonacc", "time code/newton_acc",
            "fails", "fails newton_acc", "exceptions"]
    t = d.groupby(["div", "vmode", "family"], observed=True).apply(agg, include_groups=False)
    print(fmt(t[cols]))
    print()
    print("## 2. All instances pooled, by divergence and value function")
    print()
    t = d.groupby(["div", "vmode"], observed=True).apply(agg, include_groups=False)
    print(fmt(t[cols]))
    print()
    print("## 3. Synthetic instances by size (pooled over replicates and samples)")
    print()
    cols3 = ["samples", "evals code", "evals newton", "evals skipL", "active code",
             "active newton", "active skipL", "us code", "us newton", "us skipL",
             "time code/newton", "time code/skipL", "median per-update time code/newton"]
    s = d[d["family"] != "benchmarks"].copy()
    s["S_"] = s["S"]
    s["A_"] = s["A"]
    t = s.groupby(["div", "vmode", "S_", "A_"], observed=True).apply(agg, include_groups=False)
    print(fmt(t[cols3]))
    print()
    print("## 4. Benchmark instances")
    print()
    b = d[d["family"] == "benchmarks"]
    t = b.groupby(["div", "vmode", "name"], observed=True).apply(agg, include_groups=False)
    print(fmt(t[["samples", "trivial %"] + cols3[1:]]))
    print()
    print("## 5. Value iteration used for vi10 / vinear (iterations, seconds with the Newton operator)")
    print()
    v = d[d["vmode"].isin(["vinear"])].groupby(["div", "name"], observed=True)[
        ["vi_iters", "vi_seconds"]].first()
    print(fmt(v, 1))
    print()
    print("## 6. Accuracy and exceptions")
    print()
    t = d.groupby(["div", "vmode"], observed=True).apply(lambda g: pd.Series({
        **{f"max err/eps {m}": (g[f"{m}_err"] / g["eps"]).max() for m in METHODS},
        **{f"fails {m}": int(g[f"{m}_fail"].sum()) for m in METHODS},
        "exceptions": int(g["has_error"].sum()),
    }), include_groups=False)
    print(fmt(t, 3))
    errs = d.loc[d["has_error"], "error"].astype(str)
    if len(errs):
        print()
        print("Exception messages (counts):")
        print()
        for msg, n in errs.value_counts().head(20).items():
            print(f"- {n} x `{msg}`")


if __name__ == "__main__":
    main()
