"""Experiment A: bisection vs safeguarded Newton for the KL/Burg outer search.

For every random single-state instance (A actions, S successor states), every
budget kappa and every target accuracy eps, the script records the number of
H-evaluations (one evaluation = A projections) needed by

  bisect        bisection on [L, U], U = max_a b_a^T pbar_a, stop at length <= eps
  newton        safeguarded Newton (see outer_search.py); for KL it evaluates
                f(L) first (counted); for Burg f(L) = +inf analytically (not counted)
  newton_skipL  (KL only) safeguarded Newton without the evaluation at L
  bisect_code   halvings needed by the repository bisection, whose interval is
                [L, max_a max_i b_ai] (count only; independent of f)
  bisect_paper  halvings needed on the interval [L, Rbar] of Theorem 2 (Rbar = 1)

and checks |theta_returned - theta*| <= eps against a brentq reference
(xtol 1e-15) computed with the same high-accuracy oracle.

Budgets: KL   kappa = c * H(L), c in {0.01, 0.1, 0.5, 0.9}           ("c=..."),
         both kappa = H(L + q (U - L)), q in {0.001, 0.01, 0.1, 0.5, 0.9} ("q=...",
              so that theta* = L + q (U - L); for Burg H(L) = +inf),
         both kappa = 0.005 (the paper's KL/Burg radius)                ("abs=0.005").
Cases with f(L) <= 0 (theta* = L) are skipped.

Usage: python run_experiment_A.py --out ../results/A/raw_A.csv [--workers 24]
"""

from __future__ import annotations

import argparse
import csv
import math
import os
import time
from multiprocessing import Pool

import numpy as np
from scipy.optimize import brentq

from instances_A import make_instance
from kl_burg_oracles import BurgProjection, HOracle, KLProjection
from outer_search import bisection, bisection_count, safeguarded_newton

EPS_LIST = [1e-4, 1e-6, 1e-8]
S_LIST = [50, 100, 200, 500]
A_LIST = [2, 5, 10, 20]
ROWS = {"kl": ["dirichlet", "smoothed", "sparse"], "burg": ["dirichlet", "smoothed"]}
PAYOFFS = ["iid", "mdp"]
RBAR = 1.0

FIELDS = ["div", "rows", "payoff", "S", "A", "rep", "budget", "kappa", "L", "U", "U_code",
          "H_L", "theta_ref", "eps",
          "n_bisect", "err_bisect", "n_newton", "err_newton", "newton_steps", "mid_steps",
          "bound_violations", "n_newton_skipL", "err_newton_skipL",
          "n_bisect_code", "n_bisect_paper", "inner_it_bisect", "inner_it_newton",
          "act_bisect", "act_newton", "act_newton_skipL",
          "time_bisect_s", "time_newton_s"]


def build(div, pbar, b):
    cls = KLProjection if div == "kl" else BurgProjection
    return HOracle([cls(pbar[a], b[a]) for a in range(pbar.shape[0])])


def budgets(div, H, L, U):
    out = []
    if div == "kl":
        hl, _ = H(L, count=False)
        for c in (0.01, 0.1, 0.5, 0.9):
            out.append((f"c={c}", c * hl))
    for q in (0.001, 0.01, 0.1, 0.5, 0.9):
        out.append((f"q={q}", H(L + q * (U - L), count=False)[0]))
    out.append(("abs=0.005", 0.005))
    return out


def reference(H, L, U, kappa):
    def f(th):
        return H(th, count=False)[0] - kappa

    a = L
    fa = f(a)
    d = 1e-14
    while not math.isfinite(fa):
        a = L + d * (U - L)
        fa = f(a)
        d *= 10.0
    if fa <= 0.0:
        return a
    return brentq(f, a, U, xtol=1e-15, rtol=1e-15, maxiter=2000)


def run_instance(task):
    div, rows, payoff, S, A, rep = task
    seed = [0 if div == "kl" else 1, ["dirichlet", "smoothed", "sparse"].index(rows),
            PAYOFFS.index(payoff), S, A, rep]
    pbar, b = make_instance(seed, S, A, rows, payoff)
    H = build(div, pbar, b)
    L, U = H.bounds()
    U_code = H.code_upper()
    h_l, _ = H(L, count=False)
    out = []
    for label, kappa in budgets(div, H, L, U):
        if not (h_l - kappa > 0.0):
            continue  # theta* = L, no search needed
        theta_ref = reference(H, L, U, kappa)
        for eps in EPS_LIST:
            row = dict(div=div, rows=rows, payoff=payoff, S=S, A=A, rep=rep, budget=label,
                       kappa=kappa, L=L, U=U, U_code=U_code, H_L=h_l, theta_ref=theta_ref,
                       eps=eps)
            # bisection
            H.count = 0
            H.active = 0
            it0 = H.inner_iterations()
            t0 = time.perf_counter()
            th_b, n_b = bisection(H, L, U, kappa, eps)
            row["time_bisect_s"] = time.perf_counter() - t0
            row["inner_it_bisect"] = H.inner_iterations() - it0
            assert n_b == H.count
            row["n_bisect"], row["err_bisect"] = n_b, abs(th_b - theta_ref)
            row["act_bisect"] = H.active
            # safeguarded Newton
            H.count = 0
            H.active = 0
            mode = "evaluate" if div == "kl" else "inf"
            it0 = H.inner_iterations()
            t0 = time.perf_counter()
            th_n, n_n, st = safeguarded_newton(H, L, U, kappa, eps, f_at_L=mode, ref=theta_ref)
            row["time_newton_s"] = time.perf_counter() - t0
            row["inner_it_newton"] = H.inner_iterations() - it0
            assert n_n == H.count
            row["n_newton"], row["err_newton"] = n_n, abs(th_n - theta_ref)
            row["newton_steps"], row["mid_steps"] = st["newton_steps"], st["mid_steps"]
            row["bound_violations"] = st["bound_violations"]
            row["act_newton"] = H.active
            if div == "kl":
                H.count = 0
                H.active = 0
                th_s, n_s, _ = safeguarded_newton(H, L, U, kappa, eps, f_at_L="skip")
                row["n_newton_skipL"], row["err_newton_skipL"] = n_s, abs(th_s - theta_ref)
                row["act_newton_skipL"] = H.active
            else:
                row["n_newton_skipL"], row["err_newton_skipL"] = n_n, row["err_newton"]
                row["act_newton_skipL"] = row["act_newton"]
            row["n_bisect_code"] = bisection_count(L, U_code, eps)
            row["n_bisect_paper"] = bisection_count(L, RBAR, eps)
            out.append(row)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--workers", type=int, default=24)
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--quick", action="store_true", help="tiny smoke test")
    args = ap.parse_args()
    tasks = []
    s_list, a_list, reps = S_LIST, A_LIST, args.reps
    if args.quick:
        s_list, a_list, reps = [50], [2, 5], 1
    for div in ("kl", "burg"):
        for rows in ROWS[div]:
            for payoff in PAYOFFS:
                for S in s_list:
                    for A in a_list:
                        for rep in range(1, reps + 1):
                            tasks.append((div, rows, payoff, S, A, rep))
    tasks.sort(key=lambda t: -t[3] * t[4])
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    t0 = time.time()
    n_rows = 0
    with open(args.out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=FIELDS)
        w.writeheader()
        with Pool(args.workers) as pool:
            for k, rows in enumerate(pool.imap_unordered(run_instance, tasks, chunksize=1)):
                for r in rows:
                    w.writerow(r)
                n_rows += len(rows)
                if (k + 1) % 50 == 0:
                    fh.flush()
                    print(f"{k + 1}/{len(tasks)} instances, {n_rows} rows, "
                          f"{time.time() - t0:.0f}s", flush=True)
    print(f"done: {len(tasks)} instances, {n_rows} rows, {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
