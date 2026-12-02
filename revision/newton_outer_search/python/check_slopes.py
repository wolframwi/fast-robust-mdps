"""Numerical checks of the projection oracles and of the slope formula.

1. Finite-difference check P_a'(theta) = -eta_a(theta) for the high-accuracy
   oracles (KL and Burg) at theta spread over (bmin, pbar^T b).
2. Primal-dual consistency: the primal point recovered from the multiplier is
   a probability vector with b^T p = theta and d(p, pbar) = P(theta).
3. Python ports of the repository projections (algorithms/fast/kl and
   algorithms/fast/burg, same steps and tolerances) to confirm which quantity
   of the repository's dual is the multiplier:
       KL:   eta = alpha_U                          (alpha of the code)
       Burg: eta = alpha_U / (beta - min b)         (alpha in [0,1) of the code)
   (the C++ counterpart is tests in ../cpp/check_multipliers.cpp).

Usage: python check_slopes.py [n_rows_per_setting]
"""

from __future__ import annotations

import math
import sys

import numpy as np

from instances_A import make_payoffs, make_row
from kl_burg_oracles import BurgProjection, KLProjection


# ----------------------------------------------------------------------------
# Ports of the repository projections (for the multiplier mapping only)
# ----------------------------------------------------------------------------

def repo_kl(pbar, b, beta):
    log_pbar = np.log(pbar)
    min_pbar = pbar.min()
    min_b = b.min()
    baseline = float(pbar @ b)
    if baseline <= beta:
        return 0.0, 0.0
    if beta <= min_b:
        raise RuntimeError("infeasible")
    tol_h = 1e-10 * max(1.0, max(abs(beta), abs(baseline)))
    alpha_upper = math.log(1.0 / min_pbar) / (beta - min_b)

    def comp(alpha):
        u = log_pbar - alpha * b
        w = np.exp(u - u.max())
        e = float(w @ b) / w.sum()
        return w / w.sum(), e

    a_lo, a_up = 0.0, alpha_upper
    _, e = comp(a_up)
    if e > beta + tol_h:
        raise RuntimeError("failed to bracket alpha")
    tol_alpha = 1e-12 * max(1.0, alpha_upper)
    while True:
        a = 0.5 * (a_lo + a_up)
        _, e = comp(a)
        h = e - beta
        if abs(h) <= tol_h:
            a_up = a
            break
        if h > 0:
            a_lo = a
        else:
            a_up = a
        if a_up - a_lo <= tol_alpha:
            break
    p, _ = comp(a_up)
    m = p > 0
    obj = float(p[m] @ (np.log(p[m]) - log_pbar[m]))
    return obj, a_up  # multiplier = alpha


def repo_burg(pbar, b, beta):
    min_b = b.min()
    baseline = float(pbar @ b)
    if baseline <= beta:
        return 0.0, 0.0, 0.0
    if beta <= min_b:
        raise RuntimeError("infeasible")
    denom = beta - min_b
    d = (b - beta) / denom
    a_lo, a_up = 0.0, 1.0 - 1e-12

    def psi_prime(alpha):
        return float(pbar @ (d / (1.0 + alpha * d)))

    if psi_prime(a_up) >= 0.0:
        raise RuntimeError("failed to bracket alpha")
    while a_up - a_lo > 1e-10:
        a = 0.5 * (a_lo + a_up)
        if psi_prime(a) > 0.0:
            a_lo = a
        else:
            a_up = a
    p = pbar / (1.0 + a_up * d)
    if abs(p.sum() - 1.0) > 1e-12:
        p = p / p.sum()
    obj = float(pbar @ (np.log(pbar) - np.log(p)))
    return obj, a_up / denom, a_up  # multiplier = alpha/(beta - min b), raw alpha


# ----------------------------------------------------------------------------

def fd_slope(fun, theta, h):
    return (fun(theta + h) - fun(theta - h)) / (2.0 * h)


def main():
    n_rows = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    rng = np.random.default_rng(12345)
    qs = [1e-6, 1e-3, 1e-2, 0.1, 0.5, 0.9, 0.999]
    settings = [("kl", r) for r in ("dirichlet", "smoothed", "sparse")] + [
        ("burg", r) for r in ("dirichlet", "smoothed")]
    print("# Slope and consistency checks (max over rows, payoff models and S)")
    print()
    print("| divergence | rows | q = (theta-bmin)/(mean-bmin) | max rel. err. FD vs -eta (oracle) "
          "| max primal residual | max rel. err. FD vs -eta (repo port) "
          "| max rel. diff. eta (oracle vs repo port) | max rel. err. FD vs -alpha_raw (repo port) |")
    print("|---|---|---|---|---|---|---|---|")
    worst = {}
    for div, rows in settings:
        for q in qs:
            e_or = e_pr = e_rp = e_mm = 0.0
            e_raw = 0.0
            for _ in range(n_rows):
                S = int(rng.choice([50, 200, 500]))
                payoff = str(rng.choice(["iid", "mdp"]))
                pbar = make_row(rng, S, rows)
                b = make_payoffs(rng, S, 1, payoff)[0]
                pr = KLProjection(pbar, b) if div == "kl" else BurgProjection(pbar, b)
                theta = pr.bmin + q * (pr.mean - pr.bmin)
                h = 1e-4 * min(theta - pr.bmin, pr.mean - theta)
                val, eta = pr.solve(theta)
                fd = fd_slope(lambda x: pr.solve(x)[0], theta, h)
                e_or = max(e_or, abs(fd + eta) / max(eta, 1e-300))
                # primal-dual consistency
                p, _ = pr.primal(theta)
                if div == "kl":
                    sup = pbar > 0
                    bb, pb = b[sup], pbar[sup] / pbar[sup].sum()
                    m = p > 0
                    obj = float(p[m] @ np.log(p[m] / pb[m]))
                else:
                    bb, pb = b, pbar
                    obj = float(pb @ np.log(pb / p))
                res = max(abs(p.sum() - 1.0), abs(float(p @ bb) - theta) / max(1.0, abs(theta)),
                          abs(obj - val) / max(1.0, val))
                e_pr = max(e_pr, res)
                # repository ports (full-support rows only; the repository
                # projections require pbar > 0)
                if rows != "sparse" and q >= 1e-3:
                    hh = 1e-3 * min(theta - pr.bmin, pr.mean - theta)
                    if div == "kl":
                        obj_r, eta_r = repo_kl(pbar, b, theta)
                        fd_r = fd_slope(lambda x: repo_kl(pbar, b, x)[0], theta, hh)
                        raw = eta_r
                    else:
                        obj_r, eta_r, raw = repo_burg(pbar, b, theta)
                        fd_r = fd_slope(lambda x: repo_burg(pbar, b, x)[0], theta, hh)
                    e_rp = max(e_rp, abs(fd_r + eta_r) / max(eta_r, 1e-300))
                    e_mm = max(e_mm, abs(eta_r - eta) / max(eta, 1e-300))
                    e_raw = max(e_raw, abs(fd_r + raw) / max(abs(fd_r), 1e-300))
            rp = f"{e_rp:.1e}" if (rows != "sparse" and q >= 1e-3) else "n/a"
            mm = f"{e_mm:.1e}" if (rows != "sparse" and q >= 1e-3) else "n/a"
            rw = f"{e_raw:.1e}" if (rows != "sparse" and q >= 1e-3) else "n/a"
            print(f"| {div} | {rows} | {q:g} | {e_or:.1e} | {e_pr:.1e} | {rp} | {mm} | {rw} |")
            worst[(div, rows)] = max(worst.get((div, rows), 0.0), e_or)
    print()
    print("Worst FD error of the oracle slope per setting:",
          {f"{k[0]}/{k[1]}": f"{v:.1e}" for k, v in worst.items()})


if __name__ == "__main__":
    main()
