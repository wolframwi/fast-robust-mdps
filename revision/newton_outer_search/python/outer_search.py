"""Outer searches for theta* = min{theta in [L, U] : H(theta) <= kappa}.

f(theta) = H(theta) - kappa is convex and non-increasing, f(U) = -kappa.

bisection(...)            plain bisection on [L, U]; stops when up - lo <= eps,
                          returns up (as the repository code does).
bisection_count(...)      number of halvings bisection needs on an interval
                          (independent of f), used to emulate the repository
                          bisection on [L, max_a max_i b_ai].
safeguarded_newton(...)   the safeguarded Newton search of the revision note:
    * lo keeps f(lo) > 0 (with value and slope), up keeps f(up) <= 0;
    * Newton lower bound  t_N = lo + f(lo)/(-H'(lo))   (t_N <= theta*),
      chord upper bound   t_C = lo + f(lo)(up-lo)/(f(lo)-f(up))  (theta* <= t_C),
      u = min(up, t_C);
    * stop when u - max(lo, t_N) <= eps and return u;
    * otherwise evaluate at t_N if t_N >= (lo+u)/2, else at (lo+u)/2.
"""

from __future__ import annotations

import math

INF = math.inf


def bisection(H, L, U, kappa, eps):
    lo, up = L, U
    n = 0
    while up - lo > eps:
        mid = 0.5 * (lo + up)
        h, _ = H(mid)
        n += 1
        if h - kappa > 0.0:
            lo = mid
        else:
            up = mid
    return up, n


def bisection_count(L, U, eps):
    n = 0
    length = U - L
    while length > eps:
        length *= 0.5
        n += 1
    return n


def safeguarded_newton(H, L, U, kappa, eps, f_at_L="evaluate", ref=None,
                       ref_tol=1e-12):
    """Safeguarded Newton search.

    f_at_L: "evaluate" -> evaluate H(L) (one H-evaluation, counted);
            "inf"      -> f(L) = +inf is known analytically (Burg), not counted;
            "skip"     -> do not evaluate at L, treat f(L) as +inf (unknown).
    ref:    optional reference theta*; violations of t_N <= theta* <= t_C
            (beyond ref_tol) are counted in the returned stats.
    Returns (theta, n_evals, stats).
    """
    stats = {"newton_steps": 0, "mid_steps": 0, "bound_violations": 0}
    n = 0
    if U - L <= eps:
        return U, n, stats
    if f_at_L == "evaluate":
        h, g = H(L)
        n += 1
        flo, glo = h - kappa, g
        if flo <= 0.0:
            return L, n, stats
    else:
        flo, glo = INF, -INF
    lo = L
    up, fup = U, -kappa
    while True:
        if math.isfinite(flo) and math.isfinite(glo) and glo < 0.0:
            t_n = lo + flo / (-glo)
        else:
            t_n = lo
        if math.isfinite(flo):
            t_c = lo + flo * (up - lo) / (flo - fup)
        else:
            t_c = up
        u = min(up, t_c)
        lb = max(lo, t_n)
        if ref is not None:
            if t_n > ref + ref_tol or u < ref - ref_tol:
                stats["bound_violations"] += 1
        if u - lb <= eps:
            return u, n, stats
        mid = 0.5 * (lo + u)
        if t_n >= mid:
            x = t_n
            stats["newton_steps"] += 1
        else:
            x = mid
            stats["mid_steps"] += 1
        h, g = H(x)
        n += 1
        fx = h - kappa
        if fx > 0.0:
            lo, flo, glo = x, fx, g
        else:
            up, fup = x, fx
