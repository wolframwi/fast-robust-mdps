"""High-accuracy KL / Burg projection oracles that also return the multiplier.

For one action a with nominal row pbar and payoff vector b, the projection at
cap theta is

    P(theta) = min { d(p, pbar) : b^T p <= theta, p in simplex }.

Both oracles return (P(theta), eta(theta)), where eta >= 0 is the optimal
multiplier of the constraint b^T p <= theta.  By the envelope theorem,
P'(theta) = -eta(theta); this is checked numerically in check_slopes.py.

KL (d = sum_i p_i log(p_i / pbar_i)), restricted to supp(pbar):
    P(theta) = max_{alpha >= 0}  -alpha*theta - log sum_i pbar_i exp(-alpha b_i)
    eta = alpha*.
    We write c_i = b_i - bmin >= 0 and t = theta - bmin > 0 (bmin = min over
    the support), so that the optimality condition reads E_alpha[c] = t with
    p(alpha)_i ~ pbar_i exp(-alpha c_i).  Solved by safeguarded Newton in alpha
    (bracket [0, log(1/min pbar)/t] as in the paper, bisection fallback).

Burg (d = sum_i pbar_i log(pbar_i / p_i)), pbar > 0 required:
    P(theta) = max_{0 <= eta < 1/t}  sum_i pbar_i log(1 + eta (b_i - theta)).
    The repository code (algorithms/fast/burg/projection) uses the scaled
    variable alpha = eta * (theta - bmin) in [0, 1) and
    d_i = (b_i - theta)/(theta - bmin), i.e. its multiplier of b^T p <= theta
    is eta = alpha / (theta - bmin).
    To avoid cancellation for alpha -> 1 we solve in s = 1 - alpha in (0, 1]:
        1 + eta (b_i - theta) = D_i(s) / t,   D_i(s) = c_i + s (t - c_i) > 0,
        F(s) = sum_i pbar_i (c_i - t) / D_i(s) = 0   (F increasing in s),
    and return P = sum_i pbar_i log(D_i(s*)/t), eta = (1 - s*)/t.
"""

from __future__ import annotations

import math

import numpy as np

INF = math.inf


class KLProjection:
    """KL projection of one action (support-restricted), with multiplier."""

    kind = "kl"

    def __init__(self, pbar: np.ndarray, b: np.ndarray):
        pbar = np.asarray(pbar, dtype=float)
        b = np.asarray(b, dtype=float)
        sup = pbar > 0.0
        p = pbar[sup]
        p = p / p.sum()
        bs = b[sup]
        self.bmin = float(bs.min())
        self.bmax = float(bs.max())
        self.c = bs - self.bmin
        self.p = p
        self.logp = np.log(p)
        self.mean = float(p @ bs)
        self.cmax = float(self.c.max())
        self.m0 = float(p[self.c == 0.0].sum())
        self.pmin = float(p.min())
        self.n_inner = 0  # inner iterations performed (diagnostics)

    def _moments(self, alpha: float):
        u = self.logp - alpha * self.c
        m = float(u.max())
        w = np.exp(u - m)
        z = float(w.sum())
        e = float(w @ self.c) / z
        d = self.c - e
        v = float(w @ (d * d)) / z
        lse = m + math.log(z)
        return e, v, lse

    def solve(self, theta: float):
        """Return (P(theta), eta(theta))."""
        if theta >= self.mean:
            return 0.0, 0.0
        t = theta - self.bmin
        if t < 0.0:
            return INF, INF
        if t == 0.0:
            return -math.log(self.m0), INF
        lo, hi = 0.0, math.log(1.0 / self.pmin) / t
        # make sure hi brackets the root (paper bound; doubled defensively)
        for _ in range(60):
            e, v, lse = self._moments(hi)
            if e - t <= 0.0:
                break
            lo, hi = hi, 2.0 * hi
        gtol = 1e-15 * max(self.cmax, 1e-300)
        # Newton start: first Newton step from alpha = 0
        var0 = float(self.p @ (self.c - (self.mean - self.bmin)) ** 2)
        a = (self.mean - theta) / var0 if var0 > 0 else 0.5 * (lo + hi)
        if not (lo < a < hi):
            a = 0.5 * (lo + hi)
        for _ in range(300):
            self.n_inner += 1
            e, v, lse = self._moments(a)
            g = e - t  # decreasing in alpha
            if g > 0.0:
                lo = a
            else:
                hi = a
            if abs(g) <= gtol or hi - lo <= 1e-15 * hi:
                break
            an = a + g / v if v > 0.0 else math.nan
            if not (lo < an < hi):
                if lo > 0.0 and hi > 4.0 * lo:
                    an = math.sqrt(lo * hi)
                else:
                    an = 0.5 * (lo + hi)
            if abs(an - a) <= 1e-16 * max(a, 1e-300):
                break
            a = an
        e, v, lse = self._moments(a)
        val = -a * t - lse
        return max(val, 0.0), a

    def primal(self, theta: float):
        """Primal solution p(alpha*) on the support (for checks)."""
        _, a = self.solve(theta)
        u = self.logp - a * self.c
        w = np.exp(u - u.max())
        return w / w.sum(), a


class BurgProjection:
    """Burg-entropy projection of one action (pbar > 0), with multiplier."""

    kind = "burg"

    def __init__(self, pbar: np.ndarray, b: np.ndarray):
        pbar = np.asarray(pbar, dtype=float)
        b = np.asarray(b, dtype=float)
        if np.any(pbar <= 0.0):
            raise ValueError("Burg oracle requires a strictly positive nominal row")
        p = pbar / pbar.sum()
        self.p = p
        self.bmin = float(b.min())
        self.bmax = float(b.max())
        self.c = b - self.bmin
        self.mean = float(p @ b)
        self.cmax = float(self.c.max())
        self.m0 = float(p[self.c == 0.0].sum())
        self.n_inner = 0

    def _F(self, s: float, ct: np.ndarray):
        d = self.c - s * ct  # = c + s (t - c) > 0
        q = self.p / d
        f = float(q @ ct)
        fp = float((q / d) @ (ct * ct))
        return f, fp, d

    def solve(self, theta: float):
        """Return (P(theta), eta(theta))."""
        if theta >= self.mean:
            return 0.0, 0.0
        t = theta - self.bmin
        if t <= 0.0:
            return INF, INF
        ct = self.c - t
        hi = 1.0
        # F(s) <= -m0/s + (1-m0) cmax/t, so this s_lo has F(s_lo) < 0
        lo = 0.5 * self.m0 * t / ((1.0 - self.m0) * self.cmax + self.m0 * t)
        for _ in range(2000):
            f, _, _ = self._F(lo, ct)
            if f < 0.0:
                break
            lo *= 0.5
        # Newton start from s = 1
        f1, fp1, _ = self._F(1.0, ct)
        s = 1.0 - f1 / fp1
        if not (lo < s < hi):
            s = math.sqrt(lo * hi)
        for _ in range(400):
            self.n_inner += 1
            f, fp, d = self._F(s, ct)
            if f > 0.0:
                hi = s
            else:
                lo = s
            scale = float(self.p @ (np.abs(ct) / d))
            if abs(f) <= 1e-15 * scale or hi - lo <= 1e-16 * hi:
                break
            sn = s - f / fp if fp > 0.0 else math.nan
            if not (lo < sn < hi):
                sn = math.sqrt(lo * hi) if hi > 4.0 * lo else 0.5 * (lo + hi)
            if abs(sn - s) <= 1e-16 * s:
                break
            s = sn
        d = self.c - s * ct
        val = float(self.p @ np.log(d / t))
        eta = (1.0 - s) / t
        return max(val, 0.0), eta

    def primal(self, theta: float):
        """Primal solution p_i = pbar_i / (1 + eta (b_i - theta)) (for checks)."""
        _, eta = self.solve(theta)
        t = theta - self.bmin
        s = 1.0 - eta * t
        d = self.c - s * (self.c - t)
        return self.p * t / d, eta


class HOracle:
    """H(theta) = sum_a P_a(theta) and H'(theta) = -sum_a eta_a(theta).

    Every call with count=True is one H-evaluation (= A projections).
    """

    def __init__(self, projections):
        self.projections = list(projections)
        self.count = 0
        self.active = 0  # counted projections with P_a(theta) > 0 (binding constraint)

    @property
    def n_actions(self):
        return len(self.projections)

    def __call__(self, theta: float, count: bool = True):
        if count:
            self.count += 1
        h = 0.0
        eta = 0.0
        for pr in self.projections:
            v, e = pr.solve(theta)
            h += v
            eta += e
            if count and v > 0.0:
                self.active += 1
        return h, -eta

    def bounds(self):
        """L = max_a min_{i in supp} b_ai and U = max_a b_a^T pbar_a."""
        lo = max(pr.bmin for pr in self.projections)
        up = max(pr.mean for pr in self.projections)
        return lo, up

    def code_upper(self):
        """Upper end used by the repository bisection: max_a max_i b_ai."""
        return max(pr.bmax for pr in self.projections)

    def inner_iterations(self):
        return sum(pr.n_inner for pr in self.projections)
