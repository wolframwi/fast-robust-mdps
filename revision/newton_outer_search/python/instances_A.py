"""Random single-state instances for experiment A.

Rows ("rows"):
  dirichlet : pbar_a ~ Dirichlet(1,...,1) on the full simplex.
  smoothed  : paper-style sparse row (support k = max(2, ceil(0.3 S)) drawn
              uniformly, Dirichlet(1) on the support), then smoothed as in the
              repository's KL/Burg drivers: pbar <- (pbar + 1/(10 S)) / 1.1,
              i.e. (10/11) pbar + (1/11) uniform.
  sparse    : paper-style sparse row without smoothing (KL only).

Payoffs ("payoff"), all in [0, Rbar] with Rbar = 1:
  iid : b_ai ~ U[0, 1] independently.
  mdp : b_ai = (1 - g) r_ai + g u_i with r_ai, u_i ~ U[0, 1], g = 0.99, i.e.
        b = (r + g v) / Rbar for a common value vector v ~ U[0, 1/(1-g)]
        (the structure b_a = r_sa + lambda v of a Bellman update, rescaled).
"""

from __future__ import annotations

import math

import numpy as np


def make_row(rng: np.random.Generator, S: int, rows: str) -> np.ndarray:
    if rows == "dirichlet":
        return rng.dirichlet(np.ones(S))
    k = max(2, math.ceil(0.3 * S))
    sup = rng.choice(S, size=k, replace=False)
    p = np.zeros(S)
    p[sup] = rng.dirichlet(np.ones(k))
    if rows == "sparse":
        return p
    if rows == "smoothed":
        p = p + 1.0 / (10.0 * S)
        return p / p.sum()
    raise ValueError(rows)


def make_payoffs(rng: np.random.Generator, S: int, A: int, payoff: str):
    if payoff == "iid":
        return rng.uniform(0.0, 1.0, size=(A, S))
    if payoff == "mdp":
        g = 0.99
        u = rng.uniform(0.0, 1.0, size=S)
        r = rng.uniform(0.0, 1.0, size=(A, S))
        return (1.0 - g) * r + g * u[None, :]
    raise ValueError(payoff)


def make_instance(seed: int, S: int, A: int, rows: str, payoff: str):
    rng = np.random.default_rng(seed)
    pbar = np.stack([make_row(rng, S, rows) for _ in range(A)])
    b = make_payoffs(rng, S, A, payoff)
    return pbar, b
