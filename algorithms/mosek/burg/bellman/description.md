# Burg Bellman (MOSEK)

This folder implements a robust Bellman update for a Burg ambiguity set using
MOSEK Fusion.

Problem form:
- Minimize t subject to t >= z_a^T p_a for each action a.
- For each action, p_a is a probability simplex vector with pbar_a > 0.
- The Burg budget satisfies sum_i pbar_i * (log pbar_i - log p_i) <= kappa.

Algorithm and formulation:
- Introduce variables s_i >= -log(p_i).
- Enforce (p_i, 1, -s_i) in the primal exponential cone, which encodes
  s_i >= -log(p_i).
- The Burg constraint becomes dot(pbar, s) <= kappa - sum_i pbar_i log(pbar_i),
  where the sums run over all actions and successor states.
- Minimize t with linear constraints and exponential-cone constraints.

MOSEK solves this conic reformulation, which is equivalent to the problem above,
to its default tolerances.
