# Burg projection (MOSEK)

This folder implements the Burg projection onto a simplex-halfspace
intersection:

minimize  sum_i pbar_i * (log pbar_i - log p_i)
subject to b^T p <= beta, 1^T p = 1, p > 0,

with pbar strictly positive.

Algorithm and formulation:
- Introduce epigraph variables s_i >= -log(p_i).
- Enforce s_i >= -log(p_i) with exponential-cone constraints
  (p_i, 1, -s_i) in K_exp (the primal exponential cone
  {x : x_1 >= x_2 exp(x_3 / x_2), x_2 > 0}).
- The objective becomes minimize sum_i pbar_i * s_i with linear constraints
  on p.
