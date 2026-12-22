# Fast Burg projection

**Status.** This file describes `project.{hpp,cpp}`, the routine of the first
submission. The experiments of the revised manuscript use
`certified.{hpp,cpp}` (Proposition 7 and Theorem 7 of the revised manuscript),
which returns an interval of prescribed width that contains the optimal value,
together with a multiplier that certifies the lower end of the interval; see its
header file.

This folder implements the fast Burg projection operator described in
the paper. The goal is

minimize  sum_i pbar_i * (log pbar_i - log p_i)
subject to b^T p <= beta, 1^T p = 1, p > 0,

with pbar strictly positive.

Algorithm overview:
- If pbar^T b <= beta, pbar is feasible and the projection is
  p* = pbar.
- Otherwise solve the 1D dual problem over alpha in [0, 1) via bisection.
  Define d_i = (b_i - beta) / (beta - min(b)) and
  psi'(alpha) = sum_i pbar_i * d_i / (1 + alpha * d_i).
  psi'(alpha) is strictly decreasing and crosses zero in (0, 1).
- Bisection on psi'(alpha) yields alpha*.
- Recover the primal solution in closed form:
  p_i = pbar_i / (1 + alpha* * d_i), followed by a normalization guard.

The objective is computed as the Burg divergence.
