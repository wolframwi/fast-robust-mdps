# Fast robust Bellman (projection oracle)

**Status.** This file describes `bellman.{hpp,cpp}`, the routine of the first
submission. The experiments of the revised manuscript use two other routines of
this folder, which their header files document:

- `exact.{hpp,cpp}`: the exact update of Theorem 2 for the norm-based ambiguity
  sets, from the projection profiles in `../profile`, `../l1/profile` and
  `../l2/profile`;
- `certified.{hpp,cpp}`: the bisection of Theorem 1 with the certified
  projections in `../kl/projection/certified.cpp` and
  `../burg/projection/certified.cpp`.

All routines return the value of the update and no policy.

`bellman.{hpp,cpp}` implements a robust Bellman update for a single state using a
projection oracle for the ambiguity set. The update solves

minimize  t
subject to t >= sum_{s'} p_{a}(s') * z_{a}(s')  for each action a,
         sum_{a} D(p_a || pbar_a) <= kappa,
         p_a in simplex,

where z_a(s') = r(s,a,s') + gamma * v(s') and D is the divergence handled by
the projection callback.

Algorithm overview:
- Precompute z_a(s') for each action and derive lower/upper bounds from the
  min/max of z_a.
- Bisection on the scalar threshold theta in [lower, upper].
- For each action, project pbar_a onto {p: z_a^T p <= theta} using the provided
  projection callback; accumulate the projection objective values.
- If the total divergence sum <= kappa, the theta is feasible and the upper
  bound is lowered; otherwise increase the lower bound.

The routine returns the smallest theta within tolerance.
