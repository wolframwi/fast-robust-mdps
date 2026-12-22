# L2 projection (MOSEK)

This folder implements the projection of a nominal distribution `pbar` onto the
intersection of the probability simplex and a single halfspace, using a
weighted L2 objective. The solver uses the squared L2 form:

minimize  sum_i w_i * (p_i - pbar_i)^2
subject to b^T p <= beta, 1^T p = 1, p >= 0.

Algorithm and formulation:
- The code minimizes t subject to (t, sqrt(w) * (p - pbar)) in the quadratic
  cone and the linear constraints, that is, the unsquared weighted L2 norm, and
  it returns t^2.
- The minimizer matches that of the squared objective because x -> x^2 is
  monotone on [0, infinity).
- MOSEK solves this conic problem to its default tolerances.
- The weights w multiply the squared deviations: for the deviation measure
  sum_i sigma_i^2 (p_i - pbar_i)^2 of the manuscript, pass w_i = sigma_i^2.
