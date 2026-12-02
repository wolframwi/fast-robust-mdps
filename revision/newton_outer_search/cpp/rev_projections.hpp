#pragma once

// Multiplier-returning copies of the repository's fast KL and Burg projections.
//
// rev_fast_kl::solve_projection_problem and rev_fast_burg::solve_projection_problem
// are line-by-line copies of algorithms/fast/kl/projection/project.cpp and
// algorithms/fast/burg/projection/project.cpp (same algorithm, same tolerances,
// same allocations), with two additions:
//   * the result also carries `multiplier`, the optimal multiplier eta >= 0 of
//     the constraint b^T p <= beta, so that d objective / d beta = -multiplier:
//       KL:   eta = alpha_U                     (alpha of the code's dual)
//       Burg: eta = alpha_U / (beta - min b)    (alpha in [0,1) of the code's dual)
//   * beta == min b (the lower end L of the outer search) is handled in closed
//     form instead of throwing:
//       KL:   objective = -log(sum_{i: b_i = min b} pbar_i), multiplier = +inf
//       Burg: objective = +inf, multiplier = +inf
// solve_projection_problem_accurate() (declared below) runs the same algorithms with
// tolerances at machine precision; it is used only for references and diagnostics.
// The original files are not modified.

#include <vector>

namespace rev_fast_kl {

struct ProjectionInput {
  std::vector<double> pbar;
  std::vector<double> b;
  double beta = 0.0;
};

struct ProjectionResult {
  std::vector<double> p;
  double objective = 0.0;
  double multiplier = 0.0;
};

ProjectionResult solve_projection_problem(const ProjectionInput& input);

// Same algorithm with the stopping rule tightened to (close to) machine precision:
// no residual test, bisection on alpha until alpha_U - alpha_L <= 4 DBL_EPSILON alpha_U.
// Used only for reference solutions and for the "newton_acc" diagnostic.
ProjectionResult solve_projection_problem_accurate(const ProjectionInput& input);

} // namespace rev_fast_kl

namespace rev_fast_burg {

struct ProjectionInput {
  std::vector<double> pbar;
  std::vector<double> b;
  double beta = 0.0;
};

struct ProjectionResult {
  std::vector<double> p;
  double objective = 0.0;
  double multiplier = 0.0;
};

ProjectionResult solve_projection_problem(const ProjectionInput& input);

// Same algorithm with the stopping rule tightened to (close to) machine precision:
// bisection on alpha in [0, 1 - 1e-15] until alpha_U - alpha_L <= 4 DBL_EPSILON.
// Used only for reference solutions and for the "newton_acc" diagnostic.
ProjectionResult solve_projection_problem_accurate(const ProjectionInput& input);

} // namespace rev_fast_burg
