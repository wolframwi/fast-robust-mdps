#pragma once

#include <limits>
#include <vector>

#include "algorithms/fast/profile/profile.hpp"

namespace fast_l2 {

// Solution path of the first equation in (11) (Algorithm 4 of the revised paper, tie-aware)
// together with the pieces of the projection profile (Algorithm 5 / Theorem 5) for
// d(p, pbar) = || diag(sigma) (p - pbar) ||_2^2. Time O(S^2). sigma may be empty (unit weights).
struct Path {
  fast_profile::Profile profile;
  // For piece k of the profile (same indexing as profile.lo): the affine function
  // gamma_t(alpha) = m alpha + v (in payoffs shifted by min b) and the number of active indices;
  // the active set of piece k consists of the first n_active[k] entries of `order`.
  std::vector<double> m;
  std::vector<double> v;
  std::vector<int> n_active;
  std::vector<int> order;  // indices in the order in which they become active
  double minb = 0.0;
};

// If stop_beta is finite, the path stops after the piece that contains the cap stop_beta (no
// pieces if stop_beta >= theta_zero); this is all that one projection problem needs.
Path compute_path(const std::vector<double>& pbar,
                  const std::vector<double>& b,
                  const std::vector<double>& sigma,
                  double stop_beta = std::numeric_limits<double>::infinity());

inline fast_profile::Profile compute_profile(const std::vector<double>& pbar,
                                             const std::vector<double>& b,
                                             const std::vector<double>& sigma) {
  return compute_path(pbar, b, sigma).profile;
}

// Optimal value and solution of the projection problem for one cap beta (Algorithm 5).
struct ProjectionSolution {
  double objective = 0.0;
  double alpha = 0.0;
  std::vector<double> p;
  bool feasible = true;
};

ProjectionSolution solve_projection(const std::vector<double>& pbar,
                                    const std::vector<double>& b,
                                    const std::vector<double>& sigma,
                                    double beta);

}  // namespace fast_l2
