#pragma once

#include <vector>

#include "algorithms/fast/profile/profile.hpp"

namespace fast_bellman_exact {

// Exact robust Bellman iterate of one state (Theorem 2 of the revised paper):
//   theta* = min { theta >= L : H(theta) = sum_a P_a(theta) <= kappa },  L = max_a theta_min_a,
// for piecewise polynomial profiles of degree at most two. A median search over the pooled
// breakpoints locates the piece of H that contains theta*, and theta* is then the smallest root
// of H(theta) = kappa on that piece (one square root if some piece is quadratic).
// Time O(A N + A log N log(A N)) for A profiles with at most N pieces each.
struct Result {
  double theta = 0.0;
  int evaluations = 0;  // evaluations of H
};

Result solve(const std::vector<fast_profile::Profile>& profiles, double kappa);

// H(theta) = sum_a P_a(theta) (+inf if some profile is infinite).
double total(const std::vector<fast_profile::Profile>& profiles, double theta);

}  // namespace fast_bellman_exact
