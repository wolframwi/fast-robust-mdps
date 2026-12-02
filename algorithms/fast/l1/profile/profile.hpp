#pragma once

#include <vector>

#include "algorithms/fast/profile/profile.hpp"

namespace fast_l1 {

// Projection profile for d(p, pbar) = || diag(sigma) (p - pbar) ||_1 (Theorem 3 of the revised
// paper): Algorithms 1-3 run to completion. The dual objective G(alpha) - beta * alpha of
// problem (9) is maximized over its vertices alpha_k, so the profile is piecewise affine,
// P(beta) = G(alpha_k) - alpha_k * beta on [s_k, s_{k-1}], where s_k is the slope of G to the
// right of alpha_k. Time O(S log S). sigma may be empty (unit weights).
fast_profile::Profile compute_profile(const std::vector<double>& pbar,
                                      const std::vector<double>& b,
                                      const std::vector<double>& sigma);

}  // namespace fast_l1
