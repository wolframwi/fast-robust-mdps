#pragma once

#include <limits>
#include <vector>

#include "algorithms/fast/bellman/certified.hpp"

namespace fast_burg {

// Certified delta-accurate Burg projection (Proposition 7 and Theorem 7 of the revised paper).
// Components with pbar_i = 0 are retained: with m = min b over all components and the nominal
// support J, the dual is max_{alpha in [0,1]} f(alpha) = sum_J pbar_i log(1 + alpha d_i),
// d_i = (b_i - beta) / (beta - m). If no index of J attains m, f is finite on [0, 1] and the
// maximizer is 1 when f'(1) >= 0. Otherwise the bisection keeps f'(alo) > 0, alpha* <= ahi and
//   f(alo) <= P(beta) <= f(alo) + f'(alo) (ahi - alo);
// the lower bound is certified by the multiplier alo / (beta - m). Optional hints
// mu_lo <= mu* <= mu_hi on the optimal multiplier mu* (valid for this cap) shrink the initial
// bracket; they are used only if f' has the required signs at them.
fast_bellman_cert::ProjectionBounds certified_projection(
    const std::vector<double>& pbar, const std::vector<double>& b, double beta, double delta,
    double mu_lo = 0.0, double mu_hi = std::numeric_limits<double>::infinity());

// Primal solution for a dual point alpha (for residual checks):
// p_i = pbar_i / (1 + alpha d_i) on J, the remaining mass on argmin b if alpha = 1.
std::vector<double> primal_from_multiplier(const std::vector<double>& pbar,
                                           const std::vector<double>& b, double beta,
                                           double alpha);

}  // namespace fast_burg
