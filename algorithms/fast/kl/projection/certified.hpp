#pragma once

#include <limits>
#include <vector>

#include "algorithms/fast/bellman/certified.hpp"

namespace fast_kl {

// Certified delta-accurate KL projection (Proposition 6 and Theorem 6 of the revised paper).
// Components with pbar_i = 0 are removed (KL forces p_i = 0). On the nominal support J,
// f(alpha) = -beta alpha - log sum_J pbar_i exp(-alpha b_i) is maximized over alpha >= 0 by
// bisection on the sign of f'; the bracket [alo, ahi] keeps f'(alo) >= 0 and alpha* <= ahi, and
//   f(alo) <= P(beta) <= min{ f(alo) + f'(alo) (ahi - alo), KL(q_ahi || pbar) },
// where q_ahi (proportional to pbar exp(-ahi b)) is feasible. The lower bound is certified by
// the multiplier alo. The bisection stops once the two bounds are within delta. Optional hints
// mu_lo <= alpha* <= mu_hi (valid for this cap) shrink the initial bracket; they are used only
// if f' has the required signs at them.
fast_bellman_cert::ProjectionBounds certified_projection(
    const std::vector<double>& pbar, const std::vector<double>& b, double beta, double delta,
    double mu_lo = 0.0, double mu_hi = std::numeric_limits<double>::infinity());

// Primal solution q_alpha (proportional to pbar exp(-alpha b)) for residual checks.
std::vector<double> primal_from_multiplier(const std::vector<double>& pbar,
                                           const std::vector<double>& b, double alpha);

}  // namespace fast_kl
