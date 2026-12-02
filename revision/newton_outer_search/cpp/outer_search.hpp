#pragma once

// Outer searches over theta for one robust Bellman update (KL / Burg sets):
//   theta* = min{ theta in [L, U] : H(theta) <= kappa },  H(theta) = sum_a P_a(theta),
// with L = max_a min_i b_ai, U = max_a b_a^T pbar_a and b_a = r_sa + lambda v.
//
// bisection():           bisection on [L, U]; stops when up - lo <= epsilon; returns up.
// safeguarded_newton():  lo keeps f(lo) > 0 with value and slope H'(lo) = -sum_a eta_a,
//                        up keeps f(up) <= 0 (initially U, f(U) = -kappa);
//                        t_N = lo + f(lo)/(-H'(lo)) <= theta*, t_C = chord root >= theta*,
//                        u = min(up, t_C); stop when u - max(lo, t_N) <= epsilon and
//                        return u; otherwise evaluate at t_N if t_N >= (lo+u)/2, else
//                        at (lo+u)/2.
// Both use BellmanStateInput of the repository (fields lower_bound/upper_bound are
// ignored; L and U are always computed as above).

#include <functional>
#include <vector>

#include "algorithms/fast/bellman/bellman.hpp"

namespace rev_outer {

struct ProjIn {
  const std::vector<double>* pbar = nullptr;
  const std::vector<double>* b = nullptr;
  double beta = 0.0;
};

struct ProjOut {
  double value = 0.0;
  double multiplier = 0.0;  // eta >= 0 with dP/dbeta = -eta
};

using ProjFn = std::function<ProjOut(const ProjIn&)>;

// What to do at the left end L in the safeguarded Newton search.
enum class AtL {
  Evaluate,       // evaluate H(L) (one counted evaluation); used for KL
  Skip,           // treat f(L) as +inf without evaluating
  InfIfAttained,  // f(L) = +inf if some action with min_i b_ai = L has b_a^T pbar_a > L
                  // (always true for Burg); otherwise evaluate
};

struct Stats {
  int evals = 0;        // H-evaluations (each = A projection calls)
  int projections = 0;  // projection calls
  int newton_steps = 0;
  int mid_steps = 0;
  double L = 0.0;
  double U = 0.0;
};

double bisection(const fast_bellman::BellmanStateInput& in, const ProjFn& proj, Stats* st);

double safeguarded_newton(const fast_bellman::BellmanStateInput& in, const ProjFn& proj,
                          AtL mode, Stats* st);

}  // namespace rev_outer
