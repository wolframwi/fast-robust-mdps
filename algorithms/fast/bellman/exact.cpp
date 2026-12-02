#include "exact.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>

namespace fast_bellman_exact {

namespace {
constexpr double kInf = std::numeric_limits<double>::infinity();
}

double total(const std::vector<fast_profile::Profile>& profiles, double theta) {
  double h = 0.0;
  for (const auto& p : profiles) {
    h += p.eval(theta);
    if (!std::isfinite(h)) return kInf;
  }
  return h;
}

Result solve(const std::vector<fast_profile::Profile>& profiles, double kappa) {
  if (profiles.empty()) throw std::runtime_error("fast_bellman_exact: no actions");
  Result res;
  double L = -kInf, U = -kInf;
  for (const auto& p : profiles) {
    L = std::max(L, p.theta_min);
    U = std::max(U, p.theta_zero);
  }
  if (U < L) U = L;

  double hL = total(profiles, L);
  ++res.evaluations;
  if (hL <= kappa) {
    res.theta = L;
    return res;
  }

  // Pooled breakpoints strictly between L and U (buffers reused across calls).
  thread_local std::vector<double> cand, next;
  cand.clear();
  for (const auto& p : profiles) {
    for (int k = 1; k < p.num_pieces(); ++k) {
      if (p.lo[k] > L && p.lo[k] < U) cand.push_back(p.lo[k]);
    }
    if (p.theta_zero > L && p.theta_zero < U) cand.push_back(p.theta_zero);
  }

  double lo = L, hi = U;  // invariant: H(lo) > kappa >= H(hi), H(U) = 0
  while (!cand.empty()) {
    const size_t mid = cand.size() / 2;
    std::nth_element(cand.begin(), cand.begin() + static_cast<long>(mid), cand.end());
    const double beta = cand[mid];
    const double h = total(profiles, beta);
    ++res.evaluations;
    next.clear();
    if (h > kappa) {
      lo = beta;
      for (double x : cand) if (x > beta) next.push_back(x);
    } else {
      hi = beta;
      for (double x : cand) if (x < beta) next.push_back(x);
    }
    cand.swap(next);
  }

  // H coincides with one polynomial on (lo, hi]: expand all profiles at lo.
  double h0 = 0.0, h1 = 0.0, h2 = 0.0;
  for (const auto& p : profiles) {
    double a0, a1, a2;
    p.expand_right(lo, &a0, &a1, &a2);
    h0 += a0;
    h1 += a1;
    h2 += a2;
  }
  const double g = h0 - kappa;  // > 0
  const double width = hi - lo;
  double x;
  if (!(g > 0.0)) {
    x = 0.0;
  } else if (h2 > 0.0) {
    double disc = h1 * h1 - 4.0 * h2 * g;
    if (disc < 0.0) disc = 0.0;
    const double denom = -h1 + std::sqrt(disc);
    x = (denom > 0.0) ? (2.0 * g / denom) : width;
  } else {
    x = (h1 < 0.0) ? (g / -h1) : width;
  }
  if (x < 0.0) x = 0.0;
  if (x > width) x = width;
  res.theta = lo + x;
  return res;
}

}  // namespace fast_bellman_exact
