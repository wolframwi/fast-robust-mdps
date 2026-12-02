#include "certified.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>

namespace fast_burg {

namespace {

constexpr double kInf = std::numeric_limits<double>::infinity();

// f'(alpha) = sum_J pbar_i d_i / (1 + alpha d_i).
double derivative(const std::vector<double>& p, const std::vector<double>& d, double alpha) {
  double dv = 0.0;
  for (size_t i = 0; i < p.size(); ++i) {
    const double t = alpha * d[i];
    dv += p[i] * d[i] / (1.0 + t);
  }
  return dv;
}

// f(alpha) = sum_J pbar_i log(1 + alpha d_i).
double value(const std::vector<double>& p, const std::vector<double>& d, double alpha) {
  double fv = 0.0;
  for (size_t i = 0; i < p.size(); ++i) fv += p[i] * std::log1p(alpha * d[i]);
  return fv;
}

}  // namespace

fast_bellman_cert::ProjectionBounds certified_projection(const std::vector<double>& pbar,
                                                         const std::vector<double>& b,
                                                         double beta, double delta,
                                                         double mu_lo, double mu_hi) {
  fast_bellman_cert::ProjectionBounds out;
  const int n = static_cast<int>(pbar.size());
  if (static_cast<int>(b.size()) != n || n == 0) {
    throw std::runtime_error("fast_burg::certified_projection: invalid dimensions");
  }
  double m = kInf;  // minimum over all components
  for (int i = 0; i < n; ++i) m = std::min(m, b[i]);
  double nominal = 0.0;
  for (int i = 0; i < n; ++i) nominal += pbar[i] * b[i];
  if (beta < m) {
    out.infinite = true;
    out.lower = out.upper = kInf;
    return out;
  }
  if (beta >= nominal) {
    return out;
  }
  const double omega = beta - m;
  if (!(omega > 0.0)) {
    // beta = m < pbar^T b: some nominal mass must move off J \ argmin b, which costs +inf.
    out.infinite = true;
    out.lower = out.upper = kInf;
    return out;
  }
  // Nominal support J and d_i = (b_i - beta) / omega >= -1 (equality iff b_i = m). The buffers
  // are reused across calls, so the bisection of Theorem 1 allocates no memory here.
  thread_local std::vector<double> p, d;
  p.clear();
  d.clear();
  bool min_in_support = false;
  for (int i = 0; i < n; ++i) {
    if (!(pbar[i] > 0.0)) continue;
    p.push_back(pbar[i]);
    d.push_back((b[i] - beta) / omega);
    if (b[i] == m) min_in_support = true;
  }

  if (!min_in_support) {
    const double df1 = derivative(p, d, 1.0);
    if (df1 >= 0.0) {  // f non-decreasing on [0, 1]: alpha* = 1 (Theorem 7, Step 1)
      out.lower = out.upper = value(p, d, 1.0);
      out.multiplier = out.multiplier_hi = 1.0 / omega;
      return out;
    }
  }

  // Bracket [alo, ahi] of the maximizer alpha*, with f'(alo) > 0 and alpha* <= ahi: [0, 1] by
  // default. Hints mu_lo <= mu* <= mu_hi on the multiplier mu = alpha / omega (from other caps,
  // see fast_bellman_cert::solve) narrow it, but only after their signs of f' are verified.
  double alo = 0.0, ahi = 1.0;
  double dflo = derivative(p, d, alo);  // f'(0) = (pbar^T b - beta) / omega > 0
  if (mu_lo > 0.0 && std::isfinite(mu_lo)) {
    const double a = mu_lo * omega;
    if (a > 0.0 && a < 1.0) {
      const double da = derivative(p, d, a);
      if (da > 0.0) {
        alo = a;
        dflo = da;
      }
    }
  }
  if (mu_hi < kInf) {
    const double a = mu_hi * omega;
    if (a > alo && a < ahi && derivative(p, d, a) <= 0.0) ahi = a;
  }

  // Bisection on the sign of f'. The gap of the bounds f(alo) <= P(beta) <= f(alo) + f'(alo)
  // (ahi - alo) needs only f', so f, which takes one logarithm per component, is evaluated once.
  for (int it = 0; it < 400; ++it) {
    out.iterations = it;
    if (std::max(dflo, 0.0) * (ahi - alo) <= delta) break;
    const double mid = 0.5 * (alo + ahi);
    if (!(mid > alo && mid < ahi)) break;
    const double dfm = derivative(p, d, mid);
    if (dfm > 0.0) {
      alo = mid;
      dflo = dfm;
    } else {
      ahi = mid;
    }
  }
  const double flo = value(p, d, alo);
  out.lower = flo;
  out.upper = flo + std::max(dflo, 0.0) * (ahi - alo);
  out.multiplier = alo / omega;
  out.multiplier_hi = ahi / omega;
  return out;
}

std::vector<double> primal_from_multiplier(const std::vector<double>& pbar,
                                           const std::vector<double>& b, double beta,
                                           double alpha) {
  const int n = static_cast<int>(pbar.size());
  double m = kInf;
  for (int i = 0; i < n; ++i) m = std::min(m, b[i]);
  const double omega = beta - m;
  std::vector<double> q(n, 0.0);
  double mass = 0.0;
  int argmin_out = -1;
  for (int i = 0; i < n; ++i) {
    if (pbar[i] > 0.0) {
      const double di = (b[i] - beta) / omega;
      q[i] = pbar[i] / (1.0 + alpha * di);
      mass += q[i];
    } else if (b[i] == m && argmin_out < 0) {
      argmin_out = i;
    }
  }
  if (mass < 1.0 && argmin_out >= 0) {
    q[argmin_out] += 1.0 - mass;  // endpoint case alpha* = 1
  } else if (mass > 0.0) {
    for (int i = 0; i < n; ++i) q[i] /= mass;
  }
  return q;
}

}  // namespace fast_burg
