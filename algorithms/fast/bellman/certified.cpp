#include "certified.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>

namespace fast_bellman_cert {

namespace {
constexpr double kInf = std::numeric_limits<double>::infinity();
}

Result solve(const Input& in, const ProjectionFn& projection) {
  const int S = in.n_states;
  const int A = in.n_actions;
  if (S <= 0 || A <= 0 || !in.v || !in.rewards || !in.transitions) {
    throw std::runtime_error("fast_bellman_cert: invalid input");
  }
  if (!(in.kappa > 0.0) || !(in.epsilon > 0.0) || !(in.rbar > 0.0)) {
    throw std::runtime_error("fast_bellman_cert: kappa, epsilon and rbar must be positive");
  }
  const std::vector<double>& v = *in.v;

  // Per-action data; the buffers are reused across calls (one call per state and sweep).
  thread_local std::vector<std::vector<double>> b, pbar;
  thread_local std::vector<double> nominal, mu_lo, mu_hi, cur_lo, cur_hi;
  thread_local std::vector<int> evaluated;
  if (static_cast<int>(b.size()) < A) {
    b.resize(A);
    pbar.resize(A);
  }
  nominal.assign(A, 0.0);
  double lo = -kInf;
  double hi = -kInf;
  for (int a = 0; a < A; ++a) {
    b[a].resize(S);
    pbar[a].resize(S);
    double minb = kInf;
    for (int sp = 0; sp < S; ++sp) {
      const int k = a * S + sp;
      b[a][sp] = in.rewards[k] + in.discount * v[sp];
      pbar[a][sp] = in.transitions[k];
      nominal[a] += pbar[a][sp] * b[a][sp];
      if (!in.support_lower_bound || pbar[a][sp] > 0.0) minb = std::min(minb, b[a][sp]);
    }
    lo = std::max(lo, minb);       // R_s(v), over the nominal support for KL
    hi = std::max(hi, nominal[a]);  // H(hi) = 0 (tighter than Rbar, Proposition 1)
  }
  Result res;
  if (hi <= lo) {
    res.theta = lo;
    return res;
  }

  // Multiplier hints. The optimal multiplier mu_a*(theta) of action a is non-increasing in the
  // cap theta (the profile P_a is convex). When the bisection moves hi down to theta, every
  // later cap is smaller, so the lower end of the bracket that the oracle returned at theta
  // remains a lower bound on mu_a*; when lo moves up to theta, the upper end remains an upper
  // bound. The oracle verifies each hint before it uses it, so the hints only save work.
  mu_lo.assign(A, 0.0);
  mu_hi.assign(A, kInf);
  cur_lo.resize(A);
  cur_hi.resize(A);

  const double eps = in.epsilon;
  const double delta = eps * in.kappa / (2.0 * A * in.rbar + A * eps);
  while (true) {
    if (hi - lo <= eps) {
      res.theta = 0.5 * (lo + hi);
      return res;
    }
    const double theta = 0.5 * (lo + hi);
    ++res.iterations;
    double sum_lo = 0.0, sum_hi = 0.0;
    bool infinite = false;
    evaluated.clear();
    for (int a = 0; a < A; ++a) {
      if (theta >= nominal[a]) continue;  // pbar_a is optimal, P = 0
      ProjectionBounds pb = projection(pbar[a], b[a], theta, delta, mu_lo[a], mu_hi[a]);
      ++res.projections;
      if (pb.infinite) {
        infinite = true;
        break;
      }
      cur_lo[a] = pb.multiplier;
      cur_hi[a] = pb.multiplier_hi;
      evaluated.push_back(a);
      sum_lo += pb.lower;
      sum_hi += pb.upper;
      if (sum_lo > in.kappa) break;  // the decision below no longer depends on other actions
    }
    if (infinite || sum_lo > in.kappa) {
      lo = theta;
      for (int a : evaluated) mu_hi[a] = std::min(mu_hi[a], cur_hi[a]);
    } else if (sum_hi <= in.kappa) {
      hi = theta;
      for (int a : evaluated) mu_lo[a] = std::max(mu_lo[a], cur_lo[a]);
    } else {
      res.theta = theta;  // sum_lo <= kappa < sum_hi: theta is epsilon-accurate (Theorem 1)
      return res;
    }
  }
}

}  // namespace fast_bellman_cert
