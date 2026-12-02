#pragma once

#include <functional>
#include <vector>

namespace fast_bellman_cert {

// delta-accurate solution of one projection problem (Section 2 of the revised paper):
// lower <= P(beta) <= upper, upper - lower <= delta, or infinite = true if P(beta) = +inf.
// The lower bound is certified by `multiplier`: P(beta') >= lower - multiplier (beta' - beta).
// The optimal multiplier mu* of the cap lies in [multiplier, multiplier_hi].
struct ProjectionBounds {
  double lower = 0.0;
  double upper = 0.0;
  double multiplier = 0.0;
  double multiplier_hi = 0.0;
  bool infinite = false;
  int iterations = 0;
};

// Projection oracle: delta-accurate bounds on P(beta). The last two arguments are hints
// mu_lo <= mu*(beta) <= mu_hi on the optimal multiplier (0 and +inf if unknown); the oracle
// verifies them before it uses them.
using ProjectionFn = std::function<ProjectionBounds(const std::vector<double>& pbar,
                                                    const std::vector<double>& b,
                                                    double beta, double delta,
                                                    double mu_lo, double mu_hi)>;

struct Input {
  int n_states = 0;
  int n_actions = 0;
  double discount = 0.0;
  double kappa = 0.0;
  double epsilon = 1e-6;  // accuracy of the Bellman iterate
  double rbar = 0.0;      // Rbar = max reward / (1 - discount), rewards >= 0
  bool support_lower_bound = false;  // KL: lower end of the bracket over supp(pbar_a)
  const std::vector<double>* v = nullptr;
  const double* rewards = nullptr;      // size A*S, order (a, s')
  const double* transitions = nullptr;  // size A*S, order (a, s')
};

struct Result {
  double theta = 0.0;
  int iterations = 0;   // bisection steps on theta
  int projections = 0;  // projection problems solved (excluding trivial ones)
};

// Bisection of Theorem 1 with delta = epsilon kappa / (2 A Rbar + A epsilon).
Result solve(const Input& input, const ProjectionFn& projection);

}  // namespace fast_bellman_cert
