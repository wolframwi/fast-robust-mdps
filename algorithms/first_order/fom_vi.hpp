#pragma once

#include <ostream>
#include <vector>

// First-order value iteration (FOM-VI) of Grand-Clement and Kroer, "Scalable First-Order
// Methods for Robust MDPs", AAAI 2021 (arXiv 2005.05434v5), Algorithm 1, re-implemented for the
// comparison in the numerical experiments of the revised manuscript.
//
// Robust MDP with rewards r_{s a s'} >= 0 (maximization) and s-rectangular sets
//   KL:        P_s = { (y_a)_a in Delta(S)^A : sum_a KL(y_a || ybar_a) <= budget }          (2.3)
//   Ellipsoid: P_s = { (y_a)_a in Delta(S)^A : sum_a (1/2) ||y_a - ybar_a||_2^2 <= budget }  (2.4)
// At epoch l, every state runs T_l = l^q iterations of the primal-dual algorithm (PDA) of
// Chambolle and Pock on max_x min_y sum_a x_a y_a^T (r_sa + lambda v^l), warm-started from the
// previous epoch, averages the iterates of the epoch with weights omega_t = t^p (global t),
// and sets v^{l+1}_s = sum_a xbar_a ybar_a^T (r_sa + lambda v^l).
// Proximal setups (as in the paper's experiments): KL uses the l1 setup (entropy on Delta(A),
// D_Y = (A/2) sum_a KL, Appendix F); Ellipsoid uses the l2 setup (Euclidean, Appendix D.1).
// Step sizes (Appendix C, E.3, E.4): tau = sqrt(Theta_X / Theta_Y) / L, sigma = 1 / (L^2 tau),
// with Theta_X / Theta_Y = log(A) / (A^2 log(S)) (l1) or 1 / A (l2) and the uniform bound
// L >= L_K over all epochs: L = Rbar (l1) or sqrt(S) Rbar (l2), Rbar = max r / (1 - lambda).
// (The rewards depend on s' here, so they enter the bilinear term, whence Rbar instead of
// lambda r_max / (1 - lambda) in the paper. The paper's printed sigma for the l1 setup swaps
// log A and log S; we use sigma = 1 / (L^2 tau), which satisfies condition (C.2).)
namespace fom_vi {

enum class SetType { KL, Ellipsoid };

struct Params {
  int p = 2;                       // averaging weights omega_t = t^p
  int q = 2;                       // epoch lengths T_l = l^q
  double tolerance = 1e-4;         // stop when ||v^{l+1} - v^l||_inf <= tolerance
  double time_limit = 86400.0;     // seconds (checked after every state)
  long long max_epochs = -1;       // no limit if negative
  const std::vector<double>* v_ref = nullptr;  // optional: track ||v^l - v_ref||_inf
  double target_error = -1.0;      // optional: stop once ||v^l - v_ref||_inf <= target_error
  double prox_tol = 1e-10;         // width of the final bracket of the budget multiplier search
  std::ostream* log = nullptr;
};

struct TracePoint {
  long long epoch = 0;
  long long iterations = 0;  // PDA iterations per state so far
  double seconds = 0.0;
  double max_change = 0.0;
  double err_ref = -1.0;
};

struct Result {
  std::vector<double> v;
  long long epochs = 0;
  long long iterations = 0;
  double seconds = 0.0;
  bool converged = false;
  bool reached_target = false;
  bool timed_out = false;
  std::vector<TracePoint> trace;
};

// rewards and transitions are indexed (s * A + a) * S + s'.
Result solve(int S, int A, double discount, const std::vector<double>& rewards,
             const std::vector<double>& transitions, double budget, SetType type,
             const Params& params);

}  // namespace fom_vi
