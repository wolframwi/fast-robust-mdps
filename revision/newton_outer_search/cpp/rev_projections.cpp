#include "rev_projections.hpp"

#include <algorithm>
#include <cfloat>
#include <cmath>
#include <limits>
#include <stdexcept>

// ---------------------------------------------------------------------------
// KL: copy of algorithms/fast/kl/projection/project.cpp (+ multiplier, + beta == min b)
// ---------------------------------------------------------------------------
namespace rev_fast_kl {

namespace {

void compute_p_and_expectation(const std::vector<double>& log_pbar,
                               const std::vector<double>& b,
                               double alpha,
                               std::vector<double>& p,
                               double& expectation) {
  const int n = static_cast<int>(log_pbar.size());
  double umax = -std::numeric_limits<double>::infinity();
  for (int i = 0; i < n; ++i) {
    double u = log_pbar[i] - alpha * b[i];
    if (u > umax) umax = u;
  }
  double sumw = 0.0;
  double sumwb = 0.0;
  for (int i = 0; i < n; ++i) {
    double u = log_pbar[i] - alpha * b[i];
    double w = std::exp(u - umax);
    p[i] = w;
    sumw += w;
    sumwb += w * b[i];
  }
  expectation = sumwb / sumw;
  double inv_sumw = 1.0 / sumw;
  for (int i = 0; i < n; ++i) {
    p[i] *= inv_sumw;
  }
}

double kl_divergence(const std::vector<double>& p,
                     const std::vector<double>& log_pbar) {
  const int n = static_cast<int>(p.size());
  double kl = 0.0;
  for (int i = 0; i < n; ++i) {
    if (p[i] > 0.0) {
      kl += p[i] * (std::log(p[i]) - log_pbar[i]);
    }
  }
  return kl;
}

} // namespace

ProjectionResult solve_projection_problem(const ProjectionInput& input) {
  const int n = static_cast<int>(input.pbar.size());
  if (static_cast<int>(input.b.size()) != n) {
    throw std::runtime_error("fast_kl: b and pbar must have the same length");
  }
  if (n == 0) {
    throw std::runtime_error("fast_kl: empty input");
  }

  std::vector<double> log_pbar(n);
  double sum_pbar = 0.0;
  double min_pbar = std::numeric_limits<double>::infinity();
  double min_b = std::numeric_limits<double>::infinity();

  for (int i = 0; i < n; ++i) {
    if (input.pbar[i] <= 0.0) {
      throw std::runtime_error("fast_kl: pbar must be strictly positive");
    }
    log_pbar[i] = std::log(input.pbar[i]);
    sum_pbar += input.pbar[i];
    if (input.pbar[i] < min_pbar) min_pbar = input.pbar[i];
    if (input.b[i] < min_b) min_b = input.b[i];
  }

  if (std::abs(sum_pbar - 1.0) > 1e-8) {
    throw std::runtime_error("fast_kl: pbar must sum to 1");
  }

  double baseline = 0.0;
  for (int i = 0; i < n; ++i) {
    baseline += input.pbar[i] * input.b[i];
  }

  // Case 1: Constraint already satisfied
  if (baseline <= input.beta) {
    ProjectionResult result;
    result.p = input.pbar;
    result.objective = 0.0;
    result.multiplier = 0.0;
    return result;
  }

  // Case 2: beta == min(b) (closed form, added) or infeasible
  if (input.beta <= min_b) {
    if (input.beta == min_b) {
      double mass = 0.0;
      for (int i = 0; i < n; ++i) {
        if (input.b[i] == min_b) mass += input.pbar[i];
      }
      ProjectionResult result;
      result.p.assign(n, 0.0);
      for (int i = 0; i < n; ++i) {
        if (input.b[i] == min_b) result.p[i] = input.pbar[i] / mass;
      }
      result.objective = -std::log(mass);
      result.multiplier = std::numeric_limits<double>::infinity();
      return result;
    }
    throw std::runtime_error("fast_kl: infeasible (beta <= min(b))");
  }

  const double tol_h = 1e-10 * std::max(1.0, std::max(std::abs(input.beta), std::abs(baseline)));
  const double alpha_upper = std::log(1.0 / min_pbar) / (input.beta - min_b);

  double alpha_L = 0.0;
  double alpha_U = alpha_upper;

  std::vector<double> p(n, 0.0);
  double expectation = 0.0;

  compute_p_and_expectation(log_pbar, input.b, alpha_U, p, expectation);
  if (expectation > input.beta + tol_h) {
    throw std::runtime_error("fast_kl: failed to bracket alpha");
  }

  const double tol_alpha = 1e-12 * std::max(1.0, alpha_upper);

  while (true) {
    double alpha = 0.5 * (alpha_L + alpha_U);
    compute_p_and_expectation(log_pbar, input.b, alpha, p, expectation);
    double h = expectation - input.beta;
    if (std::abs(h) <= tol_h) {
      alpha_U = alpha;
      break;
    }
    if (h > 0.0) {
      alpha_L = alpha;
    } else {
      alpha_U = alpha;
    }
    if (alpha_U - alpha_L <= tol_alpha) {
      break;
    }
  }

  compute_p_and_expectation(log_pbar, input.b, alpha_U, p, expectation);

  ProjectionResult result;
  result.p = p;
  result.objective = kl_divergence(result.p, log_pbar);
  result.multiplier = alpha_U;  // added: eta = alpha
  return result;
}

ProjectionResult solve_projection_problem_accurate(const ProjectionInput& input) {
  const int n = static_cast<int>(input.pbar.size());
  if (static_cast<int>(input.b.size()) != n || n == 0) {
    throw std::runtime_error("fast_kl(acc): invalid input");
  }
  std::vector<double> log_pbar(n);
  double min_pbar = std::numeric_limits<double>::infinity();
  double min_b = std::numeric_limits<double>::infinity();
  for (int i = 0; i < n; ++i) {
    if (input.pbar[i] <= 0.0) {
      throw std::runtime_error("fast_kl(acc): pbar must be strictly positive");
    }
    log_pbar[i] = std::log(input.pbar[i]);
    min_pbar = std::min(min_pbar, input.pbar[i]);
    min_b = std::min(min_b, input.b[i]);
  }
  double baseline = 0.0;
  for (int i = 0; i < n; ++i) baseline += input.pbar[i] * input.b[i];
  ProjectionResult result;
  if (baseline <= input.beta) {
    result.p = input.pbar;
    return result;
  }
  if (input.beta <= min_b) {
    if (input.beta == min_b) {
      double mass = 0.0;
      for (int i = 0; i < n; ++i) {
        if (input.b[i] == min_b) mass += input.pbar[i];
      }
      result.objective = -std::log(mass);
      result.multiplier = std::numeric_limits<double>::infinity();
      return result;
    }
    throw std::runtime_error("fast_kl(acc): infeasible (beta <= min(b))");
  }
  double alpha_L = 0.0;
  double alpha_U = std::log(1.0 / min_pbar) / (input.beta - min_b);
  std::vector<double> p(n, 0.0);
  double expectation = 0.0;
  compute_p_and_expectation(log_pbar, input.b, alpha_U, p, expectation);
  for (int k = 0; k < 64 && expectation > input.beta; ++k) {  // guard against rounding
    alpha_L = alpha_U;
    alpha_U *= 2.0;
    compute_p_and_expectation(log_pbar, input.b, alpha_U, p, expectation);
  }
  for (int it = 0; it < 400; ++it) {
    const double alpha = 0.5 * (alpha_L + alpha_U);
    if (!(alpha > alpha_L && alpha < alpha_U)) break;
    compute_p_and_expectation(log_pbar, input.b, alpha, p, expectation);
    if (expectation - input.beta > 0.0) {
      alpha_L = alpha;
    } else {
      alpha_U = alpha;
    }
    if (alpha_U - alpha_L <= 4.0 * DBL_EPSILON * alpha_U) break;
  }
  compute_p_and_expectation(log_pbar, input.b, alpha_U, p, expectation);
  result.p = p;
  result.objective = kl_divergence(result.p, log_pbar);
  result.multiplier = alpha_U;
  return result;
}

} // namespace rev_fast_kl

// ---------------------------------------------------------------------------
// Burg: copy of algorithms/fast/burg/projection/project.cpp (+ multiplier, + beta == min b)
// ---------------------------------------------------------------------------
namespace rev_fast_burg {

namespace {

double burg_divergence(const std::vector<double>& p,
                       const std::vector<double>& pbar,
                       const std::vector<double>& log_pbar) {
  const int n = static_cast<int>(p.size());
  double div = 0.0;
  for (int i = 0; i < n; ++i) {
    div += pbar[i] * (log_pbar[i] - std::log(p[i]));
  }
  return div;
}

} // namespace

ProjectionResult solve_projection_problem(const ProjectionInput& input) {
  const int n = static_cast<int>(input.pbar.size());
  if (static_cast<int>(input.b.size()) != n) {
    throw std::runtime_error("fast_burg: b and pbar must have the same length");
  }
  if (n == 0) {
    throw std::runtime_error("fast_burg: empty input");
  }

  std::vector<double> log_pbar(n, 0.0);
  double sum_pbar = 0.0;
  double min_b = std::numeric_limits<double>::infinity();
  for (int i = 0; i < n; ++i) {
    if (input.pbar[i] <= 0.0) {
      throw std::runtime_error("fast_burg: pbar must be strictly positive");
    }
    log_pbar[i] = std::log(input.pbar[i]);
    sum_pbar += input.pbar[i];
    min_b = std::min(min_b, input.b[i]);
  }
  if (std::abs(sum_pbar - 1.0) > 1e-8) {
    throw std::runtime_error("fast_burg: pbar must sum to 1");
  }

  double baseline = 0.0;
  for (int i = 0; i < n; ++i) {
    baseline += input.pbar[i] * input.b[i];
  }
  if (baseline <= input.beta) {
    ProjectionResult result;
    result.p = input.pbar;
    result.objective = 0.0;
    result.multiplier = 0.0;
    return result;
  }

  if (input.beta <= min_b) {
    if (input.beta == min_b) {  // added: the projection value is +inf at beta = min b
      ProjectionResult result;
      result.objective = std::numeric_limits<double>::infinity();
      result.multiplier = std::numeric_limits<double>::infinity();
      return result;
    }
    throw std::runtime_error("fast_burg: infeasible (beta <= min(b))");
  }

  const double tol = 1e-10;
  const double eps_dom = 1e-12;
  const double denom = input.beta - min_b;

  std::vector<double> d(n, 0.0);
  for (int i = 0; i < n; ++i) {
    d[i] = (input.b[i] - input.beta) / denom;
  }

  double alpha_L = 0.0;
  double alpha_U = 1.0 - eps_dom;

  auto psi_prime = [&](double alpha) {
    double value = 0.0;
    for (int i = 0; i < n; ++i) {
      double denom_i = 1.0 + alpha * d[i];
      if (denom_i <= 0.0) {
        throw std::runtime_error("fast_burg: invalid denominator in psi_prime");
      }
      value += input.pbar[i] * (d[i] / denom_i);
    }
    return value;
  };

  double psi_L = psi_prime(alpha_L);
  double psi_U = psi_prime(alpha_U);
  if (psi_L <= 0.0) {
    throw std::runtime_error("fast_burg: expected positive derivative at alpha=0");
  }
  if (psi_U >= 0.0) {
    throw std::runtime_error("fast_burg: failed to bracket alpha");
  }

  while (alpha_U - alpha_L > tol) {
    double alpha = 0.5 * (alpha_L + alpha_U);
    double val = psi_prime(alpha);
    if (val > 0.0) {
      alpha_L = alpha;
    } else {
      alpha_U = alpha;
    }
  }

  std::vector<double> p(n, 0.0);
  double sum_p = 0.0;
  for (int i = 0; i < n; ++i) {
    double denom_i = 1.0 + alpha_U * d[i];
    if (denom_i <= 0.0) {
      throw std::runtime_error("fast_burg: invalid denominator");
    }
    p[i] = input.pbar[i] / denom_i;
    sum_p += p[i];
  }
  if (sum_p <= 0.0) {
    throw std::runtime_error("fast_burg: invalid normalization");
  }
  if (std::abs(sum_p - 1.0) > 1e-12) {
    for (int i = 0; i < n; ++i) {
      p[i] /= sum_p;
    }
  }

  ProjectionResult result;
  result.p = std::move(p);
  result.objective = burg_divergence(result.p, input.pbar, log_pbar);
  result.multiplier = alpha_U / denom;  // added: eta = alpha / (beta - min b)
  return result;
}

ProjectionResult solve_projection_problem_accurate(const ProjectionInput& input) {
  const int n = static_cast<int>(input.pbar.size());
  if (static_cast<int>(input.b.size()) != n || n == 0) {
    throw std::runtime_error("fast_burg(acc): invalid input");
  }
  std::vector<double> log_pbar(n, 0.0);
  double min_b = std::numeric_limits<double>::infinity();
  for (int i = 0; i < n; ++i) {
    if (input.pbar[i] <= 0.0) {
      throw std::runtime_error("fast_burg(acc): pbar must be strictly positive");
    }
    log_pbar[i] = std::log(input.pbar[i]);
    min_b = std::min(min_b, input.b[i]);
  }
  double baseline = 0.0;
  for (int i = 0; i < n; ++i) baseline += input.pbar[i] * input.b[i];
  ProjectionResult result;
  if (baseline <= input.beta) {
    result.p = input.pbar;
    return result;
  }
  if (input.beta <= min_b) {
    if (input.beta == min_b) {
      result.objective = std::numeric_limits<double>::infinity();
      result.multiplier = std::numeric_limits<double>::infinity();
      return result;
    }
    throw std::runtime_error("fast_burg(acc): infeasible (beta <= min(b))");
  }
  const double denom = input.beta - min_b;
  std::vector<double> d(n, 0.0);
  for (int i = 0; i < n; ++i) d[i] = (input.b[i] - input.beta) / denom;
  auto psi_prime = [&](double alpha) {
    double value = 0.0;
    for (int i = 0; i < n; ++i) value += input.pbar[i] * (d[i] / (1.0 + alpha * d[i]));
    return value;
  };
  double alpha_L = 0.0;
  double alpha_U = 1.0 - 1e-15;
  if (psi_prime(alpha_U) >= 0.0) {
    throw std::runtime_error("fast_burg(acc): failed to bracket alpha");
  }
  for (int it = 0; it < 400 && alpha_U - alpha_L > 4.0 * DBL_EPSILON; ++it) {
    const double alpha = 0.5 * (alpha_L + alpha_U);
    if (psi_prime(alpha) > 0.0) {
      alpha_L = alpha;
    } else {
      alpha_U = alpha;
    }
  }
  std::vector<double> p(n, 0.0);
  double sum_p = 0.0;
  for (int i = 0; i < n; ++i) {
    p[i] = input.pbar[i] / (1.0 + alpha_U * d[i]);
    sum_p += p[i];
  }
  for (int i = 0; i < n; ++i) p[i] /= sum_p;
  result.p = std::move(p);
  result.objective = burg_divergence(result.p, input.pbar, log_pbar);
  result.multiplier = alpha_U / denom;
  return result;
}

} // namespace rev_fast_burg
