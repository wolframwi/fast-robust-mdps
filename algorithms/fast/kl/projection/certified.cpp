#include "certified.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>

namespace fast_kl {

namespace {

constexpr double kInf = std::numeric_limits<double>::infinity();

// On the nominal support, with payoffs bs = b - min_J b >= 0 and betas = beta - min_J b:
//   f(alpha) = -betas alpha - log Z(alpha),  Z(alpha) = sum_J pbar_i exp(-alpha bs_i),
//   f'(alpha) = E_alpha[bs] - betas,  KL(q_alpha || pbar) = -alpha E_alpha[bs] - log Z(alpha).
void evaluate(const std::vector<double>& p, const std::vector<double>& bs, double betas,
              double alpha, double* f, double* df, double* kl) {
  double Z = 0.0, ZB = 0.0;
  for (size_t i = 0; i < p.size(); ++i) {
    const double w = p[i] * std::exp(-alpha * bs[i]);  // <= p_i since bs >= 0
    Z += w;
    ZB += w * bs[i];
  }
  const double logZ = std::log(Z);
  const double Eb = ZB / Z;
  *f = -betas * alpha - logZ;
  *df = Eb - betas;
  *kl = -alpha * Eb - logZ;  // KL(q_alpha || pbar)
}

}  // namespace

fast_bellman_cert::ProjectionBounds certified_projection(const std::vector<double>& pbar,
                                                         const std::vector<double>& b,
                                                         double beta, double delta,
                                                         double mu_lo, double mu_hi) {
  fast_bellman_cert::ProjectionBounds out;
  const int n = static_cast<int>(pbar.size());
  if (static_cast<int>(b.size()) != n || n == 0) {
    throw std::runtime_error("fast_kl::certified_projection: invalid dimensions");
  }
  double minb = kInf, pmin = kInf;
  for (int i = 0; i < n; ++i) {
    if (pbar[i] > 0.0) {
      minb = std::min(minb, b[i]);
      pmin = std::min(pmin, pbar[i]);
    }
  }
  // Nominal support J; the buffers are reused across calls (no allocation in Theorem 1's loop).
  thread_local std::vector<double> p, bs;
  p.clear();
  bs.clear();
  double nominal = 0.0, mass_min = 0.0;
  for (int i = 0; i < n; ++i) {
    if (!(pbar[i] > 0.0)) continue;
    p.push_back(pbar[i]);
    bs.push_back(b[i] - minb);
    nominal += pbar[i] * b[i];
    if (b[i] == minb) mass_min += pbar[i];
  }
  if (beta < minb) {
    out.infinite = true;
    out.lower = out.upper = kInf;
    return out;
  }
  if (beta >= nominal) {  // pbar is optimal
    return out;
  }
  const double betas = beta - minb;
  if (!(betas > 0.0)) {
    // beta = min_J b: all mass on argmin_J b, value -log(mass_min), multiplier +inf
    out.lower = out.upper = -std::log(mass_min);
    out.multiplier = out.multiplier_hi = kInf;
    return out;
  }

  // Bracket [alo, ahi] with f'(alo) > 0 >= f'(ahi): by default [0, log(1/pmin) / betas]
  // (Theorem 6, Step 1). Hints mu_lo <= alpha* <= mu_hi narrow it once f' is verified there.
  const double ahi0 = std::log(1.0 / pmin) / betas;
  double alo = 0.0, ahi = ahi0;
  double flo, dflo, kllo, fhi, dfhi, klhi;
  bool hint_lo = false, hint_hi = false;
  if (mu_lo > 0.0 && mu_lo < ahi0) {
    double f, df, kl;
    evaluate(p, bs, betas, mu_lo, &f, &df, &kl);
    if (df > 0.0) {
      alo = mu_lo;
      flo = f;
      dflo = df;
      kllo = kl;
      hint_lo = true;
    }
  }
  if (!hint_lo) evaluate(p, bs, betas, alo, &flo, &dflo, &kllo);  // f(0) = 0, f'(0) > 0
  if (mu_hi > alo && mu_hi < ahi0) {
    double f, df, kl;
    evaluate(p, bs, betas, mu_hi, &f, &df, &kl);
    if (df <= 0.0) {
      ahi = mu_hi;
      fhi = f;
      dfhi = df;
      klhi = kl;
      hint_hi = true;
    }
  }
  if (!hint_hi) evaluate(p, bs, betas, ahi, &fhi, &dfhi, &klhi);  // q_ahi feasible: f'(ahi) <= 0
  (void)kllo;
  (void)fhi;

  for (int it = 0; it < 400; ++it) {
    const double up_dual = flo + std::max(dflo, 0.0) * (ahi - alo);
    const double up = (dfhi <= 0.0) ? std::min(up_dual, klhi) : up_dual;
    out.lower = flo;
    out.upper = std::max(up, flo);
    out.multiplier = alo;
    out.multiplier_hi = ahi;
    out.iterations = it;
    if (out.upper - out.lower <= delta) break;
    const double mid = 0.5 * (alo + ahi);
    if (!(mid > alo && mid < ahi)) break;  // bracket at machine precision
    double fm, dfm, klm;
    evaluate(p, bs, betas, mid, &fm, &dfm, &klm);
    if (dfm > 0.0) {
      alo = mid;
      flo = fm;
      dflo = dfm;
      kllo = klm;
    } else {
      ahi = mid;
      fhi = fm;
      dfhi = dfm;
      klhi = klm;
    }
  }
  return out;
}

std::vector<double> primal_from_multiplier(const std::vector<double>& pbar,
                                           const std::vector<double>& b, double alpha) {
  const int n = static_cast<int>(pbar.size());
  double minb = kInf;
  for (int i = 0; i < n; ++i) if (pbar[i] > 0.0) minb = std::min(minb, b[i]);
  std::vector<double> q(n, 0.0);
  double Z = 0.0;
  for (int i = 0; i < n; ++i) {
    if (!(pbar[i] > 0.0)) continue;
    q[i] = pbar[i] * std::exp(-alpha * (b[i] - minb));
    Z += q[i];
  }
  for (int i = 0; i < n; ++i) q[i] /= Z;
  return q;
}

}  // namespace fast_kl
