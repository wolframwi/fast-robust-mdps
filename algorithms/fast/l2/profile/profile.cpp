#include "profile.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>

namespace fast_l2 {

namespace {
constexpr double kInf = std::numeric_limits<double>::infinity();
constexpr double kTieTol = 1e-12;  // relative tolerance for simultaneous breakpoints
}  // namespace

Path compute_path(const std::vector<double>& pbar,
                  const std::vector<double>& b,
                  const std::vector<double>& sigma_in,
                  double stop_beta) {
  const int n = static_cast<int>(pbar.size());
  if (static_cast<int>(b.size()) != n || n == 0) {
    throw std::runtime_error("fast_l2::compute_path: invalid dimensions");
  }
  if (!sigma_in.empty() && static_cast<int>(sigma_in.size()) != n) {
    throw std::runtime_error("fast_l2::compute_path: invalid weights");
  }

  // Data of the generic form (15): a_s = sigma_s^-2, c_s = 2 sigma_s^2 pbar_s, rho = 2,
  // with payoffs shifted by min(b) (the projection problem is shift-equivariant).
  // Scratch buffers are reused across calls: the Bellman update computes A paths per state.
  thread_local std::vector<double> a, c, sp2, bs, ratio, lo_beta, hi_beta, c0, c1, c2, mm, vv;
  thread_local std::vector<int> inact, hit, na;
  a.resize(n);
  c.resize(n);
  sp2.resize(n);
  bs.resize(n);
  double minb = kInf;
  for (int i = 0; i < n; ++i) minb = std::min(minb, b[i]);
  double bp = 0.0;
  for (int i = 0; i < n; ++i) {
    const double s = sigma_in.empty() ? 1.0 : sigma_in[i];
    if (!(s > 0.0)) throw std::runtime_error("fast_l2::compute_path: weights must be positive");
    const double s2 = s * s;
    a[i] = 1.0 / s2;
    c[i] = 2.0 * s2 * pbar[i];
    sp2[i] = s2 * pbar[i] * pbar[i];
    bs[i] = b[i] - minb;
    bp += pbar[i] * bs[i];
  }

  Path path;
  path.minb = minb;
  path.profile.theta_min = minb;
  path.profile.theta_zero = minb + std::max(bp, 0.0);
  if (!(bp > 0.0) || (std::isfinite(stop_beta) && stop_beta >= path.profile.theta_zero)) {
    return path;
  }
  const double stop_s = stop_beta - minb;  // in shifted payoffs

  // Running sums over the active set I_t: W = sum a, mean = sum a bs / W and
  // M2 = sum a (bs - mean)^2 (weighted Welford updates), PI = sum pbar,
  // SPB = sum pbar bs; SOUT = sum_{s not in I_t} sigma_s^2 pbar_s^2.
  double W = 0.0, mean = 0.0, M2 = 0.0, PI = 0.0, SPB = 0.0, SOUT = 0.0;
  for (int i = 0; i < n; ++i) SOUT += sp2[i];
  path.order.reserve(n);
  auto activate = [&](int i) {
    path.order.push_back(i);
    const double Wn = W + a[i];
    const double delta = bs[i] - mean;
    const double mean_n = mean + (a[i] / Wn) * delta;
    M2 += a[i] * delta * (bs[i] - mean_n);
    if (M2 < 0.0) M2 = 0.0;
    W = Wn;
    mean = mean_n;
    PI += pbar[i];
    SPB += pbar[i] * bs[i];
    SOUT -= sp2[i];
    if (SOUT < 0.0) SOUT = 0.0;
  };

  // Initialization: I_1 = argmin b (all indices with minimal payoff). The inactive indices are
  // kept in a compact list, so that each step scans only them.
  inact.clear();
  for (int i = 0; i < n; ++i) {
    if (bs[i] == 0.0) {
      activate(i);
    } else {
      inact.push_back(i);
    }
  }

  ratio.resize(n);
  for (auto* vec : {&lo_beta, &hi_beta, &c0, &c1, &c2, &mm, &vv}) vec->clear();
  na.clear();
  double alpha_prev = kInf;
  for (int t = 1; t <= n + 1; ++t) {
    const double m_t = mean;
    double v_t = 2.0 * (1.0 - PI) / W;  // = (rho - sum_I a c) / sum_I a >= 0
    if (v_t < 0.0) v_t = 0.0;

    // Breakpoint: largest root (v_t + c_s) / (bs_s - m_t) of an inactive component function.
    // The roots are stored for the activation step below.
    double alpha_t = 0.0;
    const int ni = static_cast<int>(inact.size());
    for (int j = 0; j < ni; ++j) {
      const int i = inact[j];
      double r = -kInf;
      if (bs[i] > m_t) {
        r = (v_t + c[i]) / (bs[i] - m_t);
        if (r > alpha_t) alpha_t = r;
      }
      ratio[j] = r;
    }
    if (alpha_t > alpha_prev) alpha_t = alpha_prev;  // rounding: a missed tie

    // Profile piece on alpha in [alpha_t, alpha_prev] (t >= 2): with A_t = -M2,
    // B_t = v_t W m_t + 2 SPB and C_t = SOUT + v_t^2 W / 4, the profile is
    // C_t + (beta - B_t / 2)^2 / M2 on [(B_t - M2 alpha_prev) / 2, (B_t - M2 alpha_t) / 2].
    if (t >= 2 && M2 > 0.0 && std::isfinite(alpha_prev)) {
      const double B = v_t * W * m_t + 2.0 * SPB;
      const double C = SOUT + 0.25 * v_t * v_t * W;
      const double lo = 0.5 * (B - M2 * alpha_prev);
      const double hi = 0.5 * (B - M2 * alpha_t);
      if (hi > lo) {
        lo_beta.push_back(lo);
        hi_beta.push_back(hi);
        c0.push_back(C + 0.25 * M2 * alpha_prev * alpha_prev);
        c1.push_back(-alpha_prev);
        c2.push_back(1.0 / M2);
        mm.push_back(m_t);
        vv.push_back(v_t);
        na.push_back(static_cast<int>(path.order.size()));
        if (hi >= stop_s) break;  // this piece contains stop_beta
      }
    }

    if (!(alpha_t > 0.0)) break;  // alpha_T = 0: the path is complete

    // Add all inactive indices whose component functions vanish at alpha_t, in increasing
    // index order, and remove them from the compact list (largest position first).
    const double thresh = alpha_t * (1.0 - kTieTol);
    hit.clear();
    for (int j = 0; j < ni; ++j) {
      if (ratio[j] >= thresh) hit.push_back(j);
    }
    if (hit.size() > 1) {
      std::sort(hit.begin(), hit.end(), [&](int x, int y) { return inact[x] < inact[y]; });
    }
    for (int j : hit) activate(inact[j]);
    if (hit.size() > 1) std::sort(hit.begin(), hit.end(), [](int x, int y) { return x > y; });
    for (int j : hit) {
      inact[j] = inact.back();
      inact.pop_back();
    }
    alpha_prev = alpha_t;
  }

  // Assemble the profile in absolute caps. The first piece starts at beta = 0 (shifted), the
  // last one ends at bp; re-center the polynomials if rounding moved these end points.
  fast_profile::Profile& prof = path.profile;
  const int K = static_cast<int>(lo_beta.size());
  for (auto* vec : {&prof.lo, &prof.c0, &prof.c1, &prof.c2, &path.m, &path.v}) vec->reserve(K);
  path.n_active.reserve(K);
  for (int k = 0; k < K; ++k) {
    double lo = lo_beta[k];
    double h0 = c0[k], h1 = c1[k], h2 = c2[k];
    const double target = (k == 0) ? 0.0 : lo;
    if (target != lo) {
      const double d = target - lo;
      h0 = h0 + d * (h1 + d * h2);
      h1 = h1 + 2.0 * h2 * d;
      lo = target;
    }
    if (k > 0 && minb + lo <= prof.lo.back()) continue;  // degenerate piece
    prof.lo.push_back(minb + lo);
    prof.c0.push_back(h0 > 0.0 ? h0 : 0.0);
    prof.c1.push_back(h1);
    prof.c2.push_back(h2);
    path.m.push_back(mm[k]);
    path.v.push_back(vv[k]);
    path.n_active.push_back(na[k]);
  }
  return path;
}

ProjectionSolution solve_projection(const std::vector<double>& pbar,
                                    const std::vector<double>& b,
                                    const std::vector<double>& sigma,
                                    double beta) {
  const int n = static_cast<int>(pbar.size());
  ProjectionSolution sol;
  Path path = compute_path(pbar, b, sigma, beta);  // stops at the piece that contains beta
  const fast_profile::Profile& prof = path.profile;
  const int k = prof.locate(beta);
  if (k < 0) {
    sol.feasible = false;
    sol.objective = kInf;
    return sol;
  }
  if (k >= prof.num_pieces()) {
    sol.p = pbar;
    sol.objective = 0.0;
    sol.alpha = 0.0;
    return sol;
  }
  const double x = beta - prof.lo[k];
  sol.objective = prof.eval(beta);
  sol.alpha = -(prof.c1[k] + 2.0 * prof.c2[k] * x);
  if (sol.alpha < 0.0) sol.alpha = 0.0;
  // p_s - pbar_s = a_s ((m_t - bs_s) alpha + v_t) / 2 on the active set, p_s = 0 otherwise.
  sol.p.assign(n, 0.0);
  for (int j = 0; j < path.n_active[k]; ++j) {
    const int i = path.order[j];
    const double s = sigma.empty() ? 1.0 : sigma[i];
    const double ai = 1.0 / (s * s);
    const double bs = b[i] - path.minb;
    const double val = pbar[i] + 0.5 * ai * ((path.m[k] - bs) * sol.alpha + path.v[k]);
    sol.p[i] = val > 0.0 ? val : 0.0;
  }
  return sol;
}

}  // namespace fast_l2
