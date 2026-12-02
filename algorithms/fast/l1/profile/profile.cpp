#include "profile.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>
#include <utility>

namespace fast_l1 {

namespace {

constexpr double kInf = std::numeric_limits<double>::infinity();

struct Event {
  double alpha;
  int kind;   // 0 = root of a [.]_+ term, 1 = envelope switch
  int index;  // state (root) or envelope position (switch)
};

}  // namespace

fast_profile::Profile compute_profile(const std::vector<double>& pbar,
                                      const std::vector<double>& b,
                                      const std::vector<double>& sigma_in) {
  const int n = static_cast<int>(pbar.size());
  if (static_cast<int>(b.size()) != n || n == 0) {
    throw std::runtime_error("fast_l1::compute_profile: invalid dimensions");
  }
  if (!sigma_in.empty() && static_cast<int>(sigma_in.size()) != n) {
    throw std::runtime_error("fast_l1::compute_profile: invalid weights");
  }
  // Scratch buffers are reused across calls: the Bellman update computes A profiles per state.
  thread_local std::vector<double> ones, bs, estart, va, vg, vs;
  thread_local std::vector<int> order, kept, env;
  thread_local std::vector<Event> events;
  if (sigma_in.empty()) ones.assign(n, 1.0);
  const std::vector<double>& sigma = sigma_in.empty() ? ones : sigma_in;

  // Work with shifted payoffs bs = b - min(b) >= 0 (the profile is shift-equivariant).
  double minb = kInf;
  for (int i = 0; i < n; ++i) {
    if (!(sigma[i] > 0.0)) {
      throw std::runtime_error("fast_l1::compute_profile: weights must be positive");
    }
    minb = std::min(minb, b[i]);
  }
  bs.resize(n);
  double bp = 0.0;  // pbar^T bs
  for (int i = 0; i < n; ++i) {
    bs[i] = b[i] - minb;
    bp += pbar[i] * bs[i];
  }

  fast_profile::Profile prof;
  prof.theta_min = minb;
  if (!(bp > 0.0)) {
    prof.theta_zero = minb;
    return prof;
  }
  prof.theta_zero = minb + bp;

  // Algorithm 1: lower envelope m(alpha) = min_i (bs_i alpha + sigma_i) on alpha >= 0.
  // Sort by slope ascending (ties: smaller intercept first) and keep a line only if its
  // intercept is strictly smaller than those of all lines with smaller slope; other lines are
  // dominated on alpha >= 0.
  order.resize(n);
  for (int i = 0; i < n; ++i) order[i] = i;
  std::sort(order.begin(), order.end(), [&](int i, int j) {
    if (bs[i] != bs[j]) return bs[i] < bs[j];
    return sigma[i] < sigma[j];
  });
  kept.clear();
  double smin = kInf;
  for (int idx : order) {
    if (sigma[idx] < smin) {
      kept.push_back(idx);
      smin = sigma[idx];
    }
  }
  std::reverse(kept.begin(), kept.end());  // decreasing slope, increasing intercept

  env.clear();     // envelope lines in order of increasing alpha
  estart.clear();  // alpha at which each envelope line starts
  for (int idx : kept) {
    while (true) {
      if (env.empty()) {
        env.push_back(idx);
        estart.push_back(-kInf);
        break;
      }
      const int top = env.back();
      const double alpha = (sigma[idx] - sigma[top]) / (bs[top] - bs[idx]);
      if (alpha > estart.back()) {
        env.push_back(idx);
        estart.push_back(alpha);
        break;
      }
      env.pop_back();  // the stack is never empty here: estart[0] = -inf
      estart.pop_back();
    }
  }
  const int m = static_cast<int>(env.size());

  // Algorithm 2: roots of h_i(alpha) = bs_i alpha - sigma_i - m(alpha) for pbar_i > 0.
  // h_i is convex with h_i(0) < 0, so "h_i >= 0 at the right end of envelope segment k" is
  // monotone in k; the root lies on the first segment where this holds.
  events.clear();
  for (int i = 0; i < n; ++i) {
    if (!(pbar[i] > 0.0)) continue;
    auto right_ok = [&](int k) {
      const int j = env[k];
      const double slope = bs[i] - bs[j];
      if (k == m - 1) return slope > 0.0;
      return slope * estart[k + 1] - sigma[i] - sigma[j] >= 0.0;
    };
    int lo = 0, hi = m - 1, ans = -1;
    while (lo <= hi) {
      const int mid = lo + (hi - lo) / 2;
      if (right_ok(mid)) {
        ans = mid;
        hi = mid - 1;
      } else {
        lo = mid + 1;
      }
    }
    if (ans < 0) continue;  // no root: the term stays zero
    const int j = env[ans];
    const double slope = bs[i] - bs[j];
    if (!(slope > 0.0)) continue;
    double root = (sigma[i] + sigma[j]) / slope;
    // keep the root inside its envelope segment (rounding)
    const double seg_lo = std::max(0.0, estart[ans]);
    const double seg_hi = (ans + 1 < m) ? estart[ans + 1] : kInf;
    root = std::min(std::max(root, seg_lo), seg_hi);
    events.push_back({root, 0, i});
  }
  for (int k = 1; k < m; ++k) {
    events.push_back({estart[k], 1, k});
  }
  std::sort(events.begin(), events.end(), [](const Event& x, const Event& y) {
    if (x.alpha != y.alpha) return x.alpha < y.alpha;
    return x.kind < y.kind;
  });

  // Algorithm 3 run to completion: vertices of the concave function
  // G(alpha) = pbar^T bs alpha - sum_i pbar_i [bs_i alpha - m(alpha) - sigma_i]_+.
  va.assign(1, 0.0);
  vg.assign(1, 0.0);
  vs.assign(1, bp);
  double alpha = 0.0, G = 0.0, slope = bp, benv = bs[env[0]], psum = 0.0;
  for (size_t e = 0; e < events.size(); ++e) {
    const Event& ev = events[e];
    if (ev.alpha > alpha) {
      G += slope * (ev.alpha - alpha);
      alpha = ev.alpha;
    }
    if (ev.kind == 0) {
      slope -= pbar[ev.index] * (bs[ev.index] - benv);
      psum += pbar[ev.index];
    } else {
      const double bnew = bs[env[ev.index]];
      slope -= (benv - bnew) * psum;
      benv = bnew;
    }
    const bool last_at_alpha = (e + 1 == events.size()) || (events[e + 1].alpha > alpha);
    if (last_at_alpha && slope < vs.back()) {  // record kinks only
      va.push_back(alpha);
      vg.push_back(G);
      vs.push_back(slope);
    }
  }
  // After all events, the slope of G equals min(bs) = 0.
  double max_bs = 0.0;
  for (int i = 0; i < n; ++i) max_bs = std::max(max_bs, bs[i]);
  const double tol = 1e-8 * std::max(1.0, max_bs);
  if (std::abs(vs.back()) > tol) {
    throw std::runtime_error("fast_l1::compute_profile: final slope does not vanish");
  }
  vs.back() = 0.0;

  // Profile pieces in increasing beta (shifted coordinates): vertex k covers [s_k, s_{k-1}].
  const int K = static_cast<int>(va.size()) - 1;
  for (auto* vec : {&prof.lo, &prof.c0, &prof.c1, &prof.c2}) vec->reserve(K);
  for (int k = K; k >= 1; --k) {
    const double lo = (k == K) ? 0.0 : vs[k];
    const double hi = vs[k - 1];
    if (!(hi > lo)) continue;
    const double c0 = vg[k] - va[k] * lo;
    prof.lo.push_back(minb + lo);
    prof.c0.push_back(c0 > 0.0 ? c0 : 0.0);
    prof.c1.push_back(-va[k]);
    prof.c2.push_back(0.0);
  }
  if (!prof.lo.empty()) {
    prof.lo[0] = minb;  // first piece starts at theta_min (it does, up to rounding)
  }
  return prof;
}

}  // namespace fast_l1
