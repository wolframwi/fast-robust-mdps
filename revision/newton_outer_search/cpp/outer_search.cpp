#include "outer_search.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>

namespace rev_outer {

namespace {

constexpr double kInf = std::numeric_limits<double>::infinity();

struct Prepared {
  int S = 0;
  int A = 0;
  std::vector<std::vector<double>> b;     // A x S, b_a = r_sa + lambda v
  std::vector<std::vector<double>> pbar;  // A x S
  std::vector<double> bmin;               // min_i b_ai
  std::vector<double> mean;               // b_a^T pbar_a
  double L = 0.0;
  double U = 0.0;
};

Prepared prepare(const fast_bellman::BellmanStateInput& in) {
  Prepared P;
  P.S = in.n_states;
  P.A = in.n_actions;
  const int S = P.S;
  const int A = P.A;
  if (S <= 0 || A <= 0) throw std::runtime_error("rev_outer: invalid dimensions");
  if (static_cast<int>(in.v.size()) != S) throw std::runtime_error("rev_outer: v has wrong size");
  if (static_cast<int>(in.rewards.size()) != A * S ||
      static_cast<int>(in.transitions.size()) != A * S) {
    throw std::runtime_error("rev_outer: rewards/transitions have wrong size");
  }
  P.b.assign(A, std::vector<double>(S, 0.0));
  P.pbar.assign(A, std::vector<double>(S, 0.0));
  P.bmin.assign(A, 0.0);
  P.mean.assign(A, 0.0);
  P.L = -kInf;
  P.U = -kInf;
  for (int a = 0; a < A; ++a) {
    double mn = kInf;
    double mean = 0.0;
    for (int sp = 0; sp < S; ++sp) {
      const double bb = in.rewards[a * S + sp] + in.discount * in.v[sp];
      const double pp = in.transitions[a * S + sp];
      P.b[a][sp] = bb;
      P.pbar[a][sp] = pp;
      mn = std::min(mn, bb);
      mean += pp * bb;
    }
    P.bmin[a] = mn;
    P.mean[a] = mean;
    P.L = std::max(P.L, mn);
    P.U = std::max(P.U, mean);
  }
  // U >= L holds mathematically; guard against rounding in b_a^T pbar_a.
  P.U = std::max(P.U, P.L);
  return P;
}

void eval_H(const Prepared& P, double theta, const ProjFn& proj, double* H, double* slope,
            Stats* st) {
  double h = 0.0;
  double eta = 0.0;
  for (int a = 0; a < P.A; ++a) {
    ProjIn pin;
    pin.pbar = &P.pbar[a];
    pin.b = &P.b[a];
    pin.beta = theta;
    ProjOut o = proj(pin);
    h += o.value;
    eta += o.multiplier;
  }
  st->evals += 1;
  st->projections += P.A;
  *H = h;
  *slope = -eta;
}

}  // namespace

double bisection(const fast_bellman::BellmanStateInput& in, const ProjFn& proj, Stats* st) {
  Prepared P = prepare(in);
  st->L = P.L;
  st->U = P.U;
  double lo = P.L;
  double up = P.U;
  while (up - lo > in.epsilon) {
    const double theta = 0.5 * (lo + up);
    double h = 0.0;
    double g = 0.0;
    eval_H(P, theta, proj, &h, &g, st);
    if (h <= in.kappa) {
      up = theta;
    } else {
      lo = theta;
    }
  }
  return up;
}

double safeguarded_newton(const fast_bellman::BellmanStateInput& in, const ProjFn& proj,
                          AtL mode, Stats* st) {
  Prepared P = prepare(in);
  st->L = P.L;
  st->U = P.U;
  const double kappa = in.kappa;
  const double eps = in.epsilon;
  if (P.U - P.L <= eps) {
    return P.U;
  }
  double lo = P.L;
  double flo = kInf;
  double glo = -kInf;
  bool evaluate_L = (mode == AtL::Evaluate);
  if (mode == AtL::InfIfAttained) {
    bool inf_at_L = false;
    for (int a = 0; a < P.A; ++a) {
      if (P.bmin[a] == P.L && P.mean[a] > P.L) inf_at_L = true;
    }
    evaluate_L = !inf_at_L;
  }
  if (evaluate_L) {
    double h = 0.0;
    double g = 0.0;
    eval_H(P, P.L, proj, &h, &g, st);
    flo = h - kappa;
    glo = g;
    if (!(flo > 0.0)) {
      return P.L;
    }
  }
  double up = P.U;
  double fup = -kappa;
  for (int it = 0; it < 1000; ++it) {
    double t_n = lo;
    if (std::isfinite(flo) && std::isfinite(glo) && glo < 0.0) {
      t_n = lo + flo / (-glo);
    }
    double t_c = up;
    if (std::isfinite(flo)) {
      t_c = lo + flo * (up - lo) / (flo - fup);
    }
    const double u = std::min(up, t_c);
    const double lb = std::max(lo, t_n);
    if (u - lb <= eps) {
      return u;
    }
    const double mid = 0.5 * (lo + u);
    double x = mid;
    if (t_n >= mid) {
      x = t_n;
      st->newton_steps += 1;
    } else {
      st->mid_steps += 1;
    }
    double h = 0.0;
    double g = 0.0;
    eval_H(P, x, proj, &h, &g, st);
    const double fx = h - kappa;
    if (fx > 0.0) {
      lo = x;
      flo = fx;
      glo = g;
    } else {
      up = x;
      fup = fx;
    }
  }
  throw std::runtime_error("rev_outer: safeguarded Newton did not terminate");
}

}  // namespace rev_outer
