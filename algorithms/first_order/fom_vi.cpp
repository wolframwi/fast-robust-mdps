#include "fom_vi.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <limits>
#include <stdexcept>

namespace fom_vi {

namespace {

constexpr double kInf = std::numeric_limits<double>::infinity();

// Euclidean projection of v[0..n) onto the probability simplex (sort-based).
void project_simplex(const double* v, int n, double* out, std::vector<double>& work) {
  work.assign(v, v + n);
  std::sort(work.begin(), work.end(), [](double a, double b) { return a > b; });
  double cum = 0.0, theta = 0.0;
  for (int j = 0; j < n; ++j) {
    cum += work[j];
    const double t = (cum - 1.0) / (j + 1);
    if (work[j] - t > 0.0) theta = t;
  }
  for (int i = 0; i < n; ++i) out[i] = std::max(v[i] - theta, 0.0);
}

// Workspace of one state.
struct State {
  std::vector<double> x, lx;      // policy (and its logarithm for the entropic setup)
  std::vector<double> y, ly;      // kernel (A x S) (and its logarithm for the KL setup)
  std::vector<double> y0, ly0;    // nominal kernel
};

}  // namespace

Result solve(int S, int A, double discount, const std::vector<double>& rewards,
             const std::vector<double>& transitions, double budget, SetType type,
             const Params& prm) {
  if (S < 2 || A < 2) throw std::runtime_error("fom_vi: need S >= 2 and A >= 2");
  if (static_cast<int>(rewards.size()) != S * A * S ||
      static_cast<int>(transitions.size()) != S * A * S) {
    throw std::runtime_error("fom_vi: invalid input sizes");
  }
  if (!(budget > 0.0)) throw std::runtime_error("fom_vi: budget must be positive");
  const auto t_start = std::chrono::steady_clock::now();
  auto elapsed = [&]() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
  };

  double rmax = 0.0;
  for (double r : rewards) {
    if (r < 0.0) throw std::runtime_error("fom_vi: rewards must be non-negative");
    rmax = std::max(rmax, r);
  }
  const double rbar = (rmax > 0.0 ? rmax : 1.0) / (1.0 - discount);
  const bool kl = (type == SetType::KL);
  const double L = kl ? rbar : std::sqrt(static_cast<double>(S)) * rbar;
  const double ratio = kl ? std::sqrt(std::log(static_cast<double>(A))) /
                                (A * std::sqrt(std::log(static_cast<double>(S))))
                          : 1.0 / std::sqrt(static_cast<double>(A));
  const double tau = ratio / L;
  const double sigma = 1.0 / (L * L * tau);

  std::vector<State> st(S);
  for (int s = 0; s < S; ++s) {
    State& w = st[s];
    w.x.assign(A, 1.0 / A);
    w.lx.assign(A, -std::log(static_cast<double>(A)));
    w.y0.assign(transitions.begin() + static_cast<long>(s) * A * S,
                transitions.begin() + static_cast<long>(s + 1) * A * S);
    w.y = w.y0;
    if (kl) {
      w.ly0.resize(A * S);
      for (int k = 0; k < A * S; ++k) {
        if (!(w.y0[k] > 0.0)) throw std::runtime_error("fom_vi: KL needs positive nominal rows");
        w.ly0[k] = std::log(w.y0[k]);
      }
      w.ly = w.ly0;
    }
  }

  Result res;
  std::vector<double> v(S, 0.0), v_new(S, 0.0);
  std::vector<double> b(A * S), g(A), xn(A), xt(A), xbar(A), ybar(A * S), u(A * S),
      ynew(A * S), work, tmp(std::max(A, S));
  long long tau_l = 0;  // iterations before the current epoch
  for (long long ell = 1; prm.max_epochs < 0 || ell <= prm.max_epochs; ++ell) {
    const long long T = static_cast<long long>(std::llround(std::pow(static_cast<double>(ell), prm.q)));
    double max_change = 0.0;
    bool out_of_time = false;
    for (int s = 0; s < S; ++s) {
      State& w = st[s];
      for (int a = 0; a < A; ++a) {
        for (int sp = 0; sp < S; ++sp) {
          const int k = a * S + sp;
          b[k] = rewards[(static_cast<long>(s) * A + a) * S + sp] + discount * v[sp];
        }
      }
      std::fill(xbar.begin(), xbar.end(), 0.0);
      std::fill(ybar.begin(), ybar.end(), 0.0);
      double wsum = 0.0;
      for (long long it = 1; it <= T; ++it) {
        // expected payoff of every action under the current kernel
        for (int a = 0; a < A; ++a) {
          double acc = 0.0;
          for (int sp = 0; sp < S; ++sp) acc += w.y[a * S + sp] * b[a * S + sp];
          g[a] = acc;
        }
        // x-step (the decision maker maximizes): prox_x(-tau K^T y, x)
        if (kl) {
          double mx = -kInf;
          for (int a = 0; a < A; ++a) {
            xn[a] = w.lx[a] + tau * g[a];
            mx = std::max(mx, xn[a]);
          }
          double Z = 0.0;
          for (int a = 0; a < A; ++a) Z += std::exp(xn[a] - mx);
          const double lZ = mx + std::log(Z);
          for (int a = 0; a < A; ++a) {
            w.lx[a] = xn[a] - lZ;
            xn[a] = std::exp(w.lx[a]);
          }
        } else {
          for (int a = 0; a < A; ++a) tmp[a] = w.x[a] + tau * g[a];
          project_simplex(tmp.data(), A, xn.data(), work);
        }
        for (int a = 0; a < A; ++a) xt[a] = 2.0 * xn[a] - w.x[a];
        // y-step (nature minimizes sum_a xt_a y_a^T b_a) with the budget handled through a
        // bisection on the multiplier, parameterized by w in [0, 1] (w = 1: no budget term).
        if (kl) {
          const double c = 2.0 * sigma / A;  // D_Y = (A/2) sum_a KL
          for (int k = 0; k < A * S; ++k) {
            u[k] = (w.ly[k] - c * xt[k / S] * b[k]) - w.ly0[k];
          }
          auto hval = [&](double wt, bool store) {
            double total = 0.0;
            for (int a = 0; a < A; ++a) {
              double mx = -kInf;
              for (int sp = 0; sp < S; ++sp) mx = std::max(mx, wt * u[a * S + sp]);
              double Z = 0.0, E = 0.0;
              for (int sp = 0; sp < S; ++sp) {
                const double e = w.y0[a * S + sp] * std::exp(wt * u[a * S + sp] - mx);
                Z += e;
                E += e * u[a * S + sp];
              }
              const double lZ = mx + std::log(Z);
              total += wt * (E / Z) - lZ;  // KL(y_a(w) || y0_a)
              if (store) {
                for (int sp = 0; sp < S; ++sp) {
                  const int k = a * S + sp;
                  w.ly[k] = w.ly0[k] + wt * u[k] - lZ;
                  w.y[k] = std::exp(w.ly[k]);
                }
              }
            }
            return total;
          };
          double wt = 1.0;
          if (hval(1.0, false) > budget) {
            double lo = 0.0, hi = 1.0;
            while (hi - lo > prm.prox_tol) {
              const double mid = 0.5 * (lo + hi);
              if (hval(mid, false) <= budget) lo = mid; else hi = mid;
            }
            wt = lo;
          }
          hval(wt, true);
        } else {
          for (int k = 0; k < A * S; ++k) {
            u[k] = (w.y[k] - sigma * xt[k / S] * b[k]) - w.y0[k];  // z - y0
          }
          auto gval = [&](double wt, bool store) {
            double total = 0.0;
            for (int a = 0; a < A; ++a) {
              for (int sp = 0; sp < S; ++sp) tmp[sp] = w.y0[a * S + sp] + wt * u[a * S + sp];
              project_simplex(tmp.data(), S, &ynew[a * S], work);
              for (int sp = 0; sp < S; ++sp) {
                const double d = ynew[a * S + sp] - w.y0[a * S + sp];
                total += 0.5 * d * d;
              }
            }
            if (store) w.y = ynew;
            return total;
          };
          double wt = 1.0;
          if (gval(1.0, false) > budget) {
            double lo = 0.0, hi = 1.0;
            while (hi - lo > prm.prox_tol) {
              const double mid = 0.5 * (lo + hi);
              if (gval(mid, false) <= budget) lo = mid; else hi = mid;
            }
            wt = lo;
          }
          gval(wt, true);
        }
        w.x = xn;
        // weighted averages over the epoch, omega_t = t^p with the global iteration index t
        const double omega = std::pow(static_cast<double>(tau_l + it), prm.p);
        wsum += omega;
        for (int a = 0; a < A; ++a) xbar[a] += omega * w.x[a];
        for (int k = 0; k < A * S; ++k) ybar[k] += omega * w.y[k];
      }
      double val = 0.0;
      for (int a = 0; a < A; ++a) {
        double acc = 0.0;
        for (int sp = 0; sp < S; ++sp) acc += ybar[a * S + sp] * b[a * S + sp];
        val += (xbar[a] / wsum) * (acc / wsum);
      }
      v_new[s] = val;
      max_change = std::max(max_change, std::abs(v_new[s] - v[s]));
      if (elapsed() > prm.time_limit) {
        out_of_time = true;
        break;
      }
    }
    if (out_of_time) {
      res.timed_out = true;
      break;  // v keeps the last complete epoch
    }
    v.swap(v_new);
    tau_l += T;
    res.epochs = ell;
    res.iterations = tau_l;
    TracePoint tp;
    tp.epoch = ell;
    tp.iterations = tau_l;
    tp.seconds = elapsed();
    tp.max_change = max_change;
    if (prm.v_ref) {
      double err = 0.0;
      for (int s = 0; s < S; ++s) err = std::max(err, std::abs(v[s] - (*prm.v_ref)[s]));
      tp.err_ref = err;
    }
    res.trace.push_back(tp);
    if (prm.log) {
      *prm.log << "fom epoch=" << ell << " T=" << T << " iters=" << tau_l
               << " seconds=" << tp.seconds << " max_change=" << max_change
               << " err_ref=" << tp.err_ref << "\n";
    }
    if (prm.v_ref && prm.target_error > 0.0 && tp.err_ref <= prm.target_error) {
      res.reached_target = true;
      break;
    }
    if (max_change <= prm.tolerance) {
      res.converged = true;
      break;
    }
  }
  res.v = v;
  res.seconds = elapsed();
  return res;
}

}  // namespace fom_vi
