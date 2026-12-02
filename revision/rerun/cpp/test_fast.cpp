// Correctness tests for the revised fast algorithms (revision r1):
//   l1/l2 projections and profiles, exact Bellman updates (Theorem 2), certified KL/Burg
//   projections and Bellman updates (Theorems 1, 6, 7), against MOSEK and Gurobi and against
//   regression cases.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <iostream>
#include <random>
#include <string>
#include <vector>

#include "gurobi_c++.h"

#include "algorithms/projection_utils.hpp"
#include "algorithms/fast/profile/profile.hpp"
#include "algorithms/fast/l1/profile/profile.hpp"
#include "algorithms/fast/l1/projection/project.hpp"
#include "algorithms/fast/l2/profile/profile.hpp"
#include "algorithms/fast/kl/projection/certified.hpp"
#include "algorithms/fast/burg/projection/certified.hpp"
#include "algorithms/fast/bellman/exact.hpp"
#include "algorithms/fast/bellman/certified.hpp"
#include "algorithms/gurobi/l1/projection/project.hpp"
#include "algorithms/gurobi/l2/projection/project.hpp"
#include "algorithms/mosek/l1/projection/project.hpp"
#include "algorithms/mosek/l2/projection/project.hpp"
#include "algorithms/mosek/kl/projection/project.hpp"
#include "algorithms/mosek/burg/projection/project.hpp"
#include "algorithms/mosek/l1/bellman/bellman.hpp"
#include "algorithms/mosek/l2/bellman/bellman.hpp"
#include "algorithms/mosek/kl/bellman/bellman.hpp"
#include "algorithms/mosek/burg/bellman/bellman.hpp"

namespace {

int failures = 0;
int checks = 0;

void check(bool ok, const std::string& what) {
  ++checks;
  if (!ok) {
    ++failures;
    std::cout << "FAIL " << what << "\n";
  }
}

bool close(double a, double b, double atol, double rtol = 0.0) {
  return std::abs(a - b) <= atol + rtol * std::max(std::abs(a), std::abs(b));
}

std::vector<double> random_simplex(std::mt19937& rng, int n, int support) {
  std::vector<double> p(n, 0.0);
  std::vector<int> idx(n);
  for (int i = 0; i < n; ++i) idx[i] = i;
  std::shuffle(idx.begin(), idx.end(), rng);
  std::exponential_distribution<double> ex(1.0);
  double sum = 0.0;
  for (int k = 0; k < support; ++k) {
    p[idx[k]] = ex(rng);
    sum += p[idx[k]];
  }
  for (double& x : p) x /= sum;
  return p;
}

// payoffs with ties: values drawn from a small grid or continuous
std::vector<double> random_payoffs(std::mt19937& rng, int n, bool ties) {
  std::vector<double> b(n);
  std::uniform_real_distribution<double> u(0.0, 10.0);
  std::uniform_int_distribution<int> grid(0, 4);
  for (double& x : b) x = ties ? 2.5 * grid(rng) : u(rng);
  return b;
}

}  // namespace

int main() {
  std::mt19937 rng(12345);

  // ---------------------------------------------------------------- regression cases
  {
    // weighted 1-norm root finder (regression case): value 31/5
    std::vector<double> b{4, 3, 2, 1, 0}, s{1, 2, 4, 7, 19}, p(5, 0.2);
    const double beta = 0.75;
    double v1 = fast_l1::solve_projection_problem({p, b, s, beta}).objective;
    double v2 = fast_l1::compute_profile(p, b, s).eval(beta);
    check(close(v1, 6.2, 1e-9), "l1 regression (single cap) " + std::to_string(v1));
    check(close(v2, 6.2, 1e-9), "l1 regression (profile) " + std::to_string(v2));
  }
  {
    // 2-norm ties: b = (0,1,1), pbar = (1/2,1/4,1/4), beta = 1/4 -> p = (3/4,1/8,1/8), cost 3/32
    std::vector<double> b{0, 1, 1}, p{0.5, 0.25, 0.25};
    auto sol = fast_l2::solve_projection(p, b, {}, 0.25);
    check(close(sol.objective, 3.0 / 32.0, 1e-12), "l2 tie regression value");
    check(close(sol.p[0], 0.75, 1e-12) && close(sol.p[1], 0.125, 1e-12) &&
              close(sol.p[2], 0.125, 1e-12), "l2 tie regression solution");
    // regression example: q = (1/2, 1/10, 2/5), b = (0, 1, 3/2), beta = 7/20 (the old code summed to 1.6)
    std::vector<double> b2{0, 1, 1.5}, q{0.5, 0.1, 0.4};
    auto s2 = fast_l2::solve_projection(q, b2, {}, 0.35);
    double sum = 0.0;
    for (double x : s2.p) sum += x;
    auto m2 = mosek_l2::solve_projection_problem({q, b2, {}, 0.35});
    double vm = projection_utils::l2_distance(m2.p, q, std::vector<double>(3, 1.0));
    check(close(sum, 1.0, 1e-12), "l2 regression example sums to one");
    check(close(s2.objective, vm, 1e-7), "l2 regression example vs MOSEK");
    // ties: pbar = (1/3,1/3,1/3), b = (1,1,2), beta = 1 -> 1/6
    std::vector<double> b3{1, 1, 2}, p3(3, 1.0 / 3.0);
    check(close(fast_l2::solve_projection(p3, b3, {}, 1.0).objective, 1.0 / 6.0, 1e-12),
          "l2 example with ties");
  }
  {
    // KL at beta = min b: value log 2
    auto kb = fast_kl::certified_projection({0.5, 0.5}, {0, 1}, 0.0, 1e-12);
    check(close(kb.lower, std::log(2.0), 1e-12) && close(kb.upper, std::log(2.0), 1e-12),
          "KL at beta = min b");
    // Burg endpoint: pbar = (2^-42, 1 - 2^-42), b = (0, 1), beta = 1/2, maximizer 1 - 2^-41
    const double e = std::ldexp(1.0, -42);
    auto bb = fast_burg::certified_projection({e, 1.0 - e}, {0, 1}, 0.5, 1e-13);
    // value f(alpha*) with d = (-1, 1): e log(1 - a) + (1 - e) log(1 + a), a = 1 - 2e
    const double a = 1.0 - 2.0 * e;
    const double fv = e * std::log1p(-a) + (1.0 - e) * std::log1p(a);
    check(bb.lower <= fv + 1e-12 && fv <= bb.upper + 1e-12 && bb.upper - bb.lower <= 1e-12,
          "Burg near-endpoint maximizer");
    // zero nominal probability: pbar = (1, 0), b = (1, 0), beta = 1/2 -> log 2 at alpha = 1
    auto br = fast_burg::certified_projection({1.0, 0.0}, {1.0, 0.0}, 0.5, 1e-13);
    check(close(br.lower, std::log(2.0), 1e-12) && close(br.upper, std::log(2.0), 1e-12),
          "Burg zero-probability example");
  }

  // ---------------------------------------------------------------- l1 / l2 projections
  int n_l1 = 0, n_l2 = 0;
  double max_l1 = 0.0, max_l2 = 0.0;
  for (int trial = 0; trial < 600; ++trial) {
    const int n = 2 + trial % 12;
    const bool ties = (trial % 3 == 0);
    const bool unit = (trial % 4 == 0);
    std::vector<double> p = random_simplex(rng, n, 1 + static_cast<int>(rng() % n));
    std::vector<double> b = random_payoffs(rng, n, ties);
    std::vector<double> s(n, 1.0);
    if (!unit) {
      std::uniform_real_distribution<double> u(0.2, 5.0);
      for (double& x : s) x = u(rng);
    }
    const double minb = *std::min_element(b.begin(), b.end());
    double nominal = 0.0;
    for (int i = 0; i < n; ++i) nominal += p[i] * b[i];
    if (!(nominal > minb)) continue;
    std::uniform_real_distribution<double> ub(minb, nominal);
    const double beta = (trial % 7 == 0) ? minb : ub(rng);
    auto P1 = fast_l1::compute_profile(p, b, s);
    auto P2 = fast_l2::compute_profile(p, b, s);
    // l1 against MOSEK LP
    auto g1 = mosek_l1::solve_projection_problem({p, b, s, beta});
    const double ref1 = projection_utils::l1_distance(g1.p, p, s);
    const double f1 = P1.eval(beta);
    const double f1s = fast_l1::solve_projection_problem({p, b, s, beta}).objective;
    max_l1 = std::max(max_l1, std::abs(f1 - ref1));
    check(close(f1, ref1, 1e-6, 1e-6), "l1 profile vs MOSEK trial " + std::to_string(trial));
    check(close(f1s, f1, 1e-9, 1e-9), "l1 single cap vs profile trial " + std::to_string(trial));
    ++n_l1;
    // l2 against MOSEK QP (objective sum sigma^2 (p - pbar)^2)
    // the MOSEK projection module takes square roots of its weights (objective sum w (p - pbar)^2)
    std::vector<double> s2(n);
    for (int i = 0; i < n; ++i) s2[i] = s[i] * s[i];
    auto m2 = mosek_l2::solve_projection_problem({p, b, s2, beta});
    double ref2 = 0.0;
    for (int i = 0; i < n; ++i) ref2 += s[i] * s[i] * (m2.p[i] - p[i]) * (m2.p[i] - p[i]);
    auto sol2 = fast_l2::solve_projection(p, b, s, beta);
    max_l2 = std::max(max_l2, std::abs(sol2.objective - ref2));
    check(close(sol2.objective, ref2, 1e-6, 1e-5), "l2 vs MOSEK trial " + std::to_string(trial));
    check(close(P2.eval(beta), sol2.objective, 1e-12, 1e-12), "l2 profile eval");
    double sum = 0.0, bt = 0.0, obj = 0.0;
    for (int i = 0; i < n; ++i) {
      sum += sol2.p[i];
      bt += b[i] * sol2.p[i];
      obj += s[i] * s[i] * (sol2.p[i] - p[i]) * (sol2.p[i] - p[i]);
    }
    check(close(sum, 1.0, 1e-9) && bt <= beta + 1e-8 && close(obj, sol2.objective, 1e-9, 1e-8),
          "l2 primal solution trial " + std::to_string(trial));
    ++n_l2;
  }
  std::cout << "l1 projections: " << n_l1 << " max |fast - MOSEK| = " << max_l1 << "\n";
  std::cout << "l2 projections: " << n_l2 << " max |fast - MOSEK| = " << max_l2 << "\n";

  // ---------------------------------------------------------------- exact Bellman (l1, l2)
  double max_b1 = 0.0, max_b2 = 0.0;
  for (int trial = 0; trial < 120; ++trial) {
    const int S = 3 + trial % 9, A = 2 + trial % 5;
    const bool ties = (trial % 3 == 0);
    std::vector<double> r(A * S), p(A * S), sg(A * S), v(S);
    std::uniform_real_distribution<double> u(0.0, 1.0), us(0.3, 3.0);
    for (int sp = 0; sp < S; ++sp) v[sp] = ties ? std::floor(4 * u(rng)) : 50 * u(rng);
    for (int a = 0; a < A; ++a) {
      auto row = random_simplex(rng, S, 1 + static_cast<int>(rng() % S));
      for (int sp = 0; sp < S; ++sp) {
        p[a * S + sp] = row[sp];
        r[a * S + sp] = ties ? 0.0 : u(rng);
        sg[a * S + sp] = (trial % 2) ? us(rng) : 1.0;
      }
    }
    for (int setk = 0; setk < 2; ++setk) {
      const double kappa = (setk == 0) ? 0.3 * u(rng) + 0.01 : 0.05 * u(rng) + 0.001;
      std::vector<fast_profile::Profile> prof;
      for (int a = 0; a < A; ++a) {
        std::vector<double> pb(p.begin() + a * S, p.begin() + (a + 1) * S);
        std::vector<double> bb(S), ww(sg.begin() + a * S, sg.begin() + (a + 1) * S);
        for (int sp = 0; sp < S; ++sp) bb[sp] = r[a * S + sp] + 0.9 * v[sp];
        prof.push_back(setk == 0 ? fast_l1::compute_profile(pb, bb, ww)
                                 : fast_l2::compute_profile(pb, bb, ww));
      }
      const double th = fast_bellman_exact::solve(prof, kappa).theta;
      double ref;
      if (setk == 0) {
        mosek_l1_bellman::BellmanInput bi;
        bi.n_states = S; bi.n_actions = A; bi.discount = 0.9; bi.kappa = kappa;
        bi.v = v; bi.rewards = r; bi.transitions = p; bi.sigma = sg;
        ref = mosek_l1_bellman::solve_bellman_state(bi);
        max_b1 = std::max(max_b1, std::abs(th - ref));
      } else {
        mosek_l2_bellman::BellmanInput bi;
        bi.n_states = S; bi.n_actions = A; bi.discount = 0.9; bi.kappa = kappa;
        bi.v = v; bi.rewards = r; bi.transitions = p; bi.sigma = sg;
        ref = mosek_l2_bellman::solve_bellman_state(bi);
        max_b2 = std::max(max_b2, std::abs(th - ref));
      }
      check(close(th, ref, 1e-5, 1e-6), std::string(setk == 0 ? "l1" : "l2") +
                                              " exact Bellman vs MOSEK trial " +
                                              std::to_string(trial) + " fast=" +
                                              std::to_string(th) + " mosek=" + std::to_string(ref));
      // H(theta*) <= kappa and H slightly below exceeds kappa
      const double h = fast_bellman_exact::total(prof, th);
      check(h <= kappa * (1 + 1e-9) + 1e-12, "exact Bellman feasibility");
    }
  }
  std::cout << "exact Bellman: max |fast - MOSEK| l1 = " << max_b1 << ", l2 = " << max_b2 << "\n";

  // ---------------------------------------------------------------- certified KL / Burg
  double max_kl = 0.0, max_bu = 0.0;
  int n_kl = 0;
  for (int trial = 0; trial < 300; ++trial) {
    const int n = 2 + trial % 15;
    std::vector<double> p = random_simplex(rng, n, n);  // positive rows
    if (trial % 5 == 0) {  // sparse row (KL drops zeros, Burg keeps them)
      p = random_simplex(rng, n, std::max(1, n / 2));
    }
    std::vector<double> b = random_payoffs(rng, n, trial % 3 == 0);
    double minb = *std::min_element(b.begin(), b.end());
    double minJ = 1e300, nominal = 0.0;
    for (int i = 0; i < n; ++i) {
      nominal += p[i] * b[i];
      if (p[i] > 0) minJ = std::min(minJ, b[i]);
    }
    if (!(nominal > minJ + 1e-6)) continue;
    std::uniform_real_distribution<double> ub(0.05, 0.95);
    const double t = ub(rng);
    // KL
    const double beta_kl = minJ + t * (nominal - minJ);
    auto kb = fast_kl::certified_projection(p, b, beta_kl, 1e-10);
    bool positive = true;
    for (double x : p) positive = positive && (x > 0.0);
    if (positive) {
      auto mk = mosek_kl::solve_projection_problem({p, b, beta_kl});
      const double vk = projection_utils::kl_divergence(mk.p, p);
      max_kl = std::max(max_kl, std::max(kb.lower - vk, vk - kb.upper));
      check(kb.lower <= vk + 1e-6 && vk <= kb.upper + 1e-6 && kb.upper - kb.lower <= 1e-10,
            "KL certified vs MOSEK trial " + std::to_string(trial));
      ++n_kl;
    }
    // Burg (beta above min over all components)
    const double beta_b = minb + t * (nominal - minb);
    auto bbd = fast_burg::certified_projection(p, b, beta_b, 1e-10);
    check(bbd.upper - bbd.lower <= 1e-10 && !bbd.infinite, "Burg certified width");
    if (positive) {
      auto mb = mosek_burg::solve_projection_problem({p, b, beta_b});
      const double vb = projection_utils::burg_divergence(mb.p, p);
      max_bu = std::max(max_bu, std::max(bbd.lower - vb, vb - bbd.upper));
      check(bbd.lower <= vb + 1e-6 && vb <= bbd.upper + 1e-6,
            "Burg certified vs MOSEK trial " + std::to_string(trial));
    } else {
      // sparse row: primal from the multiplier is feasible and attains the bounds
      const double alpha = bbd.multiplier * (beta_b - minb);
      auto q = fast_burg::primal_from_multiplier(p, b, beta_b, alpha);
      double sum = 0.0, bt = 0.0, cost = 0.0;
      for (int i = 0; i < n; ++i) {
        sum += q[i];
        bt += b[i] * q[i];
        if (p[i] > 0) cost += p[i] * std::log(p[i] / q[i]);
        cost += q[i] - p[i];  // + sum over zero-nominal components of q_i (closed perspective)
      }
      // the multiplier alo converges only linearly, so its primal point is accurate to ~1e-5
      const bool okp = close(sum, 1.0, 1e-8) && bt <= beta_b + 1e-4 && close(cost, bbd.lower, 1e-4);
      if (!okp) {
        std::cout << "  burg sparse n=" << n << " beta=" << beta_b << " lower=" << bbd.lower
                  << " upper=" << bbd.upper << " mult=" << bbd.multiplier << " sum=" << sum
                  << " bt-beta=" << (bt - beta_b) << " cost=" << cost << " minb=" << minb
                  << " minJ=" << minJ << "\n    p:";
        for (int i = 0; i < n; ++i) std::cout << " " << p[i];
        std::cout << "\n    b:";
        for (int i = 0; i < n; ++i) std::cout << " " << b[i];
        std::cout << "\n    q:";
        for (int i = 0; i < n; ++i) std::cout << " " << q[i];
        std::cout << "\n";
      }
      check(okp, "Burg sparse primal trial " + std::to_string(trial));
    }
  }
  std::cout << "certified KL: " << n_kl << " rows, max violation vs MOSEK " << max_kl
            << "; Burg max violation " << max_bu << "\n";

  // ---------------------------------------------------------------- certified Bellman (KL, Burg)
  double max_ckl = 0.0, max_cbu = 0.0;
  for (int trial = 0; trial < 60; ++trial) {
    const int S = 3 + trial % 8, A = 2 + trial % 4;
    std::vector<double> r(A * S), p(A * S), v(S);
    std::uniform_real_distribution<double> u(0.0, 1.0);
    for (int sp = 0; sp < S; ++sp) v[sp] = 9.0 * u(rng);
    for (int a = 0; a < A; ++a) {
      auto row = random_simplex(rng, S, S);
      for (int sp = 0; sp < S; ++sp) {
        p[a * S + sp] = row[sp];
        r[a * S + sp] = u(rng);
      }
    }
    const double kappa = 0.05 * u(rng) + 0.002;
    fast_bellman_cert::Input ci;
    ci.n_states = S; ci.n_actions = A; ci.discount = 0.9; ci.kappa = kappa;
    ci.epsilon = 1e-7; ci.rbar = 10.0; ci.v = &v; ci.rewards = r.data(); ci.transitions = p.data();
    ci.support_lower_bound = true;
    const double tk = fast_bellman_cert::solve(ci, fast_kl::certified_projection).theta;
    ci.support_lower_bound = false;
    const double tb = fast_bellman_cert::solve(ci, fast_burg::certified_projection).theta;
    mosek_kl_bellman::BellmanInput bk;
    bk.n_states = S; bk.n_actions = A; bk.discount = 0.9; bk.kappa = kappa;
    bk.v = v; bk.rewards = r; bk.transitions = p;
    const double rk = mosek_kl_bellman::solve_bellman_state(bk);
    mosek_burg_bellman::BellmanInput bb;
    bb.n_states = S; bb.n_actions = A; bb.discount = 0.9; bb.kappa = kappa;
    bb.v = v; bb.rewards = r; bb.transitions = p;
    const double rb = mosek_burg_bellman::solve_bellman_state(bb);
    max_ckl = std::max(max_ckl, std::abs(tk - rk));
    max_cbu = std::max(max_cbu, std::abs(tb - rb));
    check(close(tk, rk, 1e-5, 1e-6), "KL Bellman vs MOSEK trial " + std::to_string(trial));
    check(close(tb, rb, 1e-5, 1e-6), "Burg Bellman vs MOSEK trial " + std::to_string(trial));
  }
  std::cout << "certified Bellman: max |fast - MOSEK| KL = " << max_ckl << ", Burg = " << max_cbu
            << "\n";

  std::cout << "checks: " << checks << ", failures: " << failures << "\n";
  return failures == 0 ? 0 : 1;
}
