// Checks for the multiplier-returning projection copies (rev_projections.cpp):
//  (1) objective of the copy == objective of the unchanged repository code
//      (algorithms/fast/{kl,burg}/projection), and
//  (2) -multiplier of the copy matches a central finite difference of the
//      UNCHANGED repository objective in beta (i.e. it is the slope P'(beta)).
// Also reports how far the raw Burg alpha in [0,1) is from the slope (it is not
// the slope; the slope is -alpha/(beta - min b)).
//
// Usage: check_multipliers <instance_dir> [n_samples]

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <random>
#include <string>
#include <vector>

#include "algorithms/fast/burg/projection/project.hpp"
#include "algorithms/fast/kl/projection/project.hpp"
#include "algorithms/mdp.hpp"
#include "rev_projections.hpp"

int main(int argc, char** argv) {
  if (argc < 2) {
    std::fprintf(stderr, "usage: %s <instance_dir> [n_samples]\n", argv[0]);
    return 1;
  }
  const std::string dir = argv[1];
  const int n_samples = argc > 2 ? std::stoi(argv[2]) : 200;
  mdp::AmbiguousMDP data = mdp::load_mdp_amb(dir + "/nominal.mdp", dir + "/moderate.amb");
  const int S = data.mdp.n_states;
  const int A = data.mdp.n_actions;
  // smoothing exactly as in tests/runtime/bellman/{kl,burg} drivers
  std::vector<double> T = data.mdp.transitions;
  const double bump = 1.0 / (10.0 * S);
  for (int s = 0; s < S; ++s) {
    for (int a = 0; a < A; ++a) {
      double sum = 0.0;
      for (int sp = 0; sp < S; ++sp) {
        T[mdp::index(s, a, sp, S, A)] += bump;
        sum += T[mdp::index(s, a, sp, S, A)];
      }
      for (int sp = 0; sp < S; ++sp) T[mdp::index(s, a, sp, S, A)] /= sum;
    }
  }
  std::mt19937 rng(7);
  const double vmax = 1.0 / (1.0 - data.mdp.discount);
  std::uniform_real_distribution<double> U01(0.0, 1.0);
  std::uniform_int_distribution<int> sd(0, S - 1), ad(0, A - 1);
  const double qs[] = {1e-3, 1e-2, 0.1, 0.5, 0.9, 0.99};
  std::printf("| divergence | q | max abs(obj copy - obj repo) | max rel.err. FD(repo obj) vs -multiplier | max rel.err. FD vs -raw alpha (Burg) |\n");
  std::printf("|---|---|---|---|---|\n");
  for (int div = 0; div < 2; ++div) {
    for (double q : qs) {
      double max_obj = 0.0, max_rel = 0.0, max_raw = 0.0;
      for (int k = 0; k < n_samples; ++k) {
        std::vector<double> v(S);
        for (int i = 0; i < S; ++i) v[i] = vmax * U01(rng);
        const int s = sd(rng), a = ad(rng);
        std::vector<double> pbar(S), b(S);
        for (int sp = 0; sp < S; ++sp) {
          pbar[sp] = T[mdp::index(s, a, sp, S, A)];
          b[sp] = data.mdp.rewards[mdp::index(s, a, sp, S, A)] + data.mdp.discount * v[sp];
        }
        double bmin = *std::min_element(b.begin(), b.end());
        double mean = 0.0;
        for (int i = 0; i < S; ++i) mean += pbar[i] * b[i];
        const double beta = bmin + q * (mean - bmin);
        const double h = 1e-3 * std::min(beta - bmin, mean - beta);
        auto repo = [&](double x) {
          if (div == 0) return fast_kl::solve_projection_problem({pbar, b, x}).objective;
          return fast_burg::solve_projection_problem({pbar, b, x}).objective;
        };
        double obj_c = 0.0, mult = 0.0;
        if (div == 0) {
          auto r = rev_fast_kl::solve_projection_problem({pbar, b, beta});
          obj_c = r.objective;
          mult = r.multiplier;
        } else {
          auto r = rev_fast_burg::solve_projection_problem({pbar, b, beta});
          obj_c = r.objective;
          mult = r.multiplier;
        }
        const double obj_r = repo(beta);
        const double fd = (repo(beta + h) - repo(beta - h)) / (2.0 * h);
        max_obj = std::max(max_obj, std::abs(obj_c - obj_r));
        max_rel = std::max(max_rel, std::abs(fd + mult) / std::max(mult, 1e-300));
        if (div == 1) {
          const double raw = mult * (beta - bmin);
          max_raw = std::max(max_raw, std::abs(fd + raw) / std::max(std::abs(fd), 1e-300));
        }
      }
      std::printf("| %s | %g | %.2e | %.2e | %s |\n", div == 0 ? "kl" : "burg", q, max_obj,
                  max_rel, div == 1 ? std::to_string(max_raw).c_str() : "n/a");
    }
  }
  return 0;
}
