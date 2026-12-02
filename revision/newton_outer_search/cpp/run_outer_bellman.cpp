// Experiment B: outer-search comparison inside the C++ code on the paper's instances.
//
// For one instance (nominal.mdp + moderate.amb), one divergence (kl|burg) and a set of
// value functions v, the driver samples states s and runs, for each Bellman update,
//   code    the UNCHANGED repository routine fast_bellman::solve_robust_bellman_state with
//           the UNCHANGED repository projection (bisection on [L, max_a max_i b_ai]);
//           projection calls are counted through the callback,
//   bis     rev_outer::bisection on [L, U], U = max_a b_a^T pbar_a, same stopping rule,
//   newton  rev_outer::safeguarded_newton (KL: evaluates f(L); Burg: f(L) = +inf),
//   skipL   (KL only) safeguarded Newton without the evaluation at L,
//   newton_acc  diagnostic: safeguarded Newton with the machine-precision variant of the
//           projections (solve_projection_problem_accurate),
// with the multiplier-returning copies of the repository projections (same algorithm and
// tolerances) for bis/newton/skipL.  All use epsilon = --eps (paper: 1e-6), kappa from the
// .amb file, and the same smoothing of the nominal rows as the repository drivers
// (pbar <- (pbar + 1/(10 S)) / 1.1).  The reference theta* is computed by rev_outer::bisection
// with the machine-precision projections and epsilon = max(--ref-eps, 64 DBL_EPSILON max(1,|U|)).
// Wall-clock times are medians over --repeats interleaved runs.
// --vcache DIR stores/reuses the value functions (one text file per div/instance/vmode).
//
// Value functions (--vmodes, comma separated):
//   random  v ~ U[0, r_max/(1-gamma)]^S (as in the repository's Bellman runtime drivers)
//   vi0     v = 0
//   vi10    v after 10 robust value iterations from v = 0
//   vinear  v after robust value iteration from v = 0 has reached max-change <= --vi-tol
//           (paper's VI tolerance 1e-4)
// (the VI iterates are computed with the safeguarded Newton operator at epsilon = --eps)
//
// Output: one CSV row per (vmode, sampled state).

#include <algorithm>
#include <cfloat>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iostream>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#include "algorithms/fast/bellman/bellman.hpp"
#include "algorithms/fast/burg/projection/project.hpp"
#include "algorithms/fast/kl/projection/project.hpp"
#include "algorithms/mdp.hpp"
#include "outer_search.hpp"
#include "rev_projections.hpp"

namespace {

using Clock = std::chrono::steady_clock;

double median(std::vector<double> x) {
  if (x.empty()) return std::nan("");
  std::sort(x.begin(), x.end());
  const size_t n = x.size();
  return n % 2 ? x[n / 2] : 0.5 * (x[n / 2 - 1] + x[n / 2]);
}

std::vector<std::string> split(const std::string& s, char sep) {
  std::vector<std::string> out;
  std::stringstream ss(s);
  std::string item;
  while (std::getline(ss, item, sep)) {
    if (!item.empty()) out.push_back(item);
  }
  return out;
}

struct Instance {
  int S = 0;
  int A = 0;
  double discount = 0.0;
  double kappa = 0.0;
  double r_max = 0.0;
  std::vector<std::vector<double>> rewards_by_state;      // S x (A*S)
  std::vector<std::vector<double>> transitions_by_state;  // S x (A*S), smoothed
};

Instance load(const std::string& dir, bool kl) {
  mdp::AmbiguousMDP data = mdp::load_mdp_amb(dir + "/nominal.mdp", dir + "/moderate.amb");
  Instance I;
  I.S = data.mdp.n_states;
  I.A = data.mdp.n_actions;
  I.discount = data.mdp.discount;
  I.kappa = kl ? data.amb.kappa_kl : data.amb.kappa_burg;
  const int S = I.S;
  const int A = I.A;
  std::vector<double> T = data.mdp.transitions;
  const double bump = 1.0 / (10.0 * static_cast<double>(S));
  for (int s = 0; s < S; ++s) {
    for (int a = 0; a < A; ++a) {
      double sum = 0.0;
      for (int sp = 0; sp < S; ++sp) {
        const int idx = mdp::index(s, a, sp, S, A);
        T[idx] += bump;
        sum += T[idx];
      }
      for (int sp = 0; sp < S; ++sp) {
        T[mdp::index(s, a, sp, S, A)] /= sum;
      }
    }
  }
  I.r_max = 0.0;
  for (double r : data.mdp.rewards) I.r_max = std::max(I.r_max, r);
  I.rewards_by_state.assign(S, std::vector<double>(A * S, 0.0));
  I.transitions_by_state.assign(S, std::vector<double>(A * S, 0.0));
  for (int s = 0; s < S; ++s) {
    for (int a = 0; a < A; ++a) {
      for (int sp = 0; sp < S; ++sp) {
        const int g = mdp::index(s, a, sp, S, A);
        I.rewards_by_state[s][a * S + sp] = data.mdp.rewards[g];
        I.transitions_by_state[s][a * S + sp] = T[g];
      }
    }
  }
  return I;
}

fast_bellman::BellmanStateInput make_input(const Instance& I, int s, const std::vector<double>& v,
                                           double eps) {
  fast_bellman::BellmanStateInput in;
  in.n_states = I.S;
  in.n_actions = I.A;
  in.discount = I.discount;
  in.kappa = I.kappa;
  in.epsilon = eps;
  in.lower_bound = -1.0;
  in.upper_bound = -1.0;
  in.v = v;
  in.rewards = I.rewards_by_state[s];
  in.transitions = I.transitions_by_state[s];
  return in;
}

}  // namespace

int main(int argc, char** argv) {
  std::string div = "kl";
  std::string instance;
  std::string vmodes_arg = "random,vi0,vi10,vinear";
  std::string out_path;
  int samples = 100;
  int repeats = 5;
  double eps = 1e-6;
  double ref_eps = 1e-11;
  double vi_tol = 1e-4;
  int vi_max = 5000;
  unsigned seed = 12345;
  std::string vcache;
  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    auto next = [&]() -> std::string {
      if (i + 1 >= argc) throw std::runtime_error("missing value for " + a);
      return argv[++i];
    };
    if (a == "--div") div = next();
    else if (a == "--instance") instance = next();
    else if (a == "--vmodes") vmodes_arg = next();
    else if (a == "--out") out_path = next();
    else if (a == "--samples") samples = std::stoi(next());
    else if (a == "--repeats") repeats = std::stoi(next());
    else if (a == "--eps") eps = std::stod(next());
    else if (a == "--ref-eps") ref_eps = std::stod(next());
    else if (a == "--vi-tol") vi_tol = std::stod(next());
    else if (a == "--vi-max") vi_max = std::stoi(next());
    else if (a == "--seed") seed = static_cast<unsigned>(std::stoul(next()));
    else if (a == "--vcache") vcache = next();
    else {
      std::cerr << "unknown argument " << a << "\n";
      return 1;
    }
  }
  if (instance.empty() || out_path.empty() || (div != "kl" && div != "burg")) {
    std::cerr << "usage: run_outer_bellman --div kl|burg --instance DIR --out FILE.csv "
                 "[--vmodes random,vi0,vi10,vinear] [--samples 100] [--repeats 5] "
                 "[--eps 1e-6] [--ref-eps 1e-11] [--vi-tol 1e-4] [--vi-max 5000] [--vcache DIR]\n";
    return 1;
  }
  const bool kl = (div == "kl");
  Instance I = load(instance, kl);
  const int S = I.S;
  const int A = I.A;

  // ---- projection callbacks ------------------------------------------------------------
  // Counters: projection calls and "active" projections (objective > 0, i.e. the
  // constraint b^T p <= beta is binding and the inner bisection on alpha runs).
  long long code_calls = 0;
  long long code_active = 0;
  long long rev_active = 0;
  fast_bellman::ProjectionFn code_proj;
  if (kl) {
    code_proj = [&code_calls, &code_active](const fast_bellman::ProjectionInput& in) {
      ++code_calls;
      fast_kl::ProjectionInput proj{*in.pbar, *in.b, in.beta};
      const double obj = fast_kl::solve_projection_problem(proj).objective;
      if (obj > 0.0) ++code_active;
      return obj;
    };
  } else {
    code_proj = [&code_calls, &code_active](const fast_bellman::ProjectionInput& in) {
      ++code_calls;
      fast_burg::ProjectionInput proj{*in.pbar, *in.b, in.beta};
      const double obj = fast_burg::solve_projection_problem(proj).objective;
      if (obj > 0.0) ++code_active;
      return obj;
    };
  }
  rev_outer::ProjFn rev_proj;
  if (kl) {
    rev_proj = [&rev_active](const rev_outer::ProjIn& in) {
      rev_fast_kl::ProjectionInput proj{*in.pbar, *in.b, in.beta};
      auto r = rev_fast_kl::solve_projection_problem(proj);
      if (r.objective > 0.0) ++rev_active;
      return rev_outer::ProjOut{r.objective, r.multiplier};
    };
  } else {
    rev_proj = [&rev_active](const rev_outer::ProjIn& in) {
      rev_fast_burg::ProjectionInput proj{*in.pbar, *in.b, in.beta};
      auto r = rev_fast_burg::solve_projection_problem(proj);
      if (r.objective > 0.0) ++rev_active;
      return rev_outer::ProjOut{r.objective, r.multiplier};
    };
  }
  rev_outer::ProjFn acc_proj;
  if (kl) {
    acc_proj = [&rev_active](const rev_outer::ProjIn& in) {
      rev_fast_kl::ProjectionInput proj{*in.pbar, *in.b, in.beta};
      auto r = rev_fast_kl::solve_projection_problem_accurate(proj);
      if (r.objective > 0.0) ++rev_active;
      return rev_outer::ProjOut{r.objective, r.multiplier};
    };
  } else {
    acc_proj = [&rev_active](const rev_outer::ProjIn& in) {
      rev_fast_burg::ProjectionInput proj{*in.pbar, *in.b, in.beta};
      auto r = rev_fast_burg::solve_projection_problem_accurate(proj);
      if (r.objective > 0.0) ++rev_active;
      return rev_outer::ProjOut{r.objective, r.multiplier};
    };
  }
  const rev_outer::AtL newton_mode = kl ? rev_outer::AtL::Evaluate : rev_outer::AtL::InfIfAttained;

  auto newton_op = [&](int s, const std::vector<double>& v) {
    rev_outer::Stats st;
    return rev_outer::safeguarded_newton(make_input(I, s, v, eps), rev_proj, newton_mode, &st);
  };

  // ---- value functions ------------------------------------------------------------------
  std::vector<std::string> vmodes = split(vmodes_arg, ',');
  std::vector<std::vector<double>> vs;
  std::vector<int> vi_iters;
  std::vector<double> vi_seconds;
  for (const auto& m : vmodes) {
    std::vector<double> v(S, 0.0);
    int iters = 0;
    auto t0 = Clock::now();
    std::string cache_file;
    if (!vcache.empty() && (m == "vi10" || m == "vinear")) {
      std::string name = instance;
      for (char& c : name) {
        if (c == '/' || c == '=' || c == '.') c = '_';
      }
      cache_file = vcache + "/" + div + "__" + name + "__" + m + ".txt";
      std::ifstream cin_v(cache_file);
      if (cin_v) {
        double secs = 0.0;
        cin_v >> iters >> secs;
        for (int i = 0; i < S; ++i) cin_v >> v[i];
        if (cin_v) {
          vi_seconds.push_back(secs);
          vi_iters.push_back(iters);
          vs.push_back(v);
          continue;
        }
        iters = 0;
        std::fill(v.begin(), v.end(), 0.0);
      }
    }
    if (m == "random") {
      std::mt19937 rng(0);
      const double vmax = (I.discount >= 1.0) ? I.r_max : I.r_max / (1.0 - I.discount);
      std::uniform_real_distribution<double> dist(0.0, vmax);
      for (int i = 0; i < S; ++i) v[i] = dist(rng);
    } else if (m == "vi0") {
      // v = 0
    } else if (m == "vi10" || m == "vinear") {
      std::vector<double> vn(S, 0.0);
      const int max_it = (m == "vi10") ? 10 : vi_max;
      double change = 0.0;
      do {
        change = 0.0;
        for (int s = 0; s < S; ++s) {
          vn[s] = newton_op(s, v);
          change = std::max(change, std::abs(vn[s] - v[s]));
        }
        v.swap(vn);
        ++iters;
      } while (iters < max_it && (m == "vi10" || change > vi_tol));
      if (m == "vinear" && change > vi_tol) {
        std::cerr << "warning: VI did not reach tolerance in " << iters << " iterations\n";
      }
    } else {
      std::cerr << "unknown vmode " << m << "\n";
      return 1;
    }
    vi_seconds.push_back(std::chrono::duration<double>(Clock::now() - t0).count());
    vi_iters.push_back(iters);
    vs.push_back(v);
    if (!cache_file.empty()) {
      std::filesystem::create_directories(vcache);
      std::ofstream cout_v(cache_file);
      cout_v.precision(17);
      cout_v << iters << " " << vi_seconds.back() << "\n";
      for (int i = 0; i < S; ++i) cout_v << v[i] << "\n";
    }
  }

  // ---- sampled states (same for all vmodes) ---------------------------------------------
  std::mt19937 srng(seed);
  std::uniform_int_distribution<int> sd(0, S - 1);
  std::vector<int> states(samples);
  for (int k = 0; k < samples; ++k) states[k] = sd(srng);

  std::ofstream out(out_path);
  out.precision(17);
  out << "instance,div,S,A,kappa,eps,vmode,vi_iters,vi_seconds,sample,s,L,U,U_code,theta_ref,"
         "code_val,code_evals,code_us,bis_val,bis_evals,bis_us,"
         "newton_val,newton_evals,newton_us,newton_steps,mid_steps,"
         "skipL_val,skipL_evals,skipL_us,"
         "code_active,bis_active,newton_active,skipL_active,"
         "newtonacc_val,newtonacc_evals,newtonacc_us,newtonacc_active,error\n";

  for (size_t mi = 0; mi < vmodes.size(); ++mi) {
    const auto& v = vs[mi];
    for (int k = 0; k < samples; ++k) {
      const int s = states[k];
      fast_bellman::BellmanStateInput in = make_input(I, s, v, eps);
      std::string err;
      double ref = std::nan(""), U_code = std::nan("");
      // reference and U_code
      try {
        U_code = -1e300;
        double absmax = 1.0;
        for (int a = 0; a < A; ++a) {
          for (int sp = 0; sp < S; ++sp) {
            absmax = std::max(absmax, std::abs(in.rewards[a * S + sp] + in.discount * v[sp]));
          }
        }
        fast_bellman::BellmanStateInput rin = in;
        rin.epsilon = std::max(ref_eps, 64.0 * DBL_EPSILON * absmax);
        rev_outer::Stats st;
        ref = rev_outer::bisection(rin, acc_proj, &st);
        for (int a = 0; a < A; ++a) {
          for (int sp = 0; sp < S; ++sp) {
            U_code = std::max(U_code, in.rewards[a * S + sp] + in.discount * v[sp]);
          }
        }
      } catch (const std::exception& e) {
        err += std::string("ref:") + e.what() + ";";
      }
      std::vector<double> t_code, t_bis, t_newt, t_skip, t_acc;
      double code_val = std::nan(""), bis_val = std::nan(""), newt_val = std::nan(""),
             skip_val = std::nan(""), acc_val = std::nan("");
      long long code_evals = -1;
      long long a_code = -1, a_bis = -1, a_newt = -1, a_skip = -1, a_acc = -1;
      rev_outer::Stats st_bis, st_newt, st_skip, st_acc;
      for (int r = 0; r < repeats; ++r) {
        // repository bisection (unchanged code)
        try {
          code_calls = 0;
          code_active = 0;
          auto t0 = Clock::now();
          code_val = fast_bellman::solve_robust_bellman_state(in, code_proj);
          t_code.push_back(std::chrono::duration<double, std::micro>(Clock::now() - t0).count());
          code_evals = code_calls / A;
          a_code = code_active;
        } catch (const std::exception& e) {
          if (r == 0) err += std::string("code:") + e.what() + ";";
        }
        try {
          rev_outer::Stats st;
          rev_active = 0;
          auto t0 = Clock::now();
          bis_val = rev_outer::bisection(in, rev_proj, &st);
          t_bis.push_back(std::chrono::duration<double, std::micro>(Clock::now() - t0).count());
          st_bis = st;
          a_bis = rev_active;
        } catch (const std::exception& e) {
          if (r == 0) err += std::string("bis:") + e.what() + ";";
        }
        try {
          rev_outer::Stats st;
          rev_active = 0;
          auto t0 = Clock::now();
          newt_val = rev_outer::safeguarded_newton(in, rev_proj, newton_mode, &st);
          t_newt.push_back(std::chrono::duration<double, std::micro>(Clock::now() - t0).count());
          st_newt = st;
          a_newt = rev_active;
        } catch (const std::exception& e) {
          if (r == 0) err += std::string("newton:") + e.what() + ";";
        }
        if (kl) {
          try {
            rev_outer::Stats st;
            rev_active = 0;
            auto t0 = Clock::now();
            skip_val = rev_outer::safeguarded_newton(in, rev_proj, rev_outer::AtL::Skip, &st);
            t_skip.push_back(std::chrono::duration<double, std::micro>(Clock::now() - t0).count());
            st_skip = st;
            a_skip = rev_active;
          } catch (const std::exception& e) {
            if (r == 0) err += std::string("skipL:") + e.what() + ";";
          }
        }
        try {
          rev_outer::Stats st;
          rev_active = 0;
          auto t0 = Clock::now();
          acc_val = rev_outer::safeguarded_newton(in, acc_proj, newton_mode, &st);
          t_acc.push_back(std::chrono::duration<double, std::micro>(Clock::now() - t0).count());
          st_acc = st;
          a_acc = rev_active;
        } catch (const std::exception& e) {
          if (r == 0) err += std::string("newton_acc:") + e.what() + ";";
        }
      }
      for (char& c : err) {
        if (c == ',') c = ' ';
      }
      out << instance << "," << div << "," << S << "," << A << "," << I.kappa << "," << eps << ","
          << vmodes[mi] << "," << vi_iters[mi] << "," << vi_seconds[mi] << "," << k << "," << s
          << "," << st_bis.L << "," << st_bis.U << "," << U_code << "," << ref << ","
          << code_val << "," << code_evals << "," << median(t_code) << ","
          << bis_val << "," << st_bis.evals << "," << median(t_bis) << ","
          << newt_val << "," << st_newt.evals << "," << median(t_newt) << ","
          << st_newt.newton_steps << "," << st_newt.mid_steps << ",";
      if (kl) {
        out << skip_val << "," << st_skip.evals << "," << median(t_skip) << ",";
      } else {
        out << newt_val << "," << st_newt.evals << "," << median(t_newt) << ",";
        a_skip = a_newt;
      }
      out << a_code << "," << a_bis << "," << a_newt << "," << a_skip << ",";
      out << acc_val << "," << st_acc.evals << "," << median(t_acc) << "," << a_acc << ",";
      out << err << "\n";
    }
  }
  return 0;
}
