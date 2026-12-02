// Numerical experiments of the revised manuscript (Section 6 and Appendix B).
//
// One binary for the three experiments of Section 6 (projection, Bellman, value iteration),
// the four ambiguity sets (l1, l2, kl, burg) and all methods:
//   fast      our algorithms (revised paper): l1/l2 exact Bellman updates (Theorem 2 with the
//             profiles of Theorems 3 and 5), KL/Burg bisection of Theorem 1 with certified
//             projections (Theorems 6 and 7);
//   cplex, gurobi, mosek   the solver formulations of the original code base (unchanged);
//   homotopy  the homotopy method of Ho et al. (l1 only; original code, unchanged);
//   fom       first-order VI of Grand-Clement and Kroer (2021) (kl and l2, VI only);
//   reference high-accuracy runs of our algorithms (for the accuracy tables).
// Protocol as in the original drivers (tests/runtime/*), with two changes:
//   * rewards are shifted to be non-negative (r <- r - min r if min r < 0), for all methods;
//   * outputs contain the values needed for the accuracy table (Appendix B).
// KL/Burg nominal rows are smoothed for all methods as before: p <- (p + 1/(10S)) / (1 + 1/10).

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <memory>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#include <ilcplex/ilocplex.h>
#include "gurobi_c++.h"

#include "algorithms/mdp.hpp"
#include "algorithms/projection_utils.hpp"
#include "algorithms/fast/profile/profile.hpp"
#include "algorithms/fast/l1/profile/profile.hpp"
#include "algorithms/fast/l1/projection/project.hpp"
#include "algorithms/fast/l2/profile/profile.hpp"
#include "algorithms/fast/kl/projection/certified.hpp"
#include "algorithms/fast/burg/projection/certified.hpp"
#include "algorithms/fast/bellman/exact.hpp"
#include "algorithms/fast/bellman/certified.hpp"
#include "algorithms/homotopy/bellman/bellman.hpp"
#include "algorithms/first_order/fom_vi.hpp"
#include "algorithms/cplex/l1/bellman/bellman.hpp"
#include "algorithms/cplex/l2/bellman/bellman.hpp"
#include "algorithms/gurobi/l1/bellman/bellman.hpp"
#include "algorithms/gurobi/l2/bellman/bellman.hpp"
#include "algorithms/mosek/l1/bellman/bellman.hpp"
#include "algorithms/mosek/l2/bellman/bellman.hpp"
#include "algorithms/mosek/kl/bellman/bellman.hpp"
#include "algorithms/mosek/burg/bellman/bellman.hpp"
#include "algorithms/cplex/l1/projection/project.hpp"
#include "algorithms/cplex/l2/projection/project.hpp"
#include "algorithms/gurobi/l1/projection/project.hpp"
#include "algorithms/gurobi/l2/projection/project.hpp"
#include "algorithms/mosek/l1/projection/project.hpp"
#include "algorithms/mosek/l2/projection/project.hpp"
#include "algorithms/mosek/kl/projection/project.hpp"
#include "algorithms/mosek/burg/projection/project.hpp"

namespace {

using Clock = std::chrono::steady_clock;
constexpr double kInf = std::numeric_limits<double>::infinity();

struct Args {
  std::string experiment, set, method, instance, amb, out, ref;
  double time_limit = 86400.0;
  double tol = 1e-4;       // VI stopping tolerance
  double eps = 1e-6;       // accuracy of the KL/Burg Bellman iterates (Theorem 1)
  double proj_delta = 1e-10;  // accuracy of standalone KL/Burg projections
  int fom_p = 2, fom_q = 2;
  double fom_target = -1.0;
};

double seconds_since(Clock::time_point t0) {
  return std::chrono::duration<double>(Clock::now() - t0).count();
}

std::string fmt(double x) {
  std::ostringstream os;
  os << std::setprecision(17) << x;
  return os.str();
}

// ---------------------------------------------------------------- instance data
struct Instance {
  int S = 0, A = 0;
  double discount = 0.0, kappa = 0.0, reward_shift = 0.0, rbar = 0.0;
  std::vector<double> rewards, transitions, sigma;  // global index (s*A + a)*S + sp
};

Instance load_instance(const Args& args) {
  mdp::AmbiguousMDP data = mdp::load_mdp_amb(
      (std::filesystem::path(args.instance) / "nominal.mdp").string(), args.amb);
  Instance in;
  in.S = data.mdp.n_states;
  in.A = data.mdp.n_actions;
  in.discount = data.mdp.discount;
  in.rewards = data.mdp.rewards;
  in.transitions = data.mdp.transitions;
  double rmin = kInf;
  for (double r : in.rewards) rmin = std::min(rmin, r);
  if (rmin < 0.0) {
    in.reward_shift = -rmin;
    for (double& r : in.rewards) r -= rmin;
  }
  double rmax = 0.0;
  for (double r : in.rewards) rmax = std::max(rmax, r);
  in.rbar = (rmax > 0.0 ? rmax : 1.0) / (1.0 - in.discount);
  if (args.set == "l1") {
    in.kappa = data.amb.kappa_l1;
    in.sigma = data.amb.sigma_l1;
  } else if (args.set == "l2") {
    in.kappa = data.amb.kappa_l2;
    in.sigma = data.amb.sigma_l2;
  } else if (args.set == "kl" || args.set == "burg") {
    in.kappa = (args.set == "kl") ? data.amb.kappa_kl : data.amb.kappa_burg;
    const int S = in.S, A = in.A;
    const double bump = 1.0 / (10.0 * S);
    for (int s = 0; s < S; ++s) {
      for (int a = 0; a < A; ++a) {
        double sum = 0.0;
        for (int sp = 0; sp < S; ++sp) {
          const int k = mdp::index(s, a, sp, S, A);
          in.transitions[k] += bump;
          sum += in.transitions[k];
        }
        for (int sp = 0; sp < S; ++sp) in.transitions[mdp::index(s, a, sp, S, A)] /= sum;
      }
    }
  } else {
    throw std::runtime_error("unknown set " + args.set);
  }
  return in;
}

// Rows of state s in local order (a, sp).
void state_rows(const Instance& in, int s, std::vector<double>& r, std::vector<double>& p,
                std::vector<double>& sig) {
  const int S = in.S, A = in.A;
  r.assign(A * S, 0.0);
  p.assign(A * S, 0.0);
  sig.assign(in.sigma.empty() ? 0 : A * S, 1.0);
  for (int a = 0; a < A; ++a) {
    for (int sp = 0; sp < S; ++sp) {
      const int g = mdp::index(s, a, sp, S, A);
      r[a * S + sp] = in.rewards[g];
      p[a * S + sp] = in.transitions[g];
      if (!in.sigma.empty()) sig[a * S + sp] = in.sigma[g];
    }
  }
}

// ---------------------------------------------------------------- solver environments
struct Envs {
  std::unique_ptr<IloEnv> cplex;
  std::unique_ptr<GRBEnv> gurobi;
};

Envs make_envs(const std::string& method) {
  Envs e;
  if (method == "cplex") e.cplex = std::make_unique<IloEnv>();
  if (method == "gurobi") {
    e.gurobi = std::make_unique<GRBEnv>(true);
    e.gurobi->set(GRB_IntParam_OutputFlag, 0);
    e.gurobi->set(GRB_IntParam_Threads, 1);
    e.gurobi->start();
  }
  return e;
}

// ---------------------------------------------------------------- Bellman operators
// One robust Bellman update of state s for the value vector v.
struct BellmanCtx {
  const Instance& in;
  const Args& args;
  Envs& envs;
  std::vector<double> r, p, sig;  // scratch
};

double fast_bellman_state(const Instance& in, const std::string& set, int s,
                          const std::vector<double>& v, double eps,
                          const std::vector<double>& r, const std::vector<double>& p,
                          const std::vector<double>& sig) {
  const int S = in.S, A = in.A;
  if (set == "l1" || set == "l2") {
    thread_local std::vector<fast_profile::Profile> profiles;
    thread_local std::vector<double> pb, b, w;
    profiles.clear();
    profiles.reserve(A);
    pb.resize(S);
    b.resize(S);
    w.resize(S);
    for (int a = 0; a < A; ++a) {
      for (int sp = 0; sp < S; ++sp) {
        pb[sp] = p[a * S + sp];
        b[sp] = r[a * S + sp] + in.discount * v[sp];
        w[sp] = sig.empty() ? 1.0 : sig[a * S + sp];
      }
      profiles.push_back(set == "l1" ? fast_l1::compute_profile(pb, b, w)
                                     : fast_l2::compute_profile(pb, b, w));
    }
    return fast_bellman_exact::solve(profiles, in.kappa).theta;
  }
  fast_bellman_cert::Input ci;
  ci.n_states = S;
  ci.n_actions = A;
  ci.discount = in.discount;
  ci.kappa = in.kappa;
  ci.epsilon = eps;
  ci.rbar = in.rbar;
  ci.support_lower_bound = (set == "kl");
  ci.v = &v;
  ci.rewards = r.data();
  ci.transitions = p.data();
  if (set == "kl") return fast_bellman_cert::solve(ci, fast_kl::certified_projection).theta;
  return fast_bellman_cert::solve(ci, fast_burg::certified_projection).theta;
}

double solver_bellman_state(const Instance& in, const std::string& set,
                            const std::string& method, Envs& envs,
                            const std::vector<double>& v, const std::vector<double>& r,
                            const std::vector<double>& p, const std::vector<double>& sig) {
  const int S = in.S, A = in.A;
#define FILL_INPUT(NS)            \
  NS::BellmanInput bi;            \
  bi.n_states = S;                \
  bi.n_actions = A;               \
  bi.discount = in.discount;      \
  bi.kappa = in.kappa;            \
  bi.v = v;                       \
  bi.rewards = r;                 \
  bi.transitions = p;
  if (set == "l1") {
    if (method == "cplex") { FILL_INPUT(cplex_l1_bellman) bi.sigma = sig; return cplex_l1_bellman::solve_bellman_state(bi, *envs.cplex); }
    if (method == "gurobi") { FILL_INPUT(gurobi_l1_bellman) bi.sigma = sig; return gurobi_l1_bellman::solve_bellman_state(bi, *envs.gurobi); }
    if (method == "mosek") { FILL_INPUT(mosek_l1_bellman) bi.sigma = sig; return mosek_l1_bellman::solve_bellman_state(bi); }
    if (method == "homotopy") { FILL_INPUT(homotopy_l1_bellman) bi.sigma = sig; return homotopy_l1_bellman::solve_bellman_state(bi); }
  } else if (set == "l2") {
    if (method == "cplex") { FILL_INPUT(cplex_l2_bellman) bi.sigma = sig; return cplex_l2_bellman::solve_bellman_state(bi, *envs.cplex); }
    if (method == "gurobi") { FILL_INPUT(gurobi_l2_bellman) bi.sigma = sig; return gurobi_l2_bellman::solve_bellman_state(bi, *envs.gurobi); }
    if (method == "mosek") { FILL_INPUT(mosek_l2_bellman) bi.sigma = sig; return mosek_l2_bellman::solve_bellman_state(bi); }
  } else if (set == "kl") {
    if (method == "mosek") { FILL_INPUT(mosek_kl_bellman) return mosek_kl_bellman::solve_bellman_state(bi); }
  } else if (set == "burg") {
    if (method == "mosek") { FILL_INPUT(mosek_burg_bellman) return mosek_burg_bellman::solve_bellman_state(bi); }
  }
#undef FILL_INPUT
  throw std::runtime_error("unsupported method " + method + " for set " + set);
}

// ---------------------------------------------------------------- random value vector
// Same protocol as the original drivers: std::mt19937 rng(0), v ~ U[0, rmax / (1 - lambda)].
std::vector<double> random_values(const Instance& in, std::mt19937& rng) {
  double rmax = 0.0;
  for (double r : in.rewards) rmax = std::max(rmax, r);
  const double vmax = rmax / (1.0 - in.discount);
  std::uniform_real_distribution<double> dist(0.0, vmax);
  std::vector<double> V(in.S);
  for (int i = 0; i < in.S; ++i) V[i] = dist(rng);
  return V;
}

void write_header(std::ofstream& os, const Args& args, const Instance& in) {
  os << "# experiment=" << args.experiment << " set=" << args.set << " method=" << args.method
     << " instance=" << args.instance << " amb=" << args.amb << " S=" << in.S << " A=" << in.A
     << " kappa=" << fmt(in.kappa) << " reward_shift=" << fmt(in.reward_shift)
     << " rbar=" << fmt(in.rbar) << "\n";
}

// ---------------------------------------------------------------- experiment: projection
void run_projection(const Args& args) {
  Instance in = load_instance(args);
  Envs envs = make_envs(args.method);
  const int S = in.S, A = in.A;
  std::mt19937 rng(0);
  std::vector<double> V = random_values(in, rng);
  const double minV = *std::min_element(V.begin(), V.end());

  std::ofstream os(args.out + ".tsv");
  write_header(os, args, in);
  os << "s\ta\tbeta\ttime_us\tvalue\tlower\tupper\tcons_res\tsum_res\tmin_p\tstatus\n";
  for (int s = 0; s < S; ++s) {
    for (int a = 0; a < A; ++a) {
      std::vector<double> pbar(S), w(S, 1.0);
      for (int sp = 0; sp < S; ++sp) {
        const int g = mdp::index(s, a, sp, S, A);
        pbar[sp] = in.transitions[g];
        if (!in.sigma.empty()) w[sp] = in.sigma[g];
      }
      double baseline = 0.0;
      for (int sp = 0; sp < S; ++sp) baseline += pbar[sp] * V[sp];
      const double beta = (baseline > minV) ? 0.5 * (baseline + minV) : baseline;
      double value = NAN, lower = NAN, upper = NAN;
      std::vector<double> sol;
      std::string status = "ok";
      double us = 0.0;
      try {
        const auto t0 = Clock::now();
        if (args.method == "fast" || args.method == "reference") {
          if (args.set == "l1") {
            fast_l1::ProjectionInput pi{pbar, V, w, beta};
            value = fast_l1::solve_projection_problem(pi).objective;
            us = seconds_since(t0) * 1e6;
            lower = upper = value;
          } else if (args.set == "l2") {
            auto res = fast_l2::solve_projection(pbar, V, w, beta);
            us = seconds_since(t0) * 1e6;
            value = lower = upper = res.objective;
            sol = res.p;
          } else {
            const double delta = (args.method == "reference") ? 1e-14 : args.proj_delta;
            auto pb = (args.set == "kl") ? fast_kl::certified_projection(pbar, V, beta, delta)
                                         : fast_burg::certified_projection(pbar, V, beta, delta);
            us = seconds_since(t0) * 1e6;
            lower = pb.lower;
            upper = pb.upper;
            value = 0.5 * (lower + upper);  // certified interval [lower, upper], no primal point
          }
        } else {
          if (args.set == "l1") {
            if (args.method == "cplex") sol = cplex_l1::solve_projection_problem({pbar, V, w, beta}, *envs.cplex).p;
            else if (args.method == "gurobi") sol = gurobi_l1::solve_projection_problem({pbar, V, w, beta}, *envs.gurobi).p;
            else if (args.method == "mosek") sol = mosek_l1::solve_projection_problem({pbar, V, w, beta}).p;
            else throw std::runtime_error("unsupported method");
          } else if (args.set == "l2") {
            if (args.method == "cplex") sol = cplex_l2::solve_projection_problem({pbar, V, w, beta}, *envs.cplex).p;
            else if (args.method == "gurobi") sol = gurobi_l2::solve_projection_problem({pbar, V, w, beta}, *envs.gurobi).p;
            else if (args.method == "mosek") sol = mosek_l2::solve_projection_problem({pbar, V, w, beta}).p;
            else throw std::runtime_error("unsupported method");
          } else if (args.set == "kl" && args.method == "mosek") {
            sol = mosek_kl::solve_projection_problem({pbar, V, beta}).p;
          } else if (args.set == "burg" && args.method == "mosek") {
            sol = mosek_burg::solve_projection_problem({pbar, V, beta}).p;
          } else {
            throw std::runtime_error("unsupported method");
          }
          us = seconds_since(t0) * 1e6;
        }
      } catch (const std::exception& exc) {
        status = std::string("error:") + exc.what();
        for (char& c : status) if (c == '\t' || c == '\n') c = ' ';
      }
      double cons = NAN, sres = NAN, pmin = NAN;
      if (!sol.empty()) {
        double bt = 0.0, sum = 0.0;
        pmin = kInf;
        for (int sp = 0; sp < S; ++sp) {
          bt += V[sp] * sol[sp];
          sum += sol[sp];
          pmin = std::min(pmin, sol[sp]);
        }
        cons = bt - beta;
        sres = sum - 1.0;
        if (std::isnan(value)) {
          if (args.set == "l1") {
            value = projection_utils::l1_distance(sol, pbar, w);
          } else if (args.set == "l2") {
            double t = 0.0;
            for (int sp = 0; sp < S; ++sp) {
              const double d = sol[sp] - pbar[sp];
              t += w[sp] * w[sp] * d * d;
            }
            value = t;
          } else if (args.set == "kl") {
            value = projection_utils::kl_divergence(sol, pbar);
          } else {
            value = projection_utils::burg_divergence(sol, pbar);
          }
        }
      }
      os << s << "\t" << a << "\t" << fmt(beta) << "\t" << fmt(us) << "\t" << fmt(value) << "\t"
         << fmt(lower) << "\t" << fmt(upper) << "\t" << fmt(cons) << "\t" << fmt(sres) << "\t"
         << fmt(pmin) << "\t" << status << "\n";
    }
  }
}

// ---------------------------------------------------------------- experiment: Bellman
void run_bellman(const Args& args) {
  Instance in = load_instance(args);
  Envs envs = make_envs(args.method);
  const int S = in.S, A = in.A;
  std::mt19937 rng(0);
  std::vector<double> V = random_values(in, rng);
  std::uniform_int_distribution<int> state_dist(0, S - 1);
  std::uniform_int_distribution<int> action_dist(0, A - 1);
  std::ofstream os(args.out + ".tsv");
  write_header(os, args, in);
  os << "sample\ts\ttime_us\tvalue\tstatus\n";
  std::vector<double> r, p, sig;
  for (int sample = 0; sample < 100; ++sample) {
    const int s = state_dist(rng);
    (void)action_dist(rng);  // drawn as in the original drivers (logging only)
    state_rows(in, s, r, p, sig);
    double value = NAN, us = 0.0;
    std::string status = "ok";
    try {
      const auto t0 = Clock::now();
      if (args.method == "fast") {
        value = fast_bellman_state(in, args.set, s, V, args.eps, r, p, sig);
      } else if (args.method == "reference") {
        value = fast_bellman_state(in, args.set, s, V, 1e-10, r, p, sig);
      } else {
        value = solver_bellman_state(in, args.set, args.method, envs, V, r, p, sig);
      }
      us = seconds_since(t0) * 1e6;
    } catch (const std::exception& exc) {
      status = std::string("error:") + exc.what();
      for (char& c : status) if (c == '\t' || c == '\n') c = ' ';
    }
    os << sample << "\t" << s << "\t" << fmt(us) << "\t" << fmt(value) << "\t" << status << "\n";
  }
}

// ---------------------------------------------------------------- experiment: value iteration
void run_vi(const Args& args) {
  Instance in = load_instance(args);
  Envs envs = make_envs(args.method);
  const int S = in.S, A = in.A;
  std::ofstream summary(args.out + ".summary");
  write_header(summary, args, in);
  std::vector<double> v(S, 0.0), v_next(S, 0.0);
  std::string status = "ok";
  long long iterations = 0;
  double last_change = NAN;
  const auto t0 = Clock::now();

  if (args.method == "fom") {
    if (!(args.set == "kl" || args.set == "l2")) throw std::runtime_error("fom: kl or l2 only");
    if (args.set == "l2") {
      for (double sgm : in.sigma) {
        if (sgm != 1.0) throw std::runtime_error("fom: l2 requires unit weights (ellipsoid)");
      }
    }
    std::vector<double> vref;
    if (!args.ref.empty()) {
      std::ifstream is(args.ref);
      double x;
      while (is >> x) vref.push_back(x);
      if (static_cast<int>(vref.size()) != S) throw std::runtime_error("fom: invalid reference");
    }
    fom_vi::Params prm;
    prm.p = args.fom_p;
    prm.q = args.fom_q;
    prm.tolerance = args.tol;
    prm.time_limit = args.time_limit;
    prm.v_ref = vref.empty() ? nullptr : &vref;
    prm.target_error = args.fom_target;
    std::ofstream trace(args.out + ".trace");
    trace << "epoch\titerations\tseconds\tmax_change\terr_ref\n";
    // budget: sum_a KL <= kappa (KL); sum_a (1/2)||.||^2 <= kappa / 2 (l2 with unit weights)
    const double budget = (args.set == "kl") ? in.kappa : 0.5 * in.kappa;
    fom_vi::Result fr = fom_vi::solve(S, A, in.discount, in.rewards, in.transitions, budget,
                                      args.set == "kl" ? fom_vi::SetType::KL
                                                       : fom_vi::SetType::Ellipsoid,
                                      prm);
    for (const auto& tp : fr.trace) {
      trace << tp.epoch << "\t" << tp.iterations << "\t" << fmt(tp.seconds) << "\t"
            << fmt(tp.max_change) << "\t" << fmt(tp.err_ref) << "\n";
    }
    v = fr.v;
    iterations = fr.epochs;
    last_change = fr.trace.empty() ? NAN : fr.trace.back().max_change;
    status = fr.timed_out ? "timeout" : (fr.reached_target ? "target" : (fr.converged ? "ok" : "stopped"));
    summary << "fom_iterations_per_state=" << fr.iterations << "\n";
  } else {
    const bool reference = (args.method == "reference");
    // Reference runs: the l1/l2 updates are exact, so a tolerance of 1e-10 is reachable. The
    // KL/Burg updates are only epsilon-accurate, so the tolerance must exceed their error, or
    // successive iterates can keep changing at the level of epsilon: tolerance 1e-8 with
    // epsilon = 1e-10, which bounds the error of the result by about 1e-6 for lambda = 0.99.
    const bool exact = (args.set == "l1" || args.set == "l2");
    const double tol = reference ? (exact ? 1e-10 : 1e-8) : args.tol;
    const double eps = reference ? 1e-10 : args.eps;
    std::vector<std::vector<double>> R(S), P(S), SG(S);
    for (int s = 0; s < S; ++s) state_rows(in, s, R[s], P[s], SG[s]);
    try {
      double change;
      do {
        change = 0.0;
        for (int s = 0; s < S; ++s) {
          double val;
          if (args.method == "fast" || reference) {
            val = fast_bellman_state(in, args.set, s, v, eps, R[s], P[s], SG[s]);
          } else {
            val = solver_bellman_state(in, args.set, args.method, envs, v, R[s], P[s], SG[s]);
          }
          v_next[s] = val;
          change = std::max(change, std::abs(val - v[s]));
          if (seconds_since(t0) > args.time_limit) throw std::runtime_error("time limit");
        }
        v.swap(v_next);
        ++iterations;
        last_change = change;
      } while (change > tol);
    } catch (const std::exception& exc) {
      status = (std::string(exc.what()) == "time limit") ? "timeout" : std::string("error:") + exc.what();
      for (char& c : status) if (c == '\n') c = ' ';
    }
  }
  const double secs = seconds_since(t0);
  summary << "status=" << status << "\n";
  summary << "iterations=" << iterations << "\n";
  summary << "seconds=" << fmt(secs) << "\n";
  summary << "last_change=" << fmt(last_change) << "\n";
  std::ofstream vo(args.out + ".v");
  for (double x : v) vo << fmt(x) << "\n";
}

}  // namespace

int main(int argc, char** argv) {
  Args args;
  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    auto next = [&]() -> std::string {
      if (i + 1 >= argc) throw std::runtime_error("missing value for " + a);
      return argv[++i];
    };
    if (a == "--experiment") args.experiment = next();
    else if (a == "--set") args.set = next();
    else if (a == "--method") args.method = next();
    else if (a == "--instance") args.instance = next();
    else if (a == "--amb") args.amb = next();
    else if (a == "--out") args.out = next();
    else if (a == "--ref") args.ref = next();
    else if (a == "--time-limit") args.time_limit = std::stod(next());
    else if (a == "--tol") args.tol = std::stod(next());
    else if (a == "--eps") args.eps = std::stod(next());
    else if (a == "--proj-delta") args.proj_delta = std::stod(next());
    else if (a == "--fom-p") args.fom_p = std::stoi(next());
    else if (a == "--fom-q") args.fom_q = std::stoi(next());
    else if (a == "--fom-target") args.fom_target = std::stod(next());
    else {
      std::cerr << "unknown argument " << a << "\n";
      return 2;
    }
  }
  try {
    std::filesystem::path outp(args.out);
    if (outp.has_parent_path()) std::filesystem::create_directories(outp.parent_path());
    if (args.experiment == "projection") run_projection(args);
    else if (args.experiment == "bellman") run_bellman(args);
    else if (args.experiment == "vi") run_vi(args);
    else throw std::runtime_error("unknown experiment " + args.experiment);
  } catch (const std::exception& exc) {
    std::cerr << "fatal: " << exc.what() << "\n";
    return 1;
  }
  return 0;
}
