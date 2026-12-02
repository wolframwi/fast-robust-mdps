#include "bellman.hpp"

#include <stdexcept>

#include <ilcplex/ilocplex.h>
ILOSTLBEGIN

namespace cplex_l1_bellman {

double solve_bellman_state(const BellmanInput& input, ::IloEnv& env) {
  const int S = input.n_states;
  const int A = input.n_actions;
  if (S <= 0 || A <= 0) {
    throw std::runtime_error("cplex_l1_bellman: invalid dimensions");
  }
  if (static_cast<int>(input.v.size()) != S ||
      static_cast<int>(input.rewards.size()) != A * S ||
      static_cast<int>(input.transitions.size()) != A * S) {
    throw std::runtime_error("cplex_l1_bellman: invalid input sizes");
  }
  if (!input.sigma.empty() && static_cast<int>(input.sigma.size()) != A * S) {
    throw std::runtime_error("cplex_l1_bellman: sigma has wrong size");
  }

  // Revision r1: build each model in its own Concert environment and end it after the
  // solve. The original code created all objects in the shared environment `env` and never
  // ended them, so memory grew with every call (and CPLEX slowed down over long runs).
  (void)env;
  IloEnv lenv;
  try {
    IloModel model(lenv);
    IloNumVar t(lenv, -IloInfinity, IloInfinity);

    IloArray<IloNumVarArray> p(lenv, A);
    IloArray<IloNumVarArray> y(lenv, A);
    for (int a = 0; a < A; ++a) {
      p[a] = IloNumVarArray(lenv, S, 0.0, 1.0);
      y[a] = IloNumVarArray(lenv, S, 0.0, IloInfinity);
    }

    for (int a = 0; a < A; ++a) {
      IloExpr sum_p(lenv);
      for (int sp = 0; sp < S; ++sp) {
        sum_p += p[a][sp];
      }
      model.add(sum_p == 1.0);
      sum_p.end();
    }

    for (int a = 0; a < A; ++a) {
      IloExpr lhs(lenv);
      for (int sp = 0; sp < S; ++sp) {
        double z = input.rewards[a * S + sp] + input.discount * input.v[sp];
        lhs += p[a][sp] * z;
      }
      model.add(t >= lhs);
      lhs.end();
    }

    IloExpr budget(lenv);
    for (int a = 0; a < A; ++a) {
      for (int sp = 0; sp < S; ++sp) {
        double pbar = input.transitions[a * S + sp];
        model.add(y[a][sp] >= p[a][sp] - pbar);
        model.add(y[a][sp] >= pbar - p[a][sp]);
        double w = input.sigma.empty() ? 1.0 : input.sigma[a * S + sp];
        budget += w * y[a][sp];
      }
    }
    model.add(budget <= input.kappa);
    budget.end();

    model.add(IloMinimize(lenv, t));

    IloCplex cplex(model);
    cplex.setOut(lenv.getNullStream());
    cplex.setParam(IloCplex::Param::Threads, 1);
    if (!cplex.solve()) {
      throw std::runtime_error("CPLEX failed to solve L1 Bellman");
    }

    double result = cplex.getObjValue();
    lenv.end();
    return result;
  } catch (...) {
    lenv.end();
    throw;
  }
}

} // namespace cplex_l1_bellman
