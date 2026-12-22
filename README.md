# Fast Robust MDPs

**Revised manuscript (2026):** the algorithms, experiment scripts and results of the revised
manuscript are described in `README_REVISION.md`; the code of the first submission is tagged
`submission-1`.

This repository contains C++ implementations for robust Markov decision process
(MDP) algorithms, including fast projection operators, robust Bellman updates,
and value-iteration utilities. It also includes synthetic and benchmark
instances plus runtime and correctness tests.

## Repository layout

- `algorithms/`: Core algorithms (projections, Bellman operators, value
  iteration).
- `instances/`: Benchmark and synthetic MDP instances.
- `tests/`: Correctness tests, runtime benchmarks, and profiling utilities of
  the first submission.
- `revision/`: Experiment driver, analysis scripts and results of the revised
  manuscript (see `README_REVISION.md`).
- `lean/`: Lean 4 formalization of the statements and proofs of the
  manuscript's numbered results (see `lean/README.md`).

## Algorithms

- Projection operators for L1, L2, KL, and Burg ambiguity sets, with both
  solver-based (MOSEK/CPLEX/Gurobi) and fast custom implementations.
- Robust Bellman operators using the above ambiguity sets.
- A generic value-iteration loop in `algorithms/value_iteration.hpp`.

The algorithm folders of the first submission contain a `description.md` that
documents the model and method. The routines that the revision added are
documented in their header files and in `README_REVISION.md`; the
`description.md` files of `algorithms/fast` say which routines the experiments
of the revised manuscript use.

## Instances

- `instances/benchmarks/` contains standard MDP benchmarks. Each benchmark
  folder holds its generator and a `description.md`.
- `instances/synthetic/` describes the generated synthetic instances used for
  scaling studies.

The instance files themselves (`*.mdp`, `*.amb`) are not tracked in git. They
are attached to the GitHub release `revision-1` as `instances-2026-12-02.zip`,
which unzips into `instances/`.

See `instances/benchmarks/README.md` for detailed benchmark sources and
regeneration notes.

## Tests and benchmarks

The folder `tests/` belongs to the first submission. The tests and experiments
of the revised manuscript are in `revision/rerun` (see `README_REVISION.md`).

- `tests/correctness/`: Unit-style checks for algorithm correctness.
- `tests/runtime/`: Runtime benchmarks for projections, Bellman updates, and
  value iteration (each with a `description.md`).
- `tests/profiling/`: Profiling utilities and scripts.

## Solver dependencies

Some implementations require commercial solvers:
- MOSEK (Fusion API)
- Gurobi
- CPLEX

The fast projection/Bellman implementations do not require these solvers.

## Getting started

There is no single top-level build script in this repository. Most experiments
and benchmarks are driven by the C++ sources under `tests/` and by instance
files under `instances/`. The experiments of the revised manuscript have their
own driver and Makefile; `README_REVISION.md` describes how to build and run
them.
