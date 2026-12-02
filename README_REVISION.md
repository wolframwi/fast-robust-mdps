# Code and results of the revised manuscript

This repository accompanies "Efficient Algorithms for Robust Markov Decision Processes with
s-Rectangular Ambiguity Sets" (Ho, Petrik, Wiesemann). The code of the first submission is
tagged `submission-1`. The revision, developed on branch `revision-r1` and now on `main`, adds the
algorithms of the revised manuscript and the scripts and results of its numerical experiments
(Section 6 and Appendix B).

## What the revision adds

- `algorithms/fast/profile`, `fast/l1/profile`, `fast/l2/profile`: the projection profiles of
  the 1-norm and 2-norm projection problems, as piecewise polynomials (Sections 3 and 4).
- `algorithms/fast/bellman/exact`: the exact robust Bellman update for the norm-based
  ambiguity sets (Theorem 2).
- `algorithms/fast/bellman/certified`, `fast/kl/projection/certified`,
  `fast/burg/projection/certified`: the bisection of Theorem 1 with certified KL divergence and
  Burg entropy projections (Section 5).
- `algorithms/first_order/fom_vi`: the first-order value iteration of Grand-Clement and Kroer
  (AAAI 2021), re-implemented for the comparison in Section 6.
- `algorithms/cplex/*`: every CPLEX model now lives in its own Concert environment (the code of
  the first submission leaked memory across calls).
- `revision/rerun/`: the experiment driver, the job scripts, the analysis and the results.
- `revision/newton_outer_search/`: an auxiliary experiment (safeguarded Newton vs. bisection
  for the outer search of Theorem 1).

## Reproducing the experiments

1. **Build** (CPLEX 22.1.1, Gurobi 13.0 and MOSEK 11.1; adjust the paths in the Makefile):
   `cd revision/rerun/cpp && make`. Then `./test_fast` runs 4,205 checks against MOSEK
   (set `MOSEKLM_LICENSE_FILE`).
2. **Instances**: `instances/` holds their descriptions and the generators of the benchmark
   instances (see `instances/benchmarks/README.md`). The instance files themselves (`*.mdp`,
   `*.amb`; 752 MB) are not tracked in git: they are attached to the GitHub release
   `revision-1` as `instances-2026-12-02.zip`, which unzips into `instances/`.
3. **Jobs**: `make_manifest.py` writes `manifest.tsv` with one command per run. `run_jobs.py`
   runs them on one machine, and `hpc/*.pbs` with `hpc/run_index.py` run them on a PBS cluster.
   The timings of the paper come from AMD EPYC 7742 nodes, one core per run, with a limit of
   23.5 hours per value iteration.
4. **Analysis** (in `revision/rerun`):
   - `summarize_projections.py`: one summary row per projection run;
   - `analyze.py`: all medians and accuracies in `tables/summary.txt`;
   - `export_medians.py`: the same as `tables/medians.json`;
   - `make_tables.py`: the LaTeX rows of all tables of Section 6 and Appendix B, and of the
     full comparison with the first-order method (`tables/*.tex`);
   - `make_figures.py`: the figures of Section 6 (`figures/*.pdf`; needs matplotlib).

## Results

`revision/rerun/results-2026-12-02.zip` (10 MB) contains the results reported in the revised
manuscript. Unzip it in `revision/rerun` and run `export_medians.py`, `make_tables.py` and
`make_figures.py` to regenerate every table and figure of Section 6 and Appendix B; the
generated files are also included in `tables/` and `figures/`. The archive holds:

- `results/projection_summary.tsv`: per projection run (set, method, instance), the median
  time and the deviations from the reference values. The 10 million single projections
  (778 MB) are summarized; rerunning the jobs reproduces them.
- `results/bellman/`: every sampled Bellman update (time and value).
- `results/vi/`: the summary and the final value function of every value iteration, including
  the high-accuracy reference runs and the first-order method. The per-epoch traces of the
  first-order method (8.2 GB) are left out; its time to the target accuracy is in its summaries.
- `manifests/`, `hpc_logs/`: the job manifests and the per-job logs of the cluster runs.

