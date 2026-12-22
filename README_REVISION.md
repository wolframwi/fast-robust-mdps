# Code and results of the revised manuscript

This repository accompanies "Efficient Algorithms for Robust Markov Decision Processes with
s-Rectangular Ambiguity Sets" (Ho, Petrik, Wiesemann). The code of the first submission is
tagged `submission-1`. The revision, on branch `main`, adds the algorithms of the revised
manuscript and the scripts and results of its numerical experiments (Section 6 and Appendix B).

## What the revision adds

- `algorithms/fast/profile/profile.{hpp,cpp}`, `algorithms/fast/l1/profile/profile.{hpp,cpp}`
  and `algorithms/fast/l2/profile/profile.{hpp,cpp}`: the projection profiles of the 1-norm
  and 2-norm projection problems, as piecewise polynomials (Sections 3 and 4).
- `algorithms/fast/bellman/exact.{hpp,cpp}`: the exact robust Bellman update for the
  norm-based ambiguity sets (Theorem 2).
- `algorithms/fast/bellman/certified.{hpp,cpp}`,
  `algorithms/fast/kl/projection/certified.{hpp,cpp}` and
  `algorithms/fast/burg/projection/certified.{hpp,cpp}`: the bisection of Theorem 1 with
  certified KL divergence and Burg entropy projections (Section 5).
- `algorithms/first_order/fom_vi.{hpp,cpp}`: the first-order value iteration of Grand-Clement
  and Kroer (AAAI 2021), re-implemented for the comparison in Section 6.
- `algorithms/cplex/*`: every CPLEX model now lives in its own Concert environment (the code of
  the first submission leaked memory across calls).
- `revision/rerun/`: the experiment driver, the job scripts, the analysis and the results.
- `revision/newton_outer_search/`: an auxiliary experiment (safeguarded Newton vs. bisection
  for the outer search of Theorem 1), which the manuscript does not report (see the
  `README.md` in that folder).
- `lean/`: a Lean 4 formalization of the statements and proofs of the manuscript's numbered
  results (see `lean/README.md`).

The header files document these routines. The experiments of the revised manuscript use them
together with `algorithms/fast/l1/projection/project.cpp`. They do not use `bellman.cpp` in
`algorithms/fast/bellman` and `project.cpp` in `algorithms/fast/{l2,kl,burg}/projection`,
which are the routines of the first submission.

## Scope of the implementation

- **Values.** The routines return the value of the robust Bellman update and the values of
  the projection problems, which is what Section 6 times. The 2-norm projection also returns
  its solution. The 1-norm projection returns its value only, and the projections for the
  KL divergence and the Burg entropy return an interval that contains the value, together
  with a multiplier. The policies of Corollary 1 and Theorem 1 are not implemented.
- **Search of Theorem 2.** `exact.cpp` evaluates the sum of the projection profiles at the
  median of the remaining breakpoints with one binary search per action, and it selects the
  median with `std::nth_element`. For A actions with at most N pieces each, this takes time
  O(A N + A log N log(A N)) per state. The bound O(A N) of Theorem 2 relies on the stored
  coefficient changes and the worst-case linear-time selection of its proof, which the
  implementation replaces by these simpler steps.
- **Floating-point arithmetic.** The guarantees of the manuscript hold in exact arithmetic,
  and the code uses double precision without outward rounding. The intervals of the KL
  divergence and Burg entropy projections therefore contain the projection values only up to
  rounding errors, and accuracies near or below these errors cannot be reached: the
  projection routines then stop at the resolution of the arithmetic (or after 400 bisection
  steps) with the interval that they have, and the outer bisection may not terminate. The
  norm-based routines detect ties with tolerances of about 1e-12, and their accuracy decreases
  on badly scaled rows. In a two-state example, the 2-norm value has seven correct digits for
  the weights 1 and 1e-5 and none for the weights 1 and 1e-8. At the smallest feasible cap,
  payoffs that differ by less than about 1e-11 without being equal lead to wrong 1-norm
  values, and the single-cap 1-norm routine can end with an exception.
- **Weights of the 2-norm.** Our routines take the weights sigma and minimize
  sum_i sigma_i^2 (p_i - pbar_i)^2. The solver interfaces for the 2-norm projection
  (`algorithms/{cplex,gurobi,mosek}/l2/projection`) take the squared weights instead. The
  experiment driver passes the same weights to all methods, which is correct for the unit
  weights of all instances of the manuscript; for other weights, pass their squares to these
  interfaces, as `revision/rerun/cpp/test_fast.cpp` does.

## Reproducing the experiments

1. **Build** (CPLEX 22.1.1, Gurobi 13.0 and MOSEK 11.1; adjust the paths in the Makefile):
   `cd revision/rerun/cpp && make`. Then `./test_fast` checks our routines against MOSEK on
   random instances, on regression cases and for consistency with each other (set
   `MOSEKLM_LICENSE_FILE`). It reports 4,205 checks on our build; the number depends on the
   random draws, which can differ between standard libraries.
2. **Instances**: `instances/` holds their descriptions and the generators of the benchmark
   instances (see `instances/benchmarks/README.md`). The instance files themselves (`*.mdp`,
   `*.amb`; 752 MB) are not tracked in git: they are attached to the GitHub release
   `revision-1` as `instances-2026-12-02.zip`, which unzips into `instances/`.
3. **Jobs** (in `revision/rerun`): `make_manifest.py` prints one line per run. The runs come
   in four phases: 0 = the reference value iterations, which are not timed; 1 = our methods,
   the homotopy method and the reference projections and Bellman updates; 2 = the solvers;
   3 = the first-order method, which stops at the accuracy that our value iteration reached on
   the same instance. The lines of phase 3 are only written once the results of phases 0 and 1
   exist, so that the manifest is generated a second time for them:

   ```sh
   python3 make_manifest.py > manifest.tsv
   python3 run_jobs.py manifest.tsv --phase 0
   python3 run_jobs.py manifest.tsv --phase 1
   python3 run_jobs.py manifest.tsv --phase 2
   python3 make_manifest.py > manifest_fom.tsv
   python3 run_jobs.py manifest_fom.tsv --phase 3
   ```

   `run_jobs.py` runs the jobs of one phase on one machine and skips those whose output is
   complete. On a PBS cluster, `hpc/make_arrays.py` splits a manifest into the job arrays
   `hpc/*.list` (without phase 0), which `hpc/*.pbs` run through `hpc/run_index.py`. The PBS
   scripts record how the runs of the manuscript were submitted; adapt their resource requests
   to your cluster. The timings of the manuscript come from AMD EPYC 7742 nodes, one core per
   run, with a limit of 23.5 hours per value iteration (`hpc/run_index.py` caps the 24 hours
   of the manifest). Two arrays were added later: `hpc/fom_taxi.pbs` is the first-order run on
   `taxi` under the KL divergence, which was submitted on its own once its reference run had
   finished (its manifest is in the results archive), and `hpc/fast2.pbs` repeated all runs
   of our own methods after the code optimizations of 2 December 2026 (list from
   `hpc/make_fast2_list.py`).
4. **Analysis** (in `revision/rerun`; Python 3 without further packages, and matplotlib for
   the figures):
   - `python3 summarize_projections.py`: one summary row per projection run, from the
     per-projection files that the jobs write. Skip this step for the results archive, which
     contains the summary but not the per-projection files;
   - `python3 analyze.py`: all medians and accuracies in `tables/summary.txt`;
   - `python3 export_medians.py`: the same as `tables/medians.json`, which the next two
     scripts read;
   - `python3 make_tables.py`: the LaTeX rows of all tables of Section 6 and Appendix B, and of
     the full comparison with the first-order method (`tables/*.tex`);
   - `python3 make_figures.py`: the figures of Section 6 (`figures/*.pdf`).

## Results

`revision/rerun/results-2026-12-02.zip` (10 MB) contains the results reported in the revised
manuscript. Unzip it in `revision/rerun` and run `export_medians.py`, `make_tables.py` and
`make_figures.py` to regenerate every table and figure of Section 6 and Appendix B, and
`analyze.py` for the text summary; the generated files are also included in `tables/` and
`figures/`. The archive holds:

- `results/projection_summary.tsv`: per projection run (set, method, instance), the median
  time and the deviations from the reference values. The 6.2 million single projections
  (778 MB) are summarized; rerunning the jobs reproduces them.
- `results/bellman/`: every sampled Bellman update (time and value).
- `results/vi/`: the summary and the final value function of every value iteration, including
  the high-accuracy reference runs and the first-order method. The per-epoch traces of the
  first-order method (8.2 GB) are left out; its time to the target accuracy is in its
  summaries. This time is measured by the driver and includes writing the trace, one line per
  epoch. At about one microsecond per line (our estimate), this is negligible except on the
  smallest benchmark instances (`riverswim6`, `riverswim20`, `chain10` and `machine20`), where
  it amounts to a few percent of the reported time.
- `manifests/`, `hpc_logs/`: the job manifests and the per-job logs of the cluster runs.

The archive holds the runs of our own methods of 2 December 2026 (`hpc/fast2.pbs`). The
stopping targets of the first-order method were computed from the earlier runs of our value
iteration, and they coincide with the accuracies of the archived runs. The reference value
iterations were run on a workstation.
