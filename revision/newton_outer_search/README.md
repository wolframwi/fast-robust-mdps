# Safeguarded Newton vs. bisection for the outer search (auxiliary experiment)

This folder contains an auxiliary experiment that the manuscript does not report. It compares
the bisection of Theorem 1 with a safeguarded Newton method for the outer search over the
payoff cap, for the KL divergence and the Burg entropy. It is independent of the experiments
in `revision/rerun`.

## Experiment A: numbers of evaluations on random single-state instances

- Code: `python/` (`run_experiment_A.py`, `summarize_A.py`, `check_slopes.py`); needs numpy,
  scipy, pandas and tabulate.
- Run: `python run_experiment_A.py --out ../results/A/raw_A.csv` in `python/`, then
  `python summarize_A.py ../results/A/raw_A.csv > ../results/A/summary_A.md`.
- Results: `results/A/raw_A.csv.gz` (all runs), `results/A/summary_A.md` and
  `results/A/check_slopes.md`.

## Experiment B: Bellman updates on the instances of the manuscript

- Code: `cpp/` (build with `make -C cpp`; no solvers needed) and `python/summarize_B.py`;
  `run_experiment_B.sh` runs everything. It needs the instance files (see
  `README_REVISION.md`).
- Baseline: the method `code` is the bisection of the first submission
  (`algorithms/fast/bellman/bellman.cpp` with `project.cpp` in
  `algorithms/fast/{kl,burg}/projection`), not the certified routines that the experiments
  of the revised manuscript use. The other methods use copies of these projections that
  also return the multiplier (`cpp/rev_projections.cpp`). The nominal rows are mixed with
  the uniform distribution as in `revision/rerun`, but the rewards are not shifted.
- Results in `results/B`:
  - `raw_B.tar.gz`: one file per (divergence, instance, set) with one row per Bellman
    update (95,600 rows), and the logs; `summary_B.md` is computed from these files
    (unpack the archive and run `python/summarize_B.py results/B/raw`);
  - `raw_run1_codetol_reference.tar.gz`: the files of an earlier run, kept for reference;
  - `vcache.tar.gz`: the value functions of the value iterations that sets `vi10` and
    `vinear` use;
  - `check_multipliers.md`: the output of `cpp/check_multipliers` for two instances;
  - `instances_set1.txt`, `instances_set2.txt`: the instances of the two sets, relative to
    the repository root (the script rewrites these lists with absolute paths).
- The rows and file names of the raw archives contain the absolute paths of the machine
  that ran the experiment.
