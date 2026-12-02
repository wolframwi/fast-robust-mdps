#!/usr/bin/env bash
# Experiment B: bisection vs safeguarded Newton inside the C++ code (paper instances).
#
#   set1: all 190 synthetic baseline instances + 15 benchmarks, v in {random, vi0}
#   set2: rep=1 of every synthetic (S, A) + 15 benchmarks, v in {vi10, vinear}
# for both divergences (kl, burg), 100 sampled states, median of 3 timed repeats,
# epsilon = 1e-6 (paper), kappa from moderate.amb (0.005). The VI value functions are
# cached in results/B/vcache (reused if present); finished CSVs are skipped.
#
# Usage (from this directory):  ./run_experiment_B.sh [n_parallel]
set -euo pipefail
cd "$(dirname "$0")"
NPAR="${1:-16}"
ROOT="$(cd ../.. && pwd)"
OUT="results/B/raw"
mkdir -p "$OUT"
make -C cpp all >/dev/null

ls -d "$ROOT"/instances/synthetic/baseline/S=*/A=*/rep=* | sort -V > results/B/instances_set1.txt
ls -d "$ROOT"/instances/benchmarks/*/ | sed 's:/$::' | while read -r d; do
  [ -f "$d/nominal.mdp" ] && echo "$d"; done >> results/B/instances_set1.txt
grep -E '/rep=1$|/benchmarks/' results/B/instances_set1.txt > results/B/instances_set2.txt

jobs_file="results/B/jobs.txt"
: > "$jobs_file"
for div in kl burg; do
  while read -r inst; do
    name="$(echo "${inst#"$ROOT"/instances/}" | tr '/=' '__')"
    echo "$div|$inst|random,vi0|$OUT/${div}__${name}__set1.csv" >> "$jobs_file"
  done < results/B/instances_set1.txt
  while read -r inst; do
    name="$(echo "${inst#"$ROOT"/instances/}" | tr '/=' '__')"
    echo "$div|$inst|vi10,vinear|$OUT/${div}__${name}__set2.csv" >> "$jobs_file"
  done < results/B/instances_set2.txt
done
echo "$(wc -l < "$jobs_file") jobs, $NPAR in parallel"

run_job() {
  IFS='|' read -r div inst vmodes out <<< "$1"
  if [ -s "$out" ]; then return 0; fi
  nice -n 10 ./cpp/run_outer_bellman --div "$div" --instance "$inst" --vmodes "$vmodes" \
    --samples 100 --repeats 3 --eps 1e-6 --vcache results/B/vcache \
    --out "$out.tmp" 2> "$out.log" && mv "$out.tmp" "$out"
}
export -f run_job
# longest jobs (set2, large instances) first
{ grep '|vi10,vinear|' "$jobs_file" | grep taxi; grep '|vi10,vinear|' "$jobs_file" | grep -v taxi;
  grep '|random,vi0|' "$jobs_file"; } |
  tr '\n' '\0' | xargs -0 -P "$NPAR" -I{} bash -c 'run_job "$@"' _ {}

../../.venv/bin/python python/summarize_B.py "$OUT" > results/B/summary_B.md
echo "done; summary in results/B/summary_B.md"
