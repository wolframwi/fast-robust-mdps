#!/usr/bin/env python3
"""Run the jobs of manifest.tsv in parallel on one machine.

Usage: python3 run_jobs.py manifest.tsv --phase 0 --workers 24 [--methods fast,mosek]
Jobs whose output is complete are skipped, so the runner can be restarted. Every job runs as
`nice -n 10 rerun ...` with a wall-clock limit (the driver also checks its own limit for
value iteration). Status lines go to runner_<phase>.log. The licenses of MOSEK and Gurobi are
taken from MOSEKLM_LICENSE_FILE and GRB_LICENSE_FILE, or from ~/mosek.lic and ~/gurobi.lic if
these variables are not set.
"""
import argparse
import concurrent.futures as cf
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "cpp", "rerun")


def done(job):
    """True if the job's output is complete (partial files of stopped jobs do not count);
    the same test as in hpc/run_index.py."""
    ext = ".summary" if job["experiment"] == "vi" else ".tsv"
    path = job["out"] + ext
    if not os.path.exists(path):
        return False
    with open(path) as fh:
        text = fh.read()
    if job["experiment"] == "vi":
        return "status=" in text
    lines = text.splitlines()
    if not lines or not lines[0].startswith("#"):
        return False
    fields = dict(f.split("=", 1) for f in lines[0][1:].split() if "=" in f)
    rows = sum(1 for line in lines[1:] if not line.startswith("#")) - 1  # minus column header
    if job["experiment"] == "projection":
        expected = int(fields.get("S", "0")) * int(fields.get("A", "0"))
    else:
        expected = 100
    return expected > 0 and rows == expected


def run(job, log):
    cmd = ["nice", "-n", "10", BIN, "--experiment", job["experiment"], "--set", job["set"],
           "--method", job["method"], "--instance", job["instance"], "--amb", job["amb"],
           "--out", job["out"], "--time-limit", str(job["time_limit"])]
    if job["extra"]:
        cmd += job["extra"].split()
    os.makedirs(os.path.dirname(job["out"]), exist_ok=True)
    env = dict(os.environ)
    env.setdefault("MOSEKLM_LICENSE_FILE", os.path.expanduser("~/mosek.lic"))
    env.setdefault("GRB_LICENSE_FILE", os.path.expanduser("~/gurobi.lic"))
    t0 = time.time()
    try:
        with open(job["out"] + ".stderr", "w") as err:
            proc = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=err, env=env,
                                  timeout=float(job["time_limit"]) + 1800)
        rc = proc.returncode
    except subprocess.TimeoutExpired:
        rc = "killed"
    dt = time.time() - t0
    line = f"{time.strftime('%Y-%m-%d %H:%M:%S')}\tjob={job['id']}\trc={rc}\t{dt:.1f}s\t" \
           f"{job['experiment']}/{job['set']}/{job['method']}/{os.path.basename(job['out'])}\n"
    with open(log, "a") as fh:
        fh.write(line)
    return rc


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("manifest")
    ap.add_argument("--phase", type=int, required=True)
    ap.add_argument("--workers", type=int, default=24)
    ap.add_argument("--methods", default="")
    ap.add_argument("--experiments", default="")
    args = ap.parse_args()
    with open(args.manifest) as fh:
        header = fh.readline().rstrip("\n").split("\t")
        jobs = [dict(zip(header, line.rstrip("\n").split("\t"))) for line in fh]
    jobs = [j for j in jobs if int(j["phase"]) == args.phase]
    if args.methods:
        keep = set(args.methods.split(","))
        jobs = [j for j in jobs if j["method"] in keep]
    if args.experiments:
        keep = set(args.experiments.split(","))
        jobs = [j for j in jobs if j["experiment"] in keep]
    todo = [j for j in jobs if not done(j)]
    todo.sort(key=lambda j: -float(j["priority"]))  # longest jobs first
    log = os.path.join(HERE, f"runner_{args.phase}.log")
    with open(log, "a") as fh:
        fh.write(f"# {time.strftime('%Y-%m-%d %H:%M:%S')} start phase {args.phase}: "
                 f"{len(todo)} of {len(jobs)} jobs to run, {args.workers} workers\n")
    with cf.ThreadPoolExecutor(max_workers=args.workers) as ex:
        list(ex.map(lambda j: run(j, log), todo))
    with open(log, "a") as fh:
        fh.write(f"# {time.strftime('%Y-%m-%d %H:%M:%S')} end phase {args.phase}\n")


if __name__ == "__main__":
    sys.exit(main())
