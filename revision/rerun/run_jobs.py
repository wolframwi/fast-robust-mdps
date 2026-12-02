#!/usr/bin/env python3
"""Run the jobs of manifest.tsv in parallel on novatech-ai.

Usage: python3 run_jobs.py manifest.tsv --phase 0 --workers 24 [--methods fast,mosek]
Jobs whose output exists are skipped, so the runner can be restarted. Every job runs as
`nice -n 10 rerun ...` with a wall-clock limit (the driver also checks its own limit for
value iteration). Status lines go to runner_<phase>.log.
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
    out = job["out"]
    ext = ".summary" if job["experiment"] == "vi" else ".tsv"
    path = out + ext
    if not os.path.exists(path):
        return False
    if job["experiment"] == "vi":
        with open(path) as fh:
            return "status=" in fh.read()
    with open(path) as fh:
        n = sum(1 for line in fh if not line.startswith("#"))
    return n > 1


def run(job, log):
    cmd = ["nice", "-n", "10", BIN, "--experiment", job["experiment"], "--set", job["set"],
           "--method", job["method"], "--instance", job["instance"], "--amb", job["amb"],
           "--out", job["out"], "--time-limit", str(job["time_limit"])]
    if job["extra"]:
        cmd += job["extra"].split()
    os.makedirs(os.path.dirname(job["out"]), exist_ok=True)
    env = dict(os.environ)
    env["MOSEKLM_LICENSE_FILE"] = os.path.expanduser("~/mosek.lic")
    env["GRB_LICENSE_FILE"] = os.path.expanduser("~/gurobi.lic")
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
