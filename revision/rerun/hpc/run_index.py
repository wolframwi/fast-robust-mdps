#!/usr/bin/env python3
"""Run the manifest jobs of one PBS array index (revision r1, CX3).

Usage: python3 run_index.py <manifest.tsv> <list file> <PBS_ARRAY_INDEX> [max seconds]
The list line with the given (1-based) index holds comma-separated manifest ids; the jobs run
one after another. Finished jobs (existing output) are skipped. Value iterations get the time
limit min(manifest limit, max seconds) so that the driver records a timeout before PBS ends
the job at its walltime.
"""
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "..", "cpp", "rerun")


def done(job):
    """True if the job's output is complete (partial files of stopped jobs do not count)."""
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


def main():
    manifest, listfile, index = sys.argv[1], sys.argv[2], int(sys.argv[3])
    cap = float(sys.argv[4]) if len(sys.argv) > 4 else 84600.0
    with open(manifest) as fh:
        header = fh.readline().rstrip("\n").split("\t")
        jobs = {}
        for line in fh:
            j = dict(zip(header, line.rstrip("\n").split("\t")))
            jobs[j["id"]] = j
    with open(listfile) as fh:
        lines = [l.strip() for l in fh if l.strip()]
    ids = lines[index - 1].split(",")
    log = os.path.join(HERE, "logs", os.path.basename(listfile) + ".log")
    os.makedirs(os.path.dirname(log), exist_ok=True)
    for jid in ids:
        job = jobs[jid]
        if done(job):
            continue
        limit = min(float(job["time_limit"]), cap)
        cmd = [BIN, "--experiment", job["experiment"], "--set", job["set"], "--method",
               job["method"], "--instance", job["instance"], "--amb", job["amb"], "--out",
               job["out"], "--time-limit", str(limit)]
        if job["extra"]:
            cmd += job["extra"].split()
        os.makedirs(os.path.dirname(job["out"]), exist_ok=True)
        t0 = time.time()
        with open(job["out"] + ".stderr", "w") as err:
            rc = subprocess.call(cmd, stdout=subprocess.DEVNULL, stderr=err)
        with open(log, "a") as fh:
            fh.write("%s\tindex=%d\tjob=%s\trc=%s\t%.1fs\t%s/%s/%s/%s\t%s\n" % (
                time.strftime("%Y-%m-%d %H:%M:%S"), index, jid, rc, time.time() - t0,
                job["experiment"], job["set"], job["method"], os.path.basename(job["out"]),
                os.uname()[1]))


if __name__ == "__main__":
    main()
