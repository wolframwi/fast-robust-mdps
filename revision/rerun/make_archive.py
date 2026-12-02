#!/usr/bin/env python3
"""Build the results archive of the revision re-run (run from revision/rerun on CX3).

Usage: python3 make_archive.py <out.zip>
Contents (paths relative to revision/rerun, so that unzipping there restores results/):
  results/projection_summary.tsv           one row per projection run (summarize_projections.py)
  results/bellman/<set>/<method>/*.tsv     all Bellman samples
  results/vi/<set>/<method>/*.summary, *.v value iteration summaries and final value functions
  results/**/*.stderr                      only the non-empty ones
  manifests/manifest*.tsv                  the job manifests (ids, commands)
  hpc_logs/*.log                           per-job logs of the CX3 arrays (rc, seconds, node)
Left out: the per-projection files (summarized above) and the per-epoch traces of the
first-order method (*.trace, 8.2 GB; its time to the target is in the .summary files).
Absolute paths of the cluster in the file headers are replaced by paths relative to the
repository root.
"""
import getpass
import glob
import os
import sys
import zipfile

out = sys.argv[1]
# Repository roots on the cluster and on the workstation that ran the reference runs, and
# the corresponding home directories.
REPO = os.path.abspath(os.path.join(os.getcwd(), "..", ".."))
USER = getpass.getuser()
ROOTS = [REPO.encode() + b"/",
         ("/home/%s/%s/" % (USER, os.path.basename(REPO))).encode()]
HOMES = [os.path.expanduser("~").encode() + b"/", ("/home/%s/" % USER).encode()]


def add(z, path, arcname=None):
    with open(path, "rb") as fh:
        data = fh.read()
    for r in ROOTS:
        data = data.replace(r, b"")
    for h in HOMES:
        data = data.replace(h, b"~/")
    z.writestr(arcname or path, data, zipfile.ZIP_DEFLATED)


n = 0
with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as z:
    add(z, "results/projection_summary.tsv")
    n += 1
    for root in ("results/bellman", "results/vi"):
        for dirpath, _, files in os.walk(root):
            for f in sorted(files):
                p = os.path.join(dirpath, f)
                if f.endswith(".trace"):
                    continue
                if f.endswith(".stderr") and os.path.getsize(p) == 0:
                    continue
                add(z, p)
                n += 1
    for root, dirs, files in os.walk("results/projection"):
        for f in files:
            p = os.path.join(root, f)
            if f.endswith(".stderr") and os.path.getsize(p) > 0:
                add(z, p)
                n += 1
    for p in sorted(glob.glob("manifest*.tsv")):
        add(z, p, os.path.join("manifests", p))
        n += 1
    for p in sorted(glob.glob("hpc/logs/*.log")):
        add(z, p, os.path.join("hpc_logs", os.path.basename(p)))
        n += 1
print("wrote %s: %d files, %.1f MB" % (out, n, os.path.getsize(out) / 1e6))
