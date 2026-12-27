#!/usr/bin/env python3
"""Run finder + checker for many cases, then test that exactly the right set of cases was verified.

usage: run_cases.py ROOT WHICH MODE WORKDIR JOBS
  WHICH = B_first | B_second | C_first | C_second ;  MODE = quick | full
Writes WORKDIR/WHICH.results (one line per case).  Exit code 0 only if every required case is VERIFIED exactly once.
A failed case does not stop the others; the program finishes the list and then fails.
usage: run_cases.py --audit ROOT WHICH MODE RESULTS
  tests an existing result file for consistency: exactly the required cases, every line complete and of the right form.
  It computes nothing again, so it cannot show that the numbers and hashes in the file are true.
"""
import hashlib
import multiprocessing.pool
import os
import re
import shutil
import subprocess
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cases  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
QUICK_B = ["3,3,3", "3,3,4", "3,3,5", "3,3,c", "3,4,4"]
# what a checker prints: VERIFIED, the case, these counts, and the SHA-256 of the certificate that it has read
COUNTS = {"B_first": ("variables", "clauses", "cuts", "links"), "B_second": ("variables", "clauses", "cuts", "links"),
          "C_first": ("vertices", "clauses", "cuts", "links"), "C_second": ("vertices", "base", "cuts", "links")}


def fail(msg):
    print("RUN FAILED:", msg, flush=True)
    sys.exit(1)


def required(root, which, mode):
    lists = cases.load(root)
    if which not in ("B_first", "B_second", "C_first", "C_second") or mode not in ("quick", "full"):
        fail("usage")
    full = lists["B"] if which[0] == "B" else lists[which]
    if mode == "full":
        return full
    return QUICK_B if which[0] == "B" else full[::53]


def complete(which, case, text, seconds):
    form = "VERIFIED " + re.escape(case) + "".join(" %s (0|[1-9][0-9]*)" % x for x in COUNTS[which]) + " certificate [0-9a-f]{64}"
    return re.fullmatch(form + (r" seconds [0-9]+\.[0-9]" if seconds else ""), text) is not None


def one(args):
    which, case, work, oracle = args
    t0, name = time.time(), which.lower()
    tmp = os.path.join(work, which + "." + case.replace(",", "_"))
    os.mkdir(tmp)
    try:
        cert = os.path.join(tmp, "cert")
        py = [sys.executable, "-B"]
        head = [oracle] if which == "C_second" else []
        f = subprocess.run(py + [os.path.join(HERE, name + "_find.py")] + head + [case, cert], capture_output=True, text=True)
        if f.returncode != 0:
            return case, "FAILED finder: " + " ".join((f.stdout + f.stderr)[-300:].split())
        c = subprocess.run(py + [os.path.join(HERE, name + "_check.py"), case, cert, tmp], capture_output=True, text=True)
        if c.returncode != 0 or c.stdout[-1:] != "\n" or not complete(which, case, c.stdout[:-1], False):
            return case, "FAILED checker: " + " ".join((c.stdout + c.stderr)[-300:].split())
        return case, "%s seconds %.1f" % (c.stdout[:-1], time.time() - t0)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def audit(which, want, path):
    with open(path, "rb") as f:
        raw = f.read()
    if not raw.isascii() or raw[-1:] not in (b"", b"\n"):
        fail("malformed result file")
    rows = [line.split("\t") for line in raw.decode("ascii").split("\n")[:-1]]
    if any(len(r) != 2 for r in rows):
        fail("malformed result line")
    names = [r[0] for r in rows]
    if len(set(names)) != len(names):
        fail("a case occurs twice in the results")
    if set(names) != set(want):
        fail("wrong set of cases: missing %s, unexpected %s" % (sorted(set(want) - set(names))[:3], sorted(set(names) - set(want))[:3]))
    for name, text in rows:
        if not text.startswith("VERIFIED "):
            fail("case %s: %s" % (name, text))
        if not complete(which, name, text, True):
            fail("case %s: incomplete or malformed result %s" % (name, text[:200]))
    return len(rows), hashlib.sha256(raw).hexdigest()


def main():
    if sys.argv[1] == "--audit":
        root, which, mode, path = sys.argv[2:]
        print("RESULTS OK %s %s %d cases, sha256 of the table %s" % ((which, mode) + audit(which, required(root, which, mode), path)))
        return
    root, which, mode, work, jobs = sys.argv[1:]
    want, t0, oracle = required(root, which, mode), time.time(), None
    if which == "C_second":
        oracle = os.path.join(work, "oracle.so")
        subprocess.run([os.environ.get("CC", "cc"), "-O2", "-shared", "-fPIC", "-o", oracle,
                        os.path.join(HERE, "c_second_oracle.c")], check=True)
    results = os.path.join(work, which + ".results")
    bad = 0
    with multiprocessing.pool.ThreadPool(int(jobs)) as pool, open(results, "w") as f:
        for k, (case, text) in enumerate(pool.imap_unordered(one, [(which, c, work, oracle) for c in want]), 1):
            f.write(case + "\t" + text + "\n")
            f.flush()
            bad += not text.startswith("VERIFIED")
            if not text.startswith("VERIFIED") or k % 100 == 0:
                print("  %s %d/%d %s (%.0f s)" % (which, k, len(want), text if bad else "", time.time() - t0), flush=True)
    n, _ = audit(which, want, results)
    print("%s %s: %d of %d required cases VERIFIED, 0 failed (%.0f s)" % (which, mode, n, len(want), time.time() - t0), flush=True)


if __name__ == "__main__":
    main()
