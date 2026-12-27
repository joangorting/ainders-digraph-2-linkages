#!/usr/bin/env python3
"""MANIFEST.sha256: exact file list with SHA-256 values.

usage: manifest.py ROOT           check: every listed file is present and unaltered, and there is no other file
       manifest.py ROOT --write   write a new manifest
       manifest.py ROOT --receipts   check, and test that the recorded full run in receipts/ belongs to these files

The check prints two values.  Each one is the SHA-256 of some lines of MANIFEST.sha256:
  PROGRAMS  the lines of data/, verifiers/ and verify_all.sh
  TREE      all lines except those of receipts/
The log of a run contains both values, so it can be seen later to which files the run belongs.  It also contains the
SHA-256 of the four result tables of that run, and --receipts compares them with the tables in receipts/.

--receipts tests these lines of the log, each from its first to its last character: PROGRAMS, TREE, the numbers of verified
cases, the hashes of the tables, and the last line.  It compares the numbers of cases in them with the tables and with
the lists in data/.  Other lines of the log are not tested.

A folder or file that cannot be read, a symbolic link, an empty folder, and everything named .git are errors.  File
permissions and times are not tested.  A change of a file together with the manifest is not noticed; for that, compare
the SHA-256 of MANIFEST.sha256 itself with a value from another source.
"""
import hashlib
import os
import re
import sys

NAME = "MANIFEST.sha256"
LOG = "receipts/verify_all.full.log"
END = "FULL VERIFICATION PASSED"
LAST = END + ": all %d + %d cases of Theorem B and all %d + %d cases of Theorem C."
LISTS = {"B_first": "cases_B.txt", "B_second": "cases_B.txt", "C_first": "cases_C_first.txt", "C_second": "cases_C_second.txt"}


def fail(msg):
    print("MANIFEST ERROR:", msg)
    sys.exit(1)


def unreadable(error):
    fail("cannot read %s (%s)" % (os.path.basename(error.filename or "?"), error.strerror))


def files(root):
    out = []
    for d, dirs, names in os.walk(root, onerror=unreadable):   # without onerror, os.walk skips such folders silently
        if not dirs and not names:
            fail("empty folder " + os.path.relpath(d, root))
        for x in dirs + names:
            path = os.path.join(d, x)
            if os.path.islink(path):
                fail("symbolic link " + os.path.relpath(path, root))
            if x == ".git":
                fail(".git is not a part of the release; check a copy without it (see README)")
            if x in names and not os.path.isfile(path):
                fail("not a regular file " + os.path.relpath(path, root))
        out += [os.path.relpath(os.path.join(d, x), root) for x in names]
    return sorted(x for x in out if x != NAME)


def digest(path):
    try:
        with open(path, "rb") as f:
            return hashlib.sha256(f.read()).hexdigest()
    except OSError as error:
        unreadable(error)


def count(path):
    with open(path, "rb") as f:
        return f.read().count(b"\n")


def value(lines, keep):
    return hashlib.sha256("".join(x + "\n" for x in lines if keep(x[66:])).encode("ascii")).hexdigest()


def receipts(root, programs, tree):
    if not os.path.isdir(os.path.join(root, "receipts")):
        print("RECEIPTS none in this copy")
        return
    try:
        with open(os.path.join(root, LOG), encoding="utf-8", newline="") as f:
            log = f.read().split("\n")
    except (OSError, UnicodeDecodeError):
        fail("receipts: no readable " + LOG)

    def only(start, form):
        """the fields of the only line with this beginning; the complete line must have the given form"""
        found = [x for x in log if x.startswith(start)]
        m = re.fullmatch(form, found[0]) if len(found) == 1 else None
        if not m:
            fail("receipts: the log does not contain exactly one complete line %s..." % start)
        return m.groups()

    if only("PROGRAMS", "PROGRAMS ([0-9a-f]{64})") != (programs,):
        fail("receipts: the recorded run used other programs or data")
    same = only("TREE", "TREE ([0-9a-f]{64})") == (tree,)
    sizes = []
    for which, name in LISTS.items():
        done, wanted = only(which + " full: ", which + r" full: ([0-9]+) of ([0-9]+) required cases VERIFIED, 0 failed \([0-9]+ s\)")
        rows, seen = only("RESULTS OK %s " % which, "RESULTS OK %s full ([0-9]+) cases, sha256 of the table ([0-9a-f]{64})" % which)
        table = os.path.join(root, "receipts", which + ".full.tsv")
        if not os.path.isfile(table) or seen != digest(table):
            fail("receipts: the table %s.full.tsv is not the one of the recorded run" % which)
        sizes.append(count(table))
        if {done, wanted, rows, str(count(os.path.join(root, "data", name)))} != {str(sizes[-1])}:
            fail("receipts: the numbers of cases of %s in the log, the table and the list are not the same" % which)
    if log[-2:] != [LAST % tuple(sizes), ""] or sum(x.startswith(END) for x in log) != 1:
        fail("receipts: the log does not end like the log of one complete full run")
    if same:
        print("RECEIPTS OK: the log belongs to a full run with exactly these files (PROGRAMS and TREE are the same)")
    else:
        print("RECEIPTS OK for programs and data. NOTE: the value TREE in the log is not the one of this copy, so the log "
              "does not show a run with exactly these other files (paper, README, ...)")


def main():
    root = sys.argv[1]
    have = files(root)
    if sys.argv[2:] == ["--write"]:
        with open(os.path.join(root, NAME), "w") as f:
            f.writelines("%s  %s\n" % (digest(os.path.join(root, x)), x) for x in have)
        print("MANIFEST WRITTEN", len(have), "files")
        return
    try:
        with open(os.path.join(root, NAME), encoding="ascii") as f:
            lines = f.read().splitlines()
    except (OSError, UnicodeDecodeError):
        fail("manifest is missing or not readable")
    listed = {}
    for line in lines:
        m = re.fullmatch(r"([0-9a-f]{64})  (\S+)", line)
        if not m or m.group(2) in listed:
            fail("bad or duplicated line: " + line[:120])
        listed[m.group(2)] = m.group(1)
    if set(have) != set(listed):
        fail("missing files %s, unlisted files %s" % (sorted(set(listed) - set(have))[:5], sorted(set(have) - set(listed))[:5]))
    changed = [x for x in have if digest(os.path.join(root, x)) != listed[x]]
    if changed or not have:
        fail("altered files %s" % changed[:5])
    programs = value(lines, lambda x: x.startswith(("data/", "verifiers/")) or x == "verify_all.sh")
    tree = value(lines, lambda x: not x.startswith("receipts/"))
    print("MANIFEST OK", len(have), "files")
    print("PROGRAMS " + programs)
    print("TREE " + tree)
    if sys.argv[2:] == ["--receipts"]:
        receipts(root, programs, tree)


if __name__ == "__main__":
    main()
