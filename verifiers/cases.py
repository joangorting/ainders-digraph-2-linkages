#!/usr/bin/env python3
"""The three case lists: is the list for B the right set, and do the lists for C cover everything that is needed?

usage: cases.py ROOT

B:  the list must equal the 21 cases (3, m2, m3), m2 <= m3 in the order 3 < 4 < 5 < 6 < 7 < c, generated here.
C:  each list must be free of duplicates, sorted, in normal form, of the stated length, and it must cover every
    triple of path shapes (i,j), 0 <= i,j <= 5 (5 stands for "5 or more"), i+j >= 3, that does not contain both a
    shape (0,j) and a shape (i,0).  Coverage is computed twice, by expansion and by look-up.
    Another list with these properties would pass as well; that the files are the original ones is tested by manifest.py.
No assert statements; every failure ends with exit code 1.
"""
import itertools
import os
import sys

SIZES = {"cases_C_first.txt": 1278, "cases_C_second.txt": 539}
MEANS = {"0": {0}, "1": {1}, "2": {2}, "3": {3}, "4": {4}, "m": {3, 4, 5}, "c": {5}}


def fail(msg):
    print("CASE LIST ERROR:", msg)
    sys.exit(1)


def read(root, name):
    with open(os.path.join(root, "data", name), encoding="ascii") as f:
        text = f.read()
    if not text.endswith("\n") or "\r" in text:
        fail(name + ": bad line ends")
    return text[:-1].split("\n")


def cases_b(root):
    order = "34567c"
    expected = ["3,%s,%s" % (a, b) for a, b in itertools.combinations_with_replacement(order, 2)]
    if len(expected) != 21:
        fail("internal count")
    got = read(root, "cases_B.txt")
    if got != expected:
        fail("cases_B.txt is not the list of 21 cases; difference: %s" % sorted(set(got) ^ set(expected)))
    return got


def normal(name):
    p = name.split(",")
    return ",".join(min(sorted(p), sorted(x[::-1] for x in p)))


def needed():
    types = [(i, j) for i in range(6) for j in range(6) if i + j >= 3]
    out, excluded = [], 0
    for t in itertools.product(types, repeat=3):
        if any(i == 0 for i, _ in t) and any(j == 0 for _, j in t):
            excluded += 1
        else:
            out.append(t)
    if (len(types), len(out), excluded) != (30, 25542, 1458) or len(out) != 2 * 27**3 - 24**3:
        fail("internal pattern count")
    return out


def cases_c(root, name, want):
    got = read(root, name)
    if len(got) != len(set(got)):
        fail(name + ": duplicated case")
    if got != sorted(got):
        fail(name + ": not sorted")
    for c in got:
        p = c.split(",")
        if len(p) != 3 or any(len(x) != 2 or not set(x) <= set(MEANS) for x in p):
            fail(name + ": malformed case " + repr(c))
        if normal(c) != c:
            fail(name + ": case not in normal form " + c)
        if any(x[0] == "0" for x in p) and any(x[1] == "0" for x in p):
            fail(name + ": case excluded by hand " + c)
    # method 1: expand every case
    covered = set()
    for c in got:
        for combo in itertools.product(*[[(i, j) for i in MEANS[x[0]] for j in MEANS[x[1]]] for x in c.split(",")]):
            for perm in itertools.permutations(combo):
                covered.add(perm)
                covered.add(tuple((j, i) for i, j in perm))
    missing1 = [t for t in want if t not in covered]
    # method 2: look up every pattern
    symbols, keys = ["0", "1", "2", "3m", "4m", "cm"], set(got)
    missing2 = [t for t in want
                if not any(normal(",".join(z)) in keys
                           for z in itertools.product(*[[a + b for a in symbols[i] for b in symbols[j]] for i, j in t]))]
    if missing1 or missing2:
        fail("%s: %d / %d patterns not covered, e.g. %s" % (name, len(missing1), len(missing2), (missing1 + missing2)[0]))
    if len(got) != SIZES[name]:
        fail("%s: %d cases, expected %d" % (name, len(got), SIZES[name]))
    return got


def load(root):
    want = needed()
    return {"B": cases_b(root), "C_first": cases_c(root, "cases_C_first.txt", want),
            "C_second": cases_c(root, "cases_C_second.txt", want)}


if __name__ == "__main__":
    r = load(sys.argv[1])
    print("CASE LISTS OK  B: %d   C first: %d   C second: %d   (25542 ordered patterns, 0 missing, both lists)"
          % (len(r["B"]), len(r["C_first"]), len(r["C_second"])))
