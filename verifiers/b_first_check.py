#!/usr/bin/env python3
"""Theorem B, first program: checker for one case.  Shares no code with the finder.

usage: b_first_check.py CASE CERT.jsonl TMPDIR

It builds the conditions (i) from the text of the paper, checks that every line of CERT.jsonl is an instance of
(ii) or (iii), and lets cadical write a DRAT proof, with which drat-trim must verify that the clauses are contradictory.
The function refute, which calls the two tools, is the same in b_first_check.py, c_first_check.py and a_second_small.py.
Encoding: explicit equivalence relation "same" for the partite classes.  No use of the assert statement.
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

S1, T1, S2, T2 = "s1", "t1", "s2", "t2"


def need(ok, why):
    if not ok:
        print("REJECTED", why)
        sys.exit(1)


def parse(line):
    try:
        return json.loads(line)
    except ValueError:
        need(False, "line is not JSON")


def read_lines(path):
    """the certificate is read once; returns its lines and the SHA-256 of exactly the bytes that are checked here"""
    with open(path, "rb") as f:
        raw = f.read()
    need(raw.isascii() and (not raw or raw.endswith(b"\n")), "malformed file")
    return raw.decode("ascii").split("\n")[:-1], hashlib.sha256(raw).hexdigest()


def refute(nvars, clauses, tmp):
    """Accepts only if cadical claims a contradiction and drat-trim, given these clauses and its proof, verifies one.

    This establishes that the clauses are contradictory, not that every step of the proof is valid: drat-trim works
    backwards and may ignore invalid steps that it does not use, or a missing final empty clause.
    The solver is not trusted, so drat-trim must not read a file that the solver could write to.  The clauses stay in
    memory (data).  The solver gets one copy in a new folder.  After it has ended, a second copy is written from memory
    into another new folder, whose name the solver was never told, together with a copy of the proof.
    A formula with an empty clause is refused at once: drat-trim would call it "trivial", and no condition of the
    paper is an empty clause.  An empty proof file is refused as well.  (If unit propagation alone refutes the formula,
    cadical writes the one-line proof "0", and drat-trim finds the contradiction in the clauses themselves.  Then no
    step of the proof is needed.)
    """
    need(clauses and all(c and all(type(x) is int and 0 < abs(x) <= nvars for x in c) for c in clauses),
         "empty clause or literal out of range")
    data = (f"p cnf {nvars} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)).encode("ascii")
    with tempfile.TemporaryDirectory(dir=tmp) as one:
        cnf, drat = os.path.join(one, "p.cnf"), os.path.join(one, "p.drat")
        with open(cnf, "wb") as f:
            f.write(data)
        rc = subprocess.run(["cadical", "-q", "--no-binary", cnf, drat], capture_output=True).returncode
        need(rc == 20, f"clauses are not unsatisfiable (cadical exit code {rc})")
        need(unchanged(cnf, data), "the solver changed its input file")
        need(os.path.isfile(drat) and not os.path.islink(drat) and os.path.getsize(drat) > 0, "the solver wrote no proof")
        with tempfile.TemporaryDirectory() as two:
            cnf2, drat2 = os.path.join(two, "formula.cnf"), os.path.join(two, "proof.drat")
            with open(cnf2, "wb") as f:
                f.write(data)
            shutil.copyfile(drat, drat2)
            d = subprocess.run(["drat-trim", cnf2, drat2, "-t", "40000"], capture_output=True, text=True, errors="replace")
            need(unchanged(cnf2, data), "the input of drat-trim was changed")
    lines = (d.stdout + "\n" + d.stderr).splitlines()
    status = [x for x in lines if x.split()[:1] == ["s"] or "VERIFIED" in x.upper()]
    need(d.returncode == 0 and status == ["s VERIFIED"],
         f"drat-trim did not verify the proof (exit code {d.returncode}, status lines {status[:3]})")


def unchanged(path, data):
    try:
        with open(path, "rb") as f:
            return not os.path.islink(path) and f.read() == data
    except OSError:
        return False


def main():
    need(len(sys.argv) == 4, "usage")
    case, cert, tmp = sys.argv[1:]
    toks = case.split(",")
    need(len(toks) == 3 and toks[0] == "3" and all(t in ("3", "4", "5", "6", "7", "c") for t in toks), "bad case name")
    idx = {0: S1, 1: T1, 2: S2, 3: T2}
    paths, mids, nxt = [], set(), 4
    for i, tok in enumerate(toks):
        if tok == "c":
            names = [f"P{i}.first", f"P{i}.second", f"P{i}.mid", f"P{i}.lastbutone", f"P{i}.last"]
            mids.add(f"P{i}.mid")
        else:
            names = [f"P{i}.{k + 1}" for k in range(int(tok))]
        for nm in names:
            idx[nxt] = nm
            nxt += 1
        paths.append(names)
    inner = [v for p in paths for v in p]
    allv, qv = [S1, T1, S2, T2] + inner, inner + [S2, T2]
    num = {}

    def var(*key):
        return num.setdefault(key, len(num) + 1)

    def arc(u, v):
        return var("arc", u, v)

    def walk(u, v):
        return var("walk", u, v)

    def same(u, v):
        return var("same", *sorted((u, v)))

    cl = []
    for i, u in enumerate(allv):                     # arcs exist exactly between different classes
        for v in allv[i + 1:]:
            e = same(u, v)
            cl += [[-e, -arc(u, v)], [-e, -arc(v, u)], [e, arc(u, v), arc(v, u)]]
            if u in mids or v in mids:
                cl.append([-e])
    for u in allv:                                   # "same" is transitive
        for v in allv:
            for w in allv:
                if len({u, v, w}) == 3 and v < w:
                    cl.append([-same(u, v), -same(u, w), same(v, w)])
    for u in qv:
        for v in qv:
            if u != v:
                cl.append([-arc(u, v), walk(u, v)])
    for p in paths:                                  # minimal paths
        f = [S1] + p + [T1]
        for i in range(len(f)):
            for j in range(i + 1, len(f)):
                cl.append([arc(f[i], f[j])] if j == i + 1 else [-arc(f[i], f[j])])
    a, x, b = paths[0]                               # P1 is weak
    cl += [[same(a, b)], [-arc(x, a), -arc(b, x)]]
    cl.append([-walk(S2, T2)])

    cuts = links = 0
    lines, digest = read_lines(cert)
    for line in lines:
        item = parse(line)
        need(isinstance(item, list) and len(item) == 3 and item[0] in ("cut", "link"), "malformed line")
        need(all(isinstance(z, list) and all(type(i) is int and i in idx for i in z) for z in item[1:]), "bad vertex")
        U, Z = [idx[i] for i in item[1]], [idx[i] for i in item[2]]
        if item[0] == "cut":                     # condition (ii): deleted set U, side Z containing s2
            need(len(set(U)) == len(U) <= 2 and all(z in inner and z not in mids for z in U), "illegal deleted set")
            side = set(Z)
            need(len(side) == len(Z) and S2 in side and T2 not in side and side <= set(qv), "illegal side")
            need(not side & set(U), "side meets deleted set")
            rest = [v for v in qv if v not in side and v not in U]
            cl.append([walk(u, v) for u in Z for v in rest])
            cuts += 1
        else:                                    # condition (iii): real path U, sequence of virtual arcs Z
            need(len(U) >= 2 and len(Z) >= 2, "path too short")
            need(U[0] == S1 and U[-1] == T1 and Z[0] == S2 and Z[-1] == T2, "wrong end vertices")
            need(set(U[1:-1]) <= set(inner) and set(Z[1:-1]) <= set(inner), "terminal inside a path")
            need(len(set(U)) == len(U) and len(set(Z)) == len(Z) and not set(U) & set(Z), "paths not disjoint")
            cl.append([-arc(u, v) for u, v in zip(U, U[1:])] + [-walk(u, v) for u, v in zip(Z, Z[1:])])
            links += 1

    refute(len(num), cl, tmp)
    print("VERIFIED", case, "variables", len(num), "clauses", len(cl), "cuts", cuts, "links", links, "certificate", digest)


if __name__ == "__main__":
    main()
