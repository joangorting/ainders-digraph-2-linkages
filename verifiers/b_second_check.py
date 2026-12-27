#!/usr/bin/env python3
"""Theorem B, second program: checker for one case.

No code is shared with the finders or with the first pair of programs.  The functions load and certify are the same
as in c_second_check.py.

usage: b_second_check.py CASE CERT.jsonl TMPDIR

Variables: E{u,v} "same partite class", R[u][v] real arc, W[p][q] virtual arc (p in SP+s2, q in SP+t2).
Every certificate line must be an instance of (ii) or (iii); then cadical + drat-trim.  No assert statements.
"""
import hashlib
import itertools
import json
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import tempfile


class Reject(Exception):
    pass


def ensure(cond, msg):
    if not cond:
        raise Reject(msg)


def load(path):
    """read a file once; every later step uses these bytes"""
    with open(path, "rb") as fh:
        raw = fh.read()
    ensure(raw.isascii() and raw[-1:] in (b"", b"\n"), "malformed file")
    return raw.decode("ascii").split("\n")[:-1], hashlib.sha256(raw).hexdigest()


def certify(nv, cnf, tmp):
    """cadical must report a contradiction and write a proof; drat-trim must verify a contradiction of the same clauses.

    That is all that is needed.  It does not show that every step of the proof is valid: drat-trim works backwards and
    may ignore invalid steps that it does not use, or a missing final empty clause.
    drat-trim reads neither the certificate nor the file given to the solver.  Its input is written from the list cnf
    after the solver has ended, into a folder that did not exist before.  Refused: an empty clause (drat-trim
    accepts it as "trivial" without looking at the proof), an empty proof file, a solver that changed its input, an
    exit code of drat-trim other than 0, and any output with a second or a different status line.
    """
    text = ["p cnf %d %d\n" % (nv, len(cnf))]
    for c in cnf:
        ensure(len(c) > 0 and not any(x == 0 or x > nv or x < -nv for x in c), "empty clause or bad literal")
        text.append(" ".join("%d" % x for x in c) + " 0\n")
    text = "".join(text).encode()
    for_solver = tempfile.mkdtemp(dir=tmp)
    for_checker = None
    try:
        given, proof = for_solver + "/q.cnf", for_solver + "/q.drat"
        pathlib.Path(given).write_bytes(text)
        r = subprocess.run(["cadical", "-q", "--no-binary", given, proof], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        ensure(r.returncode == 20, "not unsatisfiable, exit code %d" % r.returncode)
        ensure(os.path.exists(given) and pathlib.Path(given).read_bytes() == text, "the solver changed its input file")
        ensure(os.path.exists(proof) and stat.S_ISREG(os.lstat(proof).st_mode), "no proof file")
        for_checker = tempfile.mkdtemp()
        given, copy = for_checker + "/given.cnf", for_checker + "/copy.drat"
        pathlib.Path(given).write_bytes(text)
        shutil.copyfile(proof, copy)
        ensure(os.stat(copy).st_size, "empty proof file")
        d = subprocess.run(["drat-trim", given, copy, "-t", "40000"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        ensure(pathlib.Path(given).read_bytes() == text, "input of the proof checker changed")
        ensure(d.returncode == 0, "proof not accepted by drat-trim, exit code %d" % d.returncode)
        out = re.split(r"[\r\n]+", d.stdout.decode("latin-1"))
        verdicts = [z for z in out if re.match(r"\s*s\s", z) or re.search("verified", z, re.I)]
        ensure(verdicts == ["s VERIFIED"], "proof not accepted by drat-trim, verdict %r" % verdicts[:3])
    finally:
        shutil.rmtree(for_solver, ignore_errors=True)
        if for_checker:
            shutil.rmtree(for_checker, ignore_errors=True)


def check(form, cert, tmp):
    fs = form.split(",")
    ensure(len(fs) == 3 and fs[0] == "3" and set(fs) <= set("34567c"), "case name")
    paths, mus, n = [], set(), 4
    for f in fs:
        m = 5 if f == "c" else int(f)
        vs = list(range(n, n + m))
        n += m
        paths.append(vs)
        if f == "c":
            mus.add(vs[2])
    SP = set(range(4, n))
    ctr = itertools.count(1)
    E = {frozenset(e): next(ctr) for e in itertools.combinations(range(n), 2)}
    R = [[0] * n for _ in range(n)]
    W = [[0] * n for _ in range(n)]
    for u, v in itertools.permutations(range(n), 2):
        R[u][v] = next(ctr)
    for p in sorted(SP) + [2]:
        for q in sorted(SP) + [3]:
            if p != q:
                W[p][q] = next(ctr)
    cnf = []
    for u, v in itertools.combinations(range(n), 2):
        e = E[frozenset((u, v))]
        cnf += [(-e, -R[u][v]), (-e, -R[v][u]), (e, R[u][v], R[v][u])]
    for u, v, w in itertools.combinations(range(n), 3):
        a, b, c = E[frozenset((u, v))], E[frozenset((v, w))], E[frozenset((u, w))]
        cnf += [(-a, -b, c), (-a, -c, b), (-b, -c, a)]
    for m in sorted(mus):
        cnf += [(-E[frozenset((m, v))],) for v in range(n) if v != m]
    for vs in paths:
        full = [0] + vs + [1]
        for i, j in itertools.combinations(range(len(full)), 2):
            cnf.append((R[full[i]][full[j]] if j - i == 1 else -R[full[i]][full[j]],))
    x, y, z = paths[0]
    cnf += [(E[frozenset((x, z))],), (-R[y][x], -R[z][y]), (-W[2][3],)]
    for p, q in itertools.product(range(n), repeat=2):
        if W[p][q]:
            cnf.append((-R[p][q], W[p][q]))
    n_cut = n_link = 0
    lines, digest = load(cert)
    for line in lines:
        try:
            t = json.loads(line)
        except ValueError:
            raise Reject("line is not JSON")
        ensure(isinstance(t, list) and len(t) in (2, 3), "malformed line")
        lists = t[1:] if t[0] == "X" else t
        ensure(len(lists) == 2 and all(isinstance(q, list) and all(type(i) is int and 0 <= i < n for i in q)
                                       for q in lists), "malformed line")
        if t[0] == "X":
            X, S = set(t[1]), set(t[2])
            ensure(len(X) == len(t[1]) <= 2 and X <= SP and not X & mus, "deleted set")
            ensure(len(S) == len(t[2]) and 2 in S and 3 not in S and S - {2} <= SP and not S & X, "side")
            T = (SP | {3}) - S - X
            c = tuple(W[p][q] for p in sorted(S) for q in sorted(T))
            n_cut += 1
        else:
            P, Q = t
            ensure(len(P) >= 2 and len(Q) >= 3 and (P[0], P[-1], Q[0], Q[-1]) == (0, 1, 2, 3), "ends")
            ensure(set(P[1:-1]) <= SP and set(Q[1:-1]) <= SP, "inner vertices")
            ensure(len(set(P + Q)) == len(P) + len(Q), "repeated vertex")
            c = tuple(-R[u][v] for u, v in zip(P, P[1:])) + tuple(-W[u][v] for u, v in zip(Q, Q[1:]))
            n_link += 1
        ensure(all(c), "undefined variable")
        cnf.append(c)
    nv = next(ctr) - 1
    certify(nv, cnf, tmp)
    return nv, len(cnf), n_cut, n_link, digest


if __name__ == "__main__":
    try:
        if len(sys.argv) != 4:
            raise Reject("usage")
        r = check(*sys.argv[1:])
    except Reject as e:
        print("REJECTED", e)
        sys.exit(1)
    print("VERIFIED", sys.argv[1], "variables %d clauses %d cuts %d links %d certificate %s" % r)
