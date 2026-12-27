#!/usr/bin/env python3
"""Theorem C, second program: checker for one case.

No code is shared with the finders or with the first pair of programs.  The functions load and certify are the same
as in b_second_check.py.

usage: c_second_check.py CASE CASE.cnf TMPDIR

The input is a plain CNF with the header "p cnf VARIABLES CLAUSES" and nothing else in the first line.  Every clause
is decoded and must be one of: a condition (i), an instance of (ii), an instance of (iii).  The decoded clauses, not
the file, then go to cadical and drat-trim.  Clauses of (i) may be missing or repeated: a contradiction in some of the
clauses is enough.  Nothing else is accepted.  No assert statements.
"""
import hashlib
import itertools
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


def path_of(edges):
    """order a set of arcs that must form one directed path"""
    nxt = dict(edges)
    ensure(len(nxt) == len(edges), "two arcs leave one vertex")
    start = set(nxt) - set(nxt.values())
    ensure(len(start) == 1, "arcs do not form one path")
    v = start.pop()
    P = [v]
    while v in nxt and len(P) <= len(edges):
        v = nxt[v]
        P.append(v)
    ensure(len(P) == len(edges) + 1 and len(set(P)) == len(P), "arcs do not form one path")
    return P


def check(case, cnf, tmp):
    types = case.split(",")
    ensure(len(types) == 3 and all(len(z) == 2 and set(z) <= set("01234mc") for z in types), "case name")
    side, contracted, paths = [0, 1, 0, 1], set(), []
    for z in types:
        P = [0]
        for sd in (0, 1):
            y = z[sd]
            for f in [1] if y == "m" else [0, 1, 0] if y == "c" else [0] * int(y):
                if f:
                    contracted.add(len(side))
                P.append(len(side))
                side.append(sd)
        paths.append(P + [1])
    n = len(side)

    def R(p, q):
        return 1 + 2 * (p * n + q)

    def V(p, q):
        return R(p, q) + 1

    B = set()
    for p, q in itertools.permutations(range(n), 2):
        B.add(frozenset((-R(p, q), V(p, q))))
        if side[p] == side[q]:
            B.add(frozenset((R(p, q), R(q, p))))
    for P in paths:
        for x, y in itertools.combinations(range(len(P)), 2):
            B.add(frozenset([R(P[x], P[y]) if y - x == 1 else -R(P[x], P[y])]))
    for p, q in ((0, 1), (1, 0), (2, 3), (3, 2)):
        B.add(frozenset([-R(p, q)]))
    B |= {frozenset([-V(2, 3)]), frozenset([-V(3, 2)])}
    pairs, terminals = {frozenset((0, 1)), frozenset((2, 3))}, {0, 1, 2, 3}
    count = {"base": 0, "cut": 0, "link": 0}
    lines, digest = load(cnf)
    nv, F = 2 * n * n, []
    ensure(len(lines) >= 1 and lines[0] == "p cnf %d %d" % (nv, len(lines) - 1), "header")
    for line in lines[1:]:
        ensure(re.fullmatch(r"(-?[1-9][0-9]{0,8} )+0", line) is not None, "malformed clause")
        c = tuple(int(x) for x in line.split(" ")[:-1])
        ensure(all(1 <= abs(x) <= nv for x in c) and len(set(c)) == len(c), "malformed clause")
        F.append(c)
        if frozenset(c) in B:
            count["base"] += 1
        elif all(x > 0 for x in c):                                       # (ii)
            ensure(all(x % 2 == 0 for x in c), "positive real arc")
            E = {divmod((x - 2) // 2, n) for x in c}
            S, T = {p for p, q in E}, {q for p, q in E}
            ensure(not S & T and E == set(itertools.product(S, T)), "not a complete cut")
            ok = False
            for s, t in ((0, 1), (1, 0), (2, 3), (3, 2)):
                if s in S and t in T:
                    other = terminals - {s, t}
                    X = set(range(n)) - S - T - other
                    ok = not (S | T) & other and len(X) <= 2 and not X & contracted and not X & terminals
            ensure(ok, "not an instance of (ii)")
            count["cut"] += 1
        else:                                                             # (iii)
            ensure(all(x < 0 for x in c), "mixed clause")
            r = path_of([divmod((-x - 1) // 2, n) for x in c if -x % 2 == 1])
            q = path_of([divmod((-x - 2) // 2, n) for x in c if -x % 2 == 0])
            a, b = frozenset((r[0], r[-1])), frozenset((q[0], q[-1]))
            ensure(a in pairs and b in pairs and a != b and not set(r) & set(q), "not a linkage")
            ensure(not set(r[1:-1] + q[1:-1]) & terminals, "terminal inside a path")
            count["link"] += 1
    certify(nv, F, tmp)
    return n, count, digest


if __name__ == "__main__":
    try:
        if len(sys.argv) != 4:
            raise Reject("usage")
        n, k, digest = check(*sys.argv[1:])
    except Reject as e:
        print("REJECTED", e)
        sys.exit(1)
    print("VERIFIED", sys.argv[1], "vertices", n, "base", k["base"], "cuts", k["cut"], "links", k["link"], "certificate", digest)
