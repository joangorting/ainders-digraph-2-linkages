#!/usr/bin/env python3
"""Theorem C, second program: separate search, written from the text of the proof.

usage: c_second_find.py ORACLE.so CASE OUT.cnf     one case
       c_second_find.py ORACLE.so --tree           recompute the list of cases (a few minutes)

Variables: real arc p->q is 1+2(pn+q), virtual arc p=>q is 2+2(pn+q), with n vertices numbered as in the first
program.  OUT.cnf holds the base clauses followed by the added clauses; the checker tests each of them.
Exit code 0: the SAT solver reports a contradiction.  Exit code 3: a structure was found.
"""
import ctypes
import itertools
import sys

from pysat.solvers import Solver

VALUE = {"0": 0, "1": 1, "2": 2, "3": 3, "4": 4, "m": 3, "c": 5}


def load(path):
    f = ctypes.CDLL(path).violated
    f.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_int, ctypes.c_int, ctypes.c_void_p, ctypes.c_int]
    return f


def base(case):
    side, contr, paths = [0, 1, 0, 1], 0, []
    for ty in case:
        seq = [0]
        for sd, sym in enumerate(ty):
            for f in {"m": [1], "c": [0, 1, 0]}.get(sym) or [0] * int(sym):
                contr |= f << len(side)
                seq.append(len(side))
                side.append(sd)
        paths.append(seq + [1])
    n = len(side)

    def R(p, q):
        return 1 + 2 * (p * n + q)

    def V(p, q):
        return 2 + 2 * (p * n + q)

    C = []
    for p, q in itertools.permutations(range(n), 2):
        C.append([-R(p, q), V(p, q)])
        if p < q and side[p] == side[q]:
            C.append([R(p, q), R(q, p)])
    for P in paths:
        for i, j in itertools.combinations(range(len(P)), 2):
            C.append([R(P[i], P[j])] if j == i + 1 else [-R(P[i], P[j])])
    for s, t in ((0, 1), (1, 0), (2, 3), (3, 2)):
        C.append([-R(s, t)])
    return n, contr, C + [[-V(2, 3)], [-V(3, 2)]]


def solve(violated, case):
    n, contr, C = base(case)
    nv, extra, size = 2 * n * n, [], 2000000
    buf, Model = (ctypes.c_int * size)(), ctypes.c_int * (2 * n * n)
    with Solver(name="cadical195", bootstrap_with=C + [[nv, -nv]]) as s:
        while s.solve():
            m = s.get_model()[:nv]
            m = Model(*(m + [-i for i in range(len(m) + 1, nv + 1)]))
            k, p = violated(n, m, contr, 12, 8, buf, size), 0
            if k == 0:
                return False, n, C, extra
            for _ in range(k):
                w = buf[p]
                cl = buf[p + 1:p + 1 + w]
                p += 1 + w
                extra.append(cl)
                s.add_clause(cl)
    return True, n, C, extra


def canon(p):
    return min(tuple(sorted(p)), tuple(sorted(x[::-1] for x in p)))


def tree(violated):
    types = [a + b for a in "012m" for b in "012m" if VALUE[a] + VALUE[b] >= 3]
    todo = sorted({canon(p) for p in itertools.product(types, repeat=3)
                   if not (any(x[0] == "0" for x in p) and any(x[1] == "0" for x in p))})
    seen, leaves = set(todo), []
    while todo:
        p = todo.pop()
        if solve(violated, p)[0]:
            leaves.append(",".join(p))
            continue
        where = [(k, s) for k in range(3) for s in (0, 1) if p[k][s] == "m"]
        if not where:
            print("STRUCTURE FOUND", ",".join(p))
            return 3
        k, s = where[0]
        for x in "34c":
            q = [list(z) for z in p]
            q[k][s] = x
            q = canon(tuple("".join(z) for z in q))
            if q not in seen:
                seen.add(q)
                todo.append(q)
    print("\n".join(sorted(leaves)))
    return 0


def main():
    violated = load(sys.argv[1])
    if sys.argv[2] == "--tree":
        return tree(violated)
    ok, n, C, extra = solve(violated, sys.argv[2].split(","))
    with open(sys.argv[3], "w") as h:
        h.write("p cnf %d %d\n" % (2 * n * n, len(C) + len(extra)))
        h.writelines(" ".join(map(str, c)) + " 0\n" for c in C + extra)
    print("no structure" if ok else "STRUCTURE FOUND", sys.argv[2], "added clauses", len(extra))
    return 0 if ok else 3


if __name__ == "__main__":
    sys.exit(main())
