#!/usr/bin/env python3
"""Theorem A, small orders, second program.   usage: a_second_small.py N TMPDIR

One formula for all semicomplete multipartite digraphs on N vertices: free arcs, transitive non-adjacency, an arc
across every partition left by three deleted vertices, linkages forbidden together with all their images under
permutations of the non-terminals, lexicographic symmetry breaking.  For N = 8 the solutions are listed and blocked.
The final formula is then given to cadical, and drat-trim must verify that it is contradictory (function refute, the same
as in the first checkers of Theorems B and C).
Theorem A is proved by hand and does not depend on this test.
"""
import itertools
import os
import shutil
import subprocess
import sys
import tempfile

from pysat.solvers import Solver

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from examples import eight_vertex, isomorphic, strong_connectivity  # noqa: E402


def build(n):
    V, var = range(n), {}
    for u, v in itertools.permutations(V, 2):
        var[u, v] = len(var) + 1
    cl = []
    for u, v, w in itertools.permutations(V, 3):
        if u < w:
            for x in (var[u, w], var[w, u]):
                cl.append([var[u, v], var[v, u], var[v, w], var[w, v], -x])
    for S in itertools.combinations(V, 3):
        rest = [v for v in V if v not in S]
        for m in range(1, 2 ** len(rest) - 1):
            U = [x for i, x in enumerate(rest) if m >> i & 1]
            W = [x for i, x in enumerate(rest) if not m >> i & 1]
            cl.append([var[u, w] for u in U for w in W])
    top = len(var)
    for a, b in zip(range(4, n), range(5, n)):             # arcs to and from the terminals, lexicographically sorted
        prev = None
        for x, y in zip([var[t, a] for t in range(4)] + [var[a, t] for t in range(4)],
                        [var[t, b] for t in range(4)] + [var[b, t] for t in range(4)]):
            g = [] if prev is None else [-prev]
            top += 1
            cl += [g + [-x, y], g + [x, y, top], g + [-x, -y, top]]
            prev = top
    return var, cl, top


def bfs(adj, s, t, banned):
    par, fr = {s: None}, [s]
    for u in fr:
        for v in adj[u]:
            if v in banned or v in par:
                continue
            par[v] = u
            if v == t:
                p = [v]
                while par[p[-1]] is not None:
                    p.append(par[p[-1]])
                return p[::-1]
            fr.append(v)
    return None


def shortest_linkage(adj):
    best = None
    for a, b in ((0, 1), (1, 0)):
        stack = [(a,)]
        while stack:
            p = stack.pop()
            if best and len(p) + 2 >= best[0]:
                continue
            for v in adj[p[-1]]:
                if v in p or v in (2, 3):
                    continue
                q = p + (v,)
                if v != b:
                    stack.append(q)
                    continue
                for c, d in ((2, 3), (3, 2)):
                    o = bfs(adj, c, d, set(q))
                    if o and (best is None or len(q) + len(o) < best[0]):
                        best = (len(q) + len(o), q, tuple(o))
    return best


def orbit(P, Q, var, n):
    ins, out = [v for v in P + Q if v >= 4], set()
    for im in itertools.permutations(range(4, n), len(ins)):
        f = dict(zip(ins, im))
        for pp in (P, tuple({0: 1, 1: 0}.get(v, v) for v in P)):
            for qq in (Q, tuple({2: 3, 3: 2}.get(v, v) for v in Q)):
                arcs = list(zip(pp, pp[1:])) + list(zip(qq, qq[1:]))
                out.add(tuple(sorted(-var[f.get(u, u), f.get(v, v)] for u, v in arcs)))
    return sorted(out)


def need(ok, why):
    if not ok:
        print("WRONG: contradiction NOT VERIFIED:", why)
        sys.exit(1)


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
    n, tmp = int(sys.argv[1]), sys.argv[2]
    var, clauses, top = build(n)
    s, found, linkages = Solver(name="cadical153", bootstrap_with=clauses), [], 0

    def add(c):
        clauses.append(list(c))
        s.add_clause(list(c))

    while s.solve():
        M = set(x for x in s.get_model() if x > 0)
        adj = [[v for v in range(n) if u != v and var[u, v] in M] for u in range(n)]
        k = shortest_linkage(adj)
        if k:
            linkages += 1
            for c in orbit(k[1], k[2], var, n):
                add(c)
            continue
        G = {(u, v) for u in range(n) for v in adj[u]}
        if strong_connectivity(G, n) < 4:
            print("WRONG: solution is not 4-strong")
            return 1
        found.append(G)
        for im in itertools.permutations(range(4, n)):
            f = dict(zip(range(4, n), im))
            add([-var[f.get(u, u), f.get(v, v)] if (u, v) in G else var[f.get(u, u), f.get(v, v)] for u, v in var])
    refute(top, clauses, tmp)
    good = not found if n != 8 else found and all(isomorphic(G, eight_vertex(), 8) for G in found)
    print("A second program: n=%d, %d clauses, exceptions %d%s, contradiction VERIFIED" % (n, len(clauses), len(found),
          " (isomorphic to the 8-vertex digraph)" if n == 8 and good else ""),
          "OK" if good else "WRONG")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
