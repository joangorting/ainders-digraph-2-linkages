#!/usr/bin/env python3
"""Theorem B, first program: search for a finite structure of one case.

usage: b_first_find.py CASE OUT.jsonl          e.g.  b_first_find.py 3,5,c out.jsonl

CASE = m1,m2,m3 (numbers of inner vertices of P1,P2,P3); "c" is the contracted form x1 x2 mu x_{m-1} x_m.
Vertices are numbered 0=s1, 1=t1, 2=s2, 3=t2, then the inner vertices of P1, P2, P3 in order.
Clauses of type (ii) and (iii) are added only when a tentative solution violates them.  Each one is written to
OUT.jsonl as ["cut",X,S] or ["link",R,Q].  This program is only a finder: nothing it prints is trusted.
Exit code 0: the SAT solver reports a contradiction (every added clause is in OUT.jsonl).  Exit code 3: a structure was found.
"""
import itertools as I
import json
import random
import sys

from pysat.solvers import Cadical153

S1, T1, S2, T2 = range(4)


def main():
    case, out = sys.argv[1].split(","), sys.argv[2]
    random.seed(1)
    paths, mids, n = [], [], 4
    for z in case:
        m = 5 if z == "c" else int(z)
        if z == "c":
            mids.append(n + 2)
        paths.append(list(range(n, n + m)))
        n += m
    inner, V = list(range(4, n)), range(n)
    VQ = inner + [S2, T2]
    count = 0

    def new():
        nonlocal count
        count += 1
        return count

    A = {(u, v): new() for u in V for v in V if u != v}                # real arcs
    W = {(u, v): new() for u in VQ for v in VQ if u != v}              # virtual arcs
    C = [[-A[e], W[e]] for e in W]
    for u, w in I.combinations(V, 2):                                  # non-adjacency is transitive
        for v in V:
            if v not in (u, w):
                for z in (A[u, w], A[w, u]):
                    C.append([-z, A[u, v], A[v, u], A[v, w], A[w, v]])
    for u in mids:                                                     # mu is adjacent to everything
        C += [[A[u, v], A[v, u]] for v in V if v != u]
    for p in paths:                                                    # minimal paths
        f = [S1] + p + [T1]
        for i in range(len(f)):
            for j in range(i + 1, len(f)):
                C.append([A[f[i], f[j]]] if j == i + 1 else [-A[f[i], f[j]]])
    a, b, c = paths[0]                                                 # P1 is weak
    C += [[-A[a, c]], [-A[c, a]], [-A[b, a], -A[c, b]]]
    C += [[-W[S2, T2]], [-A[S2, T2]], [-A[S1, T1]]]
    S = Cadical153(bootstrap_with=C)

    def reach(adj, s, dead):
        par, q = {s: None}, [s]
        for u in q:
            for v in adj[u]:
                if v not in par and v not in dead:
                    par[v] = u
                    q.append(v)
        return par

    def unwind(par, t):
        r = [t]
        while par[r[-1]] is not None:
            r.append(par[r[-1]])
        return r[::-1]

    def real_paths(adj, limit):                                        # minimal s1-t1 paths
        st, k = [(S1, (S1,))], 0
        while st and k < limit:
            u, p = st.pop()
            nb = list(adj[u])
            random.shuffle(nb)
            for v in nb:
                if v == T1:
                    pp = p + (v,)
                    if any(pp[j] in adj[pp[i]] for i in range(len(pp)) for j in range(i + 2, len(pp))):
                        continue
                    k += 1
                    yield pp
                elif v > 3 and v not in p and not any(v in adj[y] for y in p[:-1]):
                    st.append((v, p + (v,)))

    cuttable = [u for u in inner if u not in mids]
    rounds = 0
    with open(out, "w") as log:
        while S.solve():
            rounds += 1
            M = set(l for l in S.get_model() if l > 0)
            adj = [[v for v in V if v != u and A[u, v] in M] for u in V]
            wd = {u: [v for v in VQ if v != u and W[u, v] in M] for u in VQ}
            new_clauses = []
            for X in I.combinations(cuttable, 2):
                par = reach(wd, S2, X)
                if T2 not in par:
                    rest = [v for v in VQ if v not in par and v not in X]
                    new_clauses.append([W[u, v] for u in par for v in rest])
                    log.write(json.dumps(["cut", list(X), sorted(par)]) + "\n")
            k = 0
            for r in real_paths(adj, 4000):
                par = reach(wd, S2, set(r))
                if T2 in par:
                    q = unwind(par, T2)
                    log.write(json.dumps(["link", list(r), q]) + "\n")
                    new_clauses.append([-A[e] for e in zip(r, r[1:])] + [-W[e] for e in zip(q, q[1:])])
                    k += 1
                    if k >= 60:
                        break
            if not new_clauses:
                print("STRUCTURE FOUND", sys.argv[1], "real arcs", {u: adj[u] for u in V}, "virtual arcs", wd)
                return 3
            for cl in new_clauses:
                S.add_clause(cl)
    print("no structure", sys.argv[1], "rounds", rounds)
    return 0


if __name__ == "__main__":
    sys.exit(main())
