#!/usr/bin/env python3
"""Theorem A, small orders, first program.   usage: a_first_small.py N

Finds all 4-strong semicomplete multipartite digraphs on N vertices in which the pairs (0,1), (2,3) have no
unilateral linkage.  The partite classes are fixed by a set partition; strong connectivity is tested by breadth-first
search after deleting three vertices; linkages are found by depth-first search; the SAT solver is Glucose.
The answer is only as reliable as this program (no proof file is written); in the second program the final
contradiction is verified by drat-trim.
Theorem A is proved by hand and does not depend on this test.
"""
import itertools as I
import os
import sys
from collections import deque

from pysat.solvers import Glucose4

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from examples import eight_vertex, isomorphic  # noqa: E402


def class_patterns(n):
    """set partitions of the vertices with 0,1 together and 2,3 together (otherwise an arc gives a linkage)"""
    def rec(s, mx):
        if len(s) == n:
            yield tuple(s)
            return
        i = len(s)
        for c in ([s[0]] if i == 1 else [s[2]] if i == 3 else range(mx + 2)):
            yield from rec(s + [c], max(mx, c))
    reps = {}
    for p in rec([0], 0):
        a, b, f = p[0], p[2], p[4:]
        ca, cb = f.count(a), 0 if a == b else f.count(b)
        rest = tuple(sorted((f.count(c) for c in set(f) - {a, b}), reverse=True))
        reps.setdefault((a == b, max(ca, cb), min(ca, cb), rest), p)
    return [reps[k] for k in sorted(reps)]


def reach(adj, s, dead):
    seen, q = {s}, deque([s])
    while q:
        for v in adj[q.popleft()]:
            if v not in seen and v not in dead:
                seen.add(v)
                q.append(v)
    return seen


def cut(adj, radj, n):
    for S in I.combinations(range(n), 3):
        rest = set(range(n)) - set(S)
        v0 = min(rest)
        F = reach(adj, v0, set(S))
        if len(F) < n - 3:
            return F, rest - F
        B = reach(radj, v0, set(S))
        if len(B) < n - 3:
            return rest - B, B
    return None


def linkage(adj):
    def paths(s, t, dead):
        st = [(s,)]
        while st:
            p = st.pop()
            for v in adj[p[-1]]:
                if v == t:
                    yield p + (t,)
                elif v not in p and v not in dead:
                    st.append(p + (v,))

    def shortest(s, t, dead):
        par, q = {s: None}, deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v in par or v in dead:
                    continue
                par[v] = u
                if v == t:
                    r = [t]
                    while par[r[-1]] is not None:
                        r.append(par[r[-1]])
                    return r[::-1]
                q.append(v)
        return None

    for s, t in ((0, 1), (1, 0)):
        for p in paths(s, t, {2, 3}):
            for a, b in ((2, 3), (3, 2)):
                q = shortest(a, b, set(p))
                if q:
                    return p, q
    return None


def main():
    n = int(sys.argv[1])
    found, patterns = [], class_patterns(n)
    for p in patterns:
        if max(p) == 0:
            continue
        var = {}
        for u, v in I.permutations(range(n), 2):
            if p[u] != p[v]:
                var[u, v] = len(var) + 1
        S = Glucose4(bootstrap_with=[[var[u, v], var[v, u]] for u, v in var if u < v])
        while S.solve():
            M = set(x for x in S.get_model() if x > 0)
            adj = [[v for v in range(n) if (u, v) in var and var[u, v] in M] for u in range(n)]
            radj = [[u for u in range(n) if v in adj[u]] for v in range(n)]
            c = cut(adj, radj, n)
            if c:
                S.add_clause([var[u, v] for u in c[0] for v in c[1] if (u, v) in var])
                continue
            k = linkage(adj)
            if k:
                S.add_clause([-var[e] for q in k for e in zip(q, q[1:])])
                continue
            found.append({(u, v) for u in range(n) for v in adj[u]})
            S.add_clause([-x if x in M else x for x in var.values()])
        S.delete()
    good = not found if n != 8 else found and all(isomorphic(G, eight_vertex(), 8) for G in found)
    print("A first program: n=%d, %d class patterns, exceptions %d%s" % (n, len(patterns), len(found),
          ", all isomorphic to the 8-vertex digraph" if n == 8 and good else ""), "OK" if good else "WRONG")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
