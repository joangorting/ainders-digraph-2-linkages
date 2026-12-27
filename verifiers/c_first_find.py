#!/usr/bin/env python3
"""Theorem C, first program: search for a finite structure.

usage: c_first_find.py CASE OUT.jsonl      one case, e.g. c_first_find.py 13,3m,cc out.jsonl
       c_first_find.py --tree              recompute the list of cases (about 70 minutes on one core)

CASE = three path types.  A type is two symbols: the block of the path in A, then the block in B.
0,1,2,3,4: exact block size; m: any size >= 3, contracted to one vertex; c: any size >= 5, first vertex,
contracted middle, last vertex.  Vertices: 0=s1, 1=t1, 2=s2, 3=t2, then the blocks in order.
Output lines: ["cut",[s,t],X,S] for (ii), ["link",R,Q] for (iii).  Nothing this program prints is trusted.
Exit code 0: the SAT solver reports a contradiction.  Exit code 3: a structure was found.
"""
import itertools as I
import json
import random
import sys

from pysat.solvers import Cadical153

S1, T1, S2, T2 = range(4)
D1, D2 = [(S1, T1), (T1, S1)], [(S2, T2), (T2, S2)]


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


def real_paths(adj, s, t, limit):
    st, k = [(s, (s,))], 0
    while st and k < limit:
        u, p = st.pop()
        nb = list(adj[u])
        random.shuffle(nb)
        for v in nb:
            if v == t:
                pp = p + (v,)
                if any(pp[j] in adj[pp[i]] for i in range(len(pp)) for j in range(i + 2, len(pp))):
                    continue
                k += 1
                yield pp
            elif v > 3 and v not in p and not any(v in adj[y] for y in p[:-1]):
                st.append((v, p + (v,)))


def solve(case):
    """returns (True, items) if no structure exists, else (False, items)"""
    random.seed(1)
    side, n, paths, contracted = {S1: 0, S2: 0, T1: 1, T2: 1}, 4, [], set()
    for z in case:
        p = []
        for sd, d in enumerate(z):
            if d == "c":
                k = 3
                contracted.add(n + 1)
            elif d == "m":
                k = 1
                contracted.add(n)
            else:
                k = int(d)
            for _ in range(k):
                side[n] = sd
                p.append(n)
                n += 1
        paths.append(p)
    inner, V, count = list(range(4, n)), range(n), 0

    def new():
        nonlocal count
        count += 1
        return count

    A = {(u, v): new() for u in V for v in V if u != v}
    W = {(u, v): new() for u in V for v in V if u != v}
    C = [[-A[e], W[e]] for e in A]
    C += [[A[u, v], A[v, u]] for u, v in I.combinations(V, 2) if side[u] == side[v]]
    for p in paths:
        f = [S1] + p + [T1]
        for i in range(len(f)):
            for j in range(i + 1, len(f)):
                C.append([A[f[i], f[j]]] if j == i + 1 else [-A[f[i], f[j]]])
    C += [[-A[e]] for e in D1 + D2] + [[-W[e]] for e in D2]
    S, items = Cadical153(bootstrap_with=C), []
    cuttable = [u for u in inner if u not in contracted]
    while S.solve():
        M = set(l for l in S.get_model() if l > 0)
        adj = [[v for v in V if v != u and A[u, v] in M] for u in V]
        wd = [[v for v in V if v != u and W[u, v] in M] for u in V]
        new_clauses = []
        for X in I.combinations(cuttable, min(2, len(cuttable))):
            for (s, t), other in ((D2[0], D1[0]), (D2[1], D1[0]), (D1[1], D2[0]), (D1[0], D2[0])):
                dead = set(X) | set(other)
                par = reach(wd, s, dead)
                if t not in par:
                    new_clauses.append([W[u, v] for u in par for v in V if v not in par and v not in dead])
                    items.append(["cut", [s, t], list(X), sorted(par)])
        k = 0
        for real, virt in ((D1, D2), (D2, D1)):
            for d in real:
                for r in real_paths(adj, *d, 400):
                    for e in virt:
                        par = reach(wd, e[0], set(r))
                        if e[1] in par:
                            q = unwind(par, e[1])
                            new_clauses.append([-A[a] for a in zip(r, r[1:])] + [-W[a] for a in zip(q, q[1:])])
                            items.append(["link", list(r), q])
                            k += 1
                    if k >= 80:
                        break
        if not new_clauses:
            S.delete()
            return False, items
        for cl in new_clauses:
            S.add_clause(cl)
    S.delete()
    return True, items


def canon(sp):
    """order of the three paths; reversal of all arcs together with exchange of A and B"""
    return min(tuple(sorted(sp)), tuple(sorted(p[::-1] for p in sp)))


def tree():
    types = [a + b for a in "012m" for b in "012m" if "m" in a + b or int(a) + int(b) >= 3]
    roots = sorted({canon(t) for t in I.combinations_with_replacement(types, 3)
                    if not (any(p[0] == "0" for p in t) and any(p[1] == "0" for p in t))})
    seen, leaves, stack = set(), [], roots[::-1]
    while stack:
        sp = stack.pop()
        if sp in seen:
            continue
        seen.add(sp)
        if solve(sp)[0]:
            leaves.append(",".join(sp))
            continue
        if not any("m" in p for p in sp):
            print("STRUCTURE FOUND", ",".join(sp))
            return 3
        i = max((k for k in range(3) if "m" in sp[k]), key=lambda k: (sp[k].count("m"), k))
        stack += [canon(sp[:i] + (sp[i].replace("m", ch, 1),) + sp[i + 1:]) for ch in "34c"]
    print("\n".join(sorted(leaves)))
    return 0


def main():
    if sys.argv[1] == "--tree":
        return tree()
    ok, items = solve(sys.argv[1].split(","))
    with open(sys.argv[2], "w") as h:
        h.writelines(json.dumps(x) + "\n" for x in items)
    print("no structure" if ok else "STRUCTURE FOUND", sys.argv[1], "items", len(items))
    return 0 if ok else 3


if __name__ == "__main__":
    sys.exit(main())
