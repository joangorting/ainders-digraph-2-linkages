#!/usr/bin/env python3
"""Checks every explicit digraph used in the paper by plain enumeration (standard library only).

usage: examples.py ROOT
"""
import itertools as I
import json
import os
import sys


def eight_vertex():
    """the 8-vertex digraph of Bang-Jensen, Chen, Cheng and Yan: 0,1=s1,t1  2,3=s2,t2  4,5=x1,x2  6,7=y1,y2"""
    A, B, X, Y = (0, 1), (2, 3), (4, 5), (6, 7)
    E = {e for U, W in ((A, B), (B, A), (A, X), (X, B), (B, Y), (Y, A)) for e in I.product(U, W)}
    return E | {(4, 5), (5, 4), (6, 7), (7, 6), (4, 6), (6, 5), (5, 7), (7, 4)}


def hub_family(p, q):
    """the 3-strong digraph H(p,q): 0,1=s1,t1  2,3=s2,t2  4=h, then p vertices of K, q vertices of L"""
    A, B, h, K, L = (0, 1), (2, 3), (4,), tuple(range(5, 5 + p)), tuple(range(5 + p, 5 + p + q))
    pairs = ((A, B), (B, A), (A, K), (K, B), (B, L), (L, A), (A, h), (h, B), (h, K), (K, h), (h, L), (L, h))
    return {e for U, W in pairs for e in I.product(U, W)}


def out_lists(G, n):
    return [[v for v in range(n) if (u, v) in G] for u in range(n)]


def isomorphic(G, H, n):
    if len(G) != len(H):
        return False
    def profile(E, v):
        return (sum(a == v for a, _ in E), sum(b == v for _, b in E), sum(a == v and (b, a) in E for a, b in E))
    pg, ph = [profile(G, v) for v in range(n)], [profile(H, v) for v in range(n)]

    def extend(f):
        k = len(f)
        if k == n:
            return True
        return any(extend(f + [w]) for w in range(n) if w not in f and pg[k] == ph[w]
                   and all(((k, i) in G) == ((w, f[i]) in H) and ((i, k) in G) == ((f[i], w) in H) for i in range(k)))
    return extend([])


def is_smd(G, n):
    non = [[(u, v) not in G and (v, u) not in G for v in range(n)] for u in range(n)]
    return all((u, u) not in G for u in range(n)) and \
        all(non[u][w] for u, v, w in I.product(range(n), repeat=3) if non[u][v] and non[v][w])


def strongly_connected(adj, radj, rest):
    for nb in (adj, radj):
        s = min(rest)
        seen, st = {s}, [s]
        while st:
            for v in nb[st.pop()]:
                if v in rest and v not in seen:
                    seen.add(v)
                    st.append(v)
        if seen != rest:
            return False
    return True


def strong_connectivity(G, n):
    """largest k such that G is k-strong: at least k+1 vertices and no set of fewer than k vertices disconnects it"""
    adj = out_lists(G, n)
    radj = [[u for u in range(n) if (u, v) in G] for v in range(n)]
    for k in range(n - 1):
        if any(not strongly_connected(adj, radj, set(range(n)) - set(S)) for S in I.combinations(range(n), k)):
            return k
    return n - 1


def inner_sets(adj, s, t, ban):
    """inclusion-minimal nonempty inner vertex sets of s-t paths avoiding ban (the arc s->t is counted separately)"""
    res, st = set(), [(s,)]
    while st:
        p = st.pop()
        for v in adj[p[-1]]:
            if v == t:
                if len(p) > 1:
                    res.add(frozenset(p[1:]))
            elif v not in p and v not in ban:
                st.append(p + (v,))
    return [f for f in res if not any(g < f for g in res)]


def packing(sets):
    best, st = 0, [(0, [])]
    while st:
        i, ch = st.pop()
        best = max(best, len(ch))
        st += [(j + 1, ch + [sets[j]]) for j in range(i, len(sets)) if all(not sets[j] & c for c in ch)]
    return best


def local_data(G, n):
    """(numbers of internally disjoint paths s1t1, t1s1, s2t2, t2s2; directed linkage?; unilateral linkage?)"""
    adj = out_lists(G, n)
    F = {(s, t): inner_sets(adj, s, t, ban) for s, t, ban in ((0, 1, (2, 3)), (1, 0, (2, 3)), (2, 3, (0, 1)), (3, 2, (0, 1)))}

    def linked(d, e):
        if (d in G and F[e]) or (e in G and F[d]) or (d in G and e in G):
            return True
        return any(not a & b for a in F[d] for b in F[e])
    counts = tuple((d in G) + packing(F[d]) for d in ((0, 1), (1, 0), (2, 3), (3, 2)))
    return counts, linked((0, 1), (2, 3)), any(linked(d, e) for d in ((0, 1), (1, 0)) for e in ((2, 3), (3, 2)))


def is_cobipartite(G, n):
    non = [[v for v in range(n) if v != u and (u, v) not in G and (v, u) not in G] for u in range(n)]
    col = {}
    for r in range(n):
        if r in col:
            continue
        col[r], st = 0, [r]
        while st:
            u = st.pop()
            for v in non[u]:
                if v not in col:
                    col[v] = 1 - col[u]
                    st.append(v)
                elif col[v] == col[u]:
                    return False
    return True


def main():
    with open(os.path.join(sys.argv[1], "data", "examples.json"), encoding="ascii") as f:
        data = json.load(f)
    G8 = eight_vertex()
    ten = {tuple(e) for e in data["ten_vertices"]}
    thirteen = {tuple(e) for e in data["thirteen_vertices"]}
    tests = [
        ("8 vertices: semicomplete multipartite", is_smd(G8, 8), True),
        ("8 vertices: co-bipartite", is_cobipartite(G8, 8), True),
        ("8 vertices: strong connectivity", strong_connectivity(G8, 8), 4),
        ("8 vertices: path counts and linkages", local_data(G8, 8), ((2, 2, 2, 2), False, False)),
        ("10 vertices: semicomplete multipartite", is_smd(ten, 10), True),
        ("10 vertices: strong connectivity", strong_connectivity(ten, 10), 4),
        ("10 vertices: path counts s1t1, s2t2; directed linkage", [local_data(ten, 10)[0][i] for i in (0, 2)] + [local_data(ten, 10)[1]], [3, 2, False]),
        ("13 vertices: co-bipartite", is_cobipartite(thirteen, 13), True),
        ("13 vertices: path counts; directed linkage; unilateral linkage", local_data(thirteen, 13), ((3, 10, 3, 10), False, True)),
        ("13 vertices: arc t1->s1 present", (1, 0) in thirteen, True),
        ("isomorphism test rejects a changed digraph", isomorphic(G8, (G8 - {(4, 6)}) | {(6, 4)}, 8), False),
    ]
    for p, q in ((1, 1), (1, 2), (2, 1), (2, 2), (1, 4), (3, 3)):
        G, n = hub_family(p, q), 5 + p + q
        tests.append(("H(%d,%d): multipartite, strong connectivity, unilateral linkage" % (p, q),
                      (is_smd(G, n), strong_connectivity(G, n), local_data(G, n)[2]), (True, 3, False)))
    bad = 0
    for name, got, want in tests:
        ok = got == want
        bad += not ok
        print(" ", "ok   " if ok else "WRONG", name, got)
    print("EXAMPLES", "OK" if not bad else "WRONG", len(tests), "checks")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
