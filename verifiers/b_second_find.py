#!/usr/bin/env python3
"""Theorem B, second program: separate search, written from the text of the proof.

usage: b_second_find.py CASE OUT.jsonl

Same task and same vertex numbering as b_first_find.py, but no shared code: iterative deepening over induced real paths,
cuts taken from both ends, another solver version.  Output lines: ["X",X,S] for (ii) and [R,Q] for (iii).
Exit code 0: the SAT solver reports a contradiction.  Exit code 3: a structure was found.  Nothing it prints is trusted.
"""
import itertools
import json
import sys

from pysat.solvers import Solver

CAP_LINKS, CAP_CUTS = 40, 12


class Case:
    def __init__(self, forms):
        self.P, self.mu, k = [], set(), 4
        for f in forms:
            m = 5 if f == "c" else int(f)
            p = list(range(k, k + m))
            k += m
            if f == "c":
                self.mu.add(p[2])
            self.P.append(p)
        self.N, self.SP, self.n = k, list(range(4, k)), 0
        self.A = {(u, v): self.new() for u in range(k) for v in range(k) if u != v}
        self.V = {(p, q): self.new() for p in self.SP + [2] for q in self.SP + [3] if p != q}
        A, V, cl = self.A, self.V, []
        for (u, w), x in A.items():
            for v in range(k):
                if v not in (u, w):
                    cl.append([-x, A[u, v], A[v, u], A[v, w], A[w, v]])
        for m in sorted(self.mu):
            cl += [[A[m, v], A[v, m]] for v in range(k) if v != m]
        for p in self.P:
            q = [0] + p + [1]
            for i, j in itertools.combinations(range(len(q)), 2):
                cl.append([A[q[i], q[j]]] if j == i + 1 else [-A[q[i], q[j]]])
        a, b, c = self.P[0]
        cl += [[-A[a, c]], [-A[c, a]], [-A[b, a], -A[c, b]]]
        for (p, q), x in V.items():
            if (p, q) == (2, 3):
                cl.append([-x])
            cl.append([-A[p, q], x])
        self.cl = cl

    def new(self):
        self.n += 1
        return self.n

    def cuts(self, V):
        vout = {u: [v for v in self.SP + [3] if (u, v) in V] for u in self.SP + [2]}
        vin = {v: [u for u in self.SP + [2] if (u, v) in V] for v in self.SP + [3]}
        res = []
        for X in itertools.combinations([v for v in self.SP if v not in self.mu], 2):
            for nb, st, go in ((vout, 2, 3), (vin, 3, 2)):
                R, fr = {st}, [st]
                while fr:
                    for v in nb.get(fr.pop(), ()):
                        if v not in R and v not in X:
                            R.add(v)
                            fr.append(v)
                if go in R:
                    break
                S = tuple(sorted(R if st == 2 else set(self.SP + [2]) - R - set(X)))
                res.append((len(S) * (len(self.SP) + 1 - len(X) - (len(S) - 1)), X, S))
        return [(X, S) for _, X, S in sorted(set(res))[:CAP_CUTS]]

    def links(self, A, V):
        out = [[v for v in self.SP + [1] if (u, v) in A] if u != 1 else [] for u in range(self.N)]
        vout = {u: [v for v in self.SP + [3] if (u, v) in V] for u in self.SP + [2]}
        res = []

        def bfs(bad):
            par, fr = {2: None}, [2]
            while fr:
                nx = []
                for u in fr:
                    for v in vout[u]:
                        if v not in par and v not in bad:
                            par[v] = u
                            if v == 3:
                                q = [v]
                                while par[q[-1]] is not None:
                                    q.append(par[q[-1]])
                                return q[::-1]
                            nx.append(v)
                fr = nx
            return None

        for length in range(2, self.N):
            stack = [[0]]
            while stack:
                p = stack.pop()
                for v in out[p[-1]]:
                    if v in p or any((w, v) in A for w in p[:-1]):
                        continue
                    if v == 1:
                        if len(p) == length:
                            q = bfs(set(p))
                            if q:
                                res.append((p + [v], q))
                            if len(res) >= CAP_LINKS:
                                return res
                    elif len(p) < length:
                        stack.append(p + [v])
            if length > 8 and res:
                return res
        return res


def main():
    x = Case(sys.argv[1].split(","))
    S, rounds = Solver(name="cadical195", bootstrap_with=x.cl), 0
    with open(sys.argv[2], "w") as log:
        while S.solve():
            rounds += 1
            M = set(l for l in S.get_model() if l > 0)
            A = {e for e, y in x.A.items() if y in M}
            V = {e for e, y in x.V.items() if y in M}
            links, cuts = x.links(A, V), x.cuts(V)
            if not links and not cuts:
                print("STRUCTURE FOUND", sys.argv[1], sorted(A), sorted(V - A))
                return 3
            for X, C in cuts:
                log.write(json.dumps(["X", X, C]) + "\n")
                S.add_clause([x.V[p, q] for p in C for q in x.SP + [3] if q not in C and q not in X])
            for R, Q in links:
                log.write(json.dumps([R, Q]) + "\n")
                S.add_clause([-x.A[e] for e in zip(R, R[1:])] + [-x.V[e] for e in zip(Q, Q[1:])])
    print("no structure", sys.argv[1], "rounds", rounds)
    return 0


if __name__ == "__main__":
    sys.exit(main())
