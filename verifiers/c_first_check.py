#!/usr/bin/env python3
"""Theorem C, first program: checker for one case.  Shares no code with the finder.

usage: c_first_check.py CASE CERT.jsonl TMPDIR

It rebuilds conditions (i) from the text, checks that every certificate line is an instance of (ii) or (iii), and
lets cadical write a DRAT proof, with which drat-trim must verify that the clauses are contradictory.
No use of the assert statement.
The function refute, which calls the two tools, is the same in b_first_check.py, c_first_check.py and a_second_small.py.
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile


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
    types = case.split(",")
    need(len(types) == 3 and all(len(p) == 2 and set(p) <= set("01234cm") for p in types), "bad case name")
    verts, in_a, contracted, paths = ["s1", "t1", "s2", "t2"], {"s1", "s2"}, set(), []
    for k, p in enumerate(types):
        seq = []
        for clique, sym in zip("AB", p):
            if sym == "m":
                block = [f"{k}{clique}*"]
                contracted.add(block[0])
            elif sym == "c":
                block = [f"{k}{clique}first", f"{k}{clique}*", f"{k}{clique}last"]
                contracted.add(block[1])
            else:
                block = [f"{k}{clique}{q}" for q in range(int(sym))]
            seq += block
            verts += block
            if clique == "A":
                in_a |= set(block)
        paths.append(seq)
    inner, size, pos = set(verts[4:]), len(verts), {v: i for i, v in enumerate(verts)}

    def real(u, v):
        return 1 + pos[u] * size + pos[v]

    def virt(u, v):
        return 1 + size * size + pos[u] * size + pos[v]

    F = []
    for u in verts:
        for v in verts:
            if u == v:
                continue
            F.append((-real(u, v), virt(u, v)))
            if pos[u] < pos[v] and (u in in_a) == (v in in_a):
                F.append((real(u, v), real(v, u)))
    for seq in paths:
        full = ["s1"] + seq + ["t1"]
        for i, u in enumerate(full):
            for j in range(i + 1, len(full)):
                F.append((real(u, full[j]),) if j == i + 1 else (-real(u, full[j]),))
    for i in "12":
        F += [(-real("s" + i, "t" + i),), (-real("t" + i, "s" + i),)]
    F += [(-virt("s2", "t2"),), (-virt("t2", "s2"),)]

    ends, cuts, links = [("s1", "t1"), ("t1", "s1"), ("s2", "t2"), ("t2", "s2")], 0, 0
    lines, digest = read_lines(cert)
    for line in lines:
        item = parse(line)
        need(isinstance(item, list) and (item[:1], len(item)) in ((["cut"], 4), (["link"], 3)), "malformed line")
        need(all(isinstance(z, list) and z and all(type(i) is int and 0 <= i < size for i in z)
                 for z in (item[1], item[-1])), "malformed line")
        if item[0] == "cut":
            need(isinstance(item[2], list) and all(type(i) is int and 0 <= i < size for i in item[2]), "malformed line")
            need(len(item[1]) == 2, "malformed line")
            s, t = (verts[i] for i in item[1])
            X, side = {verts[i] for i in item[2]}, {verts[i] for i in item[3]}
            need((s, t) in ends, "wrong terminals")
            other = {"s2", "t2"} if s in ("s1", "t1") else {"s1", "t1"}
            need(len(X) == len(item[2]) <= 2 and X <= inner - contracted, "illegal deleted set")
            need(s in side and t not in side and not side & (X | other), "illegal side")
            F.append(tuple(virt(u, v) for u in verts if u in side
                           for v in verts if v not in side and v not in X and v not in other))
            cuts += 1
        else:
            R, Q = [verts[i] for i in item[1]], [verts[i] for i in item[2]]
            need((R[0], R[-1]) in ends and (Q[0], Q[-1]) in ends and R[0][1] != Q[0][1], "wrong end vertices")
            need(len(set(R)) == len(R) and len(set(Q)) == len(Q) and not set(R) & set(Q), "paths not disjoint")
            need(set(R[1:-1]) <= inner and set(Q[1:-1]) <= inner, "terminal inside a path")
            F.append(tuple(-real(u, v) for u, v in zip(R, R[1:])) + tuple(-virt(u, v) for u, v in zip(Q, Q[1:])))
            links += 1

    refute(2 * size * size, F, tmp)
    print("VERIFIED", case, "vertices", size, "clauses", len(F), "cuts", cuts, "links", links, "certificate", digest)


if __name__ == "__main__":
    main()
