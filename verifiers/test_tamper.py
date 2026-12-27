#!/usr/bin/env python3
"""Tampering tests: the listed faults in files, case lists, certificates, results, recorded logs and tools.

usage: test_tamper.py ROOT [-v]     (works on temporary copies only; -v prints one line for each test)

The tests cover the faults that are listed here and no others.  They also contain positive controls: untouched input
must be accepted, and so must harmless redundancy, that is, a certificate with admissible clauses that are repeated,
reordered or superfluous, or without a clause that is not needed.  The tool faults put a small shell script in
place of cadical or drat-trim, which for example claims a success that did not happen.

proof_tests shows what the acceptance of a proof means.  drat-trim works backwards from the contradiction.  In the
examples a proof with an invalid step that is not used, and a proof without a final empty clause, are accepted for a
contradictory formula, and the same proofs are refused when a needed clause is removed, so that the formula has a
solution.  A proof file with only a comment is accepted if unit propagation alone refutes the formula.

Which programs run with "python -O"?  Those that this program starts directly (list PY).  Not those that are started by
them: run_cases.py starts the finders and checkers without -O, and verify_all.sh starts all its programs without -O.
The environment variable PYTHONOPTIMIZE is passed on to all of them, except in script_tests, where the tests of a
damaged copy and of a damaged list set it to the empty value and to 2.

Stubs: receipt_tests uses a made-up log and made-up tables.  The five tests of the complete script with faulty tools
replace this program and a_first_small.py, and in three of them also a_second_small.py, by programs that print one line.
"""
import ast
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(sys.argv[1])
TMP = tempfile.mkdtemp()
PY = [sys.executable, "-B", "-O"]
done = wrong = 0


def run(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    return r.returncode, r.stdout + r.stderr


def report(name, ok, text=""):
    global done, wrong
    done += 1
    wrong += not ok
    if not ok or "-v" in sys.argv:
        print("  ok    " if ok else "  WRONG ", name, "|", text.strip().split("\n")[-1][-200:])


def rejects(name, cmd, word, **kw):
    code, text = run(cmd, **kw)
    report(name, code != 0 and word in text and "Traceback" not in text, "exit %s: %s" % (code, text))


def accepts(name, cmd, word, **kw):
    code, text = run(cmd, **kw)
    report(name, code == 0 and word in text, "exit %s: %s" % (code, text))


def tool(root, name):
    return PY + [os.path.join(root, "verifiers", name)]


def fresh():
    d = tempfile.mkdtemp(dir=TMP)
    c = os.path.join(d, "copy")
    shutil.copytree(ROOT, c, symlinks=True)
    return c


def text_of(path):
    with open(path) as f:
        return f.read()


def put(path, text):
    with open(path, "w") as f:
        f.write(text)


def fake(tool, body):
    """environment in which the given tool is replaced by a shell script"""
    d = tempfile.mkdtemp(dir=TMP)
    put(os.path.join(d, tool), "#!/bin/sh\n%s\n" % body)
    os.chmod(os.path.join(d, tool), 0o755)
    return dict(os.environ, PYTHON=sys.executable, PATH=d + os.pathsep + os.environ["PATH"])


# The solver is started as: cadical -q --no-binary FORMULA PROOF.   The proof checker: drat-trim FORMULA PROOF -t 40000.
REAL = shlex.quote(shutil.which("cadical") or "cadical")
FALSE = 'printf "p cnf 1 1\\n0\\n" > "$3"'
UNITS = 'printf "p cnf 1 2\\n1 0\\n-1 0\\n" > "$3"'
NO_PROOF = ': > "$4"; exit 20'
REWRITER = REAL + ' "$@"; r=$?; if [ $r = 20 ]; then ' + FALSE + '; : > "$4"; fi; exit $r'
SOLVER_FAULTS = [
    ("empty proof", NO_PROOF),
    ("no proof file", "exit 20"),
    ("proof with only the empty clause, which does not follow by unit propagation", 'echo 0 > "$4"; exit 20'),
    ("proof is a symbolic link", 'ln -s /dev/null "$4"; exit 20'),
    ("solver says satisfiable", "exit 10"),
    ("solver stores a false formula in its input, empty proof", FALSE + "; " + NO_PROOF),
    ("solver stores a false formula in its input, one-line proof", FALSE + '; echo 0 > "$4"; exit 20'),
    ("solver stores two contradictory units in its input", UNITS + '; echo 0 > "$4"; exit 20'),
    ("solver stores a false formula in its input after a true refutation", REWRITER),
    ("solver removes its input", 'echo 0 > "$4"; rm "$3"; exit 20'),
]
# Proofs that are not completely valid.  In SQUARE + [[-3, 4]] the step "3 0" is invalid (neither RUP nor RAT).
SQUARE = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
UNUSED = 'printf "3 0\\n1 0\\n0\\n" > "$4"; exit 20'
NO_END = 'printf "1 0\\n" > "$4"; exit 20'
COMMENT = 'echo "c no step" > "$4"; exit 20'
CHECKER_FAULTS = [
    ("drat-trim reports success and failure, exit code 1", 'echo "s VERIFIED"; echo "s NOT VERIFIED"; exit 1'),
    ("drat-trim reports success and failure, exit code 0", 'echo "s VERIFIED"; echo "s NOT VERIFIED"; exit 0'),
    ("drat-trim reports failure and success, exit code 0", 'echo "s NOT VERIFIED"; echo "s VERIFIED"; exit 0'),
    ("drat-trim reports success, exit code 1", 'echo "s VERIFIED"; exit 1'),
    ("drat-trim reports success twice", 'echo "s VERIFIED"; echo "s VERIFIED"; exit 0'),
    ("drat-trim reports success and a time-out", 'echo "s VERIFIED"; echo "s TIMEOUT"; exit 0'),
    ("drat-trim reports nothing", "exit 0"),
    ("drat-trim reports success in a comment only", 'echo "c s VERIFIED"; exit 0'),
    ("drat-trim reports success and is killed", 'echo "s VERIFIED"; kill -9 $$'),
]


def manifest_tests():
    def damage(name, f):
        c = fresh()
        f(c)
        rejects("manifest: " + name, tool(c, "manifest.py") + [c], "MANIFEST ERROR")
        shutil.rmtree(os.path.dirname(c))

    def j(c, *p):
        return os.path.join(c, *p)

    def swap(c):
        a, b = j(c, "data", "cases_C_first.txt"), j(c, "data", "cases_C_second.txt")
        x, y = text_of(a), text_of(b)
        put(a, y)
        put(b, x)

    def link(c):
        os.rename(j(c, "LICENSE"), j(os.path.dirname(c), "L"))
        os.symlink(j(os.path.dirname(c), "L"), j(c, "LICENSE"))

    def lines(c, f):
        L = text_of(j(c, "MANIFEST.sha256")).splitlines(True)
        put(j(c, "MANIFEST.sha256"), "".join(f(L)))

    accepts("manifest: untouched copy", tool(ROOT, "manifest.py") + [ROOT], "MANIFEST OK")
    damage("data file removed", lambda c: os.remove(j(c, "data", "cases_B.txt")))
    damage("one character of a data file changed", lambda c: put(j(c, "data", "cases_B.txt"), text_of(j(c, "data", "cases_B.txt")).replace("3,7,7", "3,7,6")))
    damage("program changed", lambda c: put(j(c, "verifiers", "b_first_check.py"), text_of(j(c, "verifiers", "b_first_check.py")) + "#\n"))
    damage("file added", lambda c: put(j(c, "data", "extra.txt"), "x\n"))
    damage("file copied under a second name", lambda c: shutil.copy(j(c, "data", "cases_B.txt"), j(c, "data", "cases_B2.txt")))
    damage("two files exchanged", swap)
    damage("file replaced by a symbolic link", link)
    def linked_folder(c, *p):
        os.mkdir(j(os.path.dirname(c), "D"))
        os.symlink(j(os.path.dirname(c), "D"), j(c, *p), target_is_directory=True)

    def folder(c, *p):
        os.mkdir(j(c, *p))
        put(j(c, *p, "x"), "x\n")

    def unreadable(name, *p):
        c = fresh()
        if not os.path.exists(j(c, *p)):
            folder(c, *p)
        mode = os.stat(j(c, *p)).st_mode
        os.chmod(j(c, *p), 0)
        rejects("manifest: " + name, tool(c, "manifest.py") + [c], "MANIFEST ERROR")
        os.chmod(j(c, *p), mode)
        shutil.rmtree(os.path.dirname(c))

    damage("folder added", lambda c: folder(c, "data", "sub"))
    damage("empty folder added", lambda c: os.mkdir(j(c, "data", "sub")))
    damage("symbolic link to a folder", lambda c: linked_folder(c, "data", "sub"))
    damage("second name (hard link) for a file", lambda c: os.link(j(c, "LICENSE"), j(c, "data", "hard")))
    damage("folder .git", lambda c: folder(c, ".git"))
    damage("empty folder .git", lambda c: os.mkdir(j(c, ".git")))
    damage("file .git", lambda c: put(j(c, ".git"), "gitdir: x\n"))
    damage("symbolic link .git to a folder", lambda c: linked_folder(c, ".git"))
    unreadable("folder added that cannot be read", "data", "sub")
    unreadable("listed folder that cannot be read", "data")
    unreadable("listed file that cannot be read", "LICENSE")
    damage("manifest removed", lambda c: os.remove(j(c, "MANIFEST.sha256")))
    damage("manifest line removed", lambda c: lines(c, lambda L: L[1:]))
    damage("manifest line duplicated", lambda c: lines(c, lambda L: L[:1] + L))
    damage("manifest emptied", lambda c: lines(c, lambda L: []))


def receipt_tests():
    """a made-up log and made-up tables: does the test on receipts/ notice faults, and a run that belongs to other files?"""
    c = fresh()
    box = os.path.join(c, "receipts")
    shutil.rmtree(box, ignore_errors=True)
    check, renew = tool(c, "manifest.py") + [c, "--receipts"], tool(c, "manifest.py") + [c, "--write"]
    run(renew)
    accepts("receipts: none", check, "RECEIPTS none")
    values = [x for x in run(check)[1].split("\n") if x.startswith(("PROGRAMS ", "TREE "))]
    os.mkdir(box)
    done, tables, content = [], [], {}
    for w, file in (("B_first", "cases_B.txt"), ("B_second", "cases_B.txt"), ("C_first", "cases_C_first.txt"), ("C_second", "cases_C_second.txt")):
        names = text_of(os.path.join(c, "data", file)).split()
        content[w] = "".join("%s\tmade-up result\n" % x for x in names)
        put(os.path.join(box, w + ".full.tsv"), content[w])
        done.append("%s full: %d of %d required cases VERIFIED, 0 failed (7 s)" % (w, len(names), len(names)))
        tables.append("RESULTS OK %s full %d cases, sha256 of the table %s" % (w, len(names), hashlib.sha256(content[w].encode()).hexdigest()))
    last = "FULL VERIFICATION PASSED: all 21 + 21 cases of Theorem B and all 1278 + 539 cases of Theorem C."
    good = values + ["some output"] + done + tables + ["", last]

    def case(name, log, word=None, end="\n"):
        put(os.path.join(box, "verify_all.full.log"), "\n".join(log) + end)
        run(renew)
        if word:
            accepts("receipts: " + name, check, word)
        else:
            rejects("receipts: " + name, check, "MANIFEST ERROR: receipts")

    def other(line):
        return line[:-1] + ("0" if line[-1] != "0" else "1")

    def exchange(old, new):
        if sum(x == old for x in good) != 1 or old == new:
            raise RuntimeError("test does not change exactly one line")
        return [new if x == old else x for x in good]

    case("matching log", good, "with exactly these files")
    case("other value TREE", exchange(good[1], other(good[1])), "NOTE: the value TREE")
    case("other programs", exchange(good[0], other(good[0])))
    case("no value PROGRAMS", good[1:])
    case("two values PROGRAMS", [other(good[0])] + good)
    case("no value TREE", good[:1] + good[2:])
    case("two values TREE", good[:2] + [other(good[1])] + good[2:])
    # three forged logs of the second review, and more of the same kind
    case("TREE without a value", exchange(good[1], "TREE "))
    case("zero of 21 cases verified", exchange(done[0], done[0].replace("21 of 21", "0 of 21")))
    case("last line with other words after PASSED", exchange(last, last.replace("PASSED:", "PASSED in error:")))
    case("TREE with a value of 63 digits", exchange(good[1], good[1][:-1]))
    case("TREE with more text", exchange(good[1], good[1] + " x"))
    case("PROGRAMS with more text", exchange(good[0], good[0] + " x"))
    case("last line with more text", exchange(last, last + " x"))
    case("last line with other numbers", exchange(last, last.replace("1278", "1277")))
    case("last line without a line end", good, end="")
    case("text after the last line", good + ["x"])
    case("last line twice", good + [last])
    for k, w in enumerate(("B_first", "B_second", "C_first", "C_second")):
        n = done[k].split()[2]
        case("one case of %s not verified" % w, exchange(done[k], done[k].replace(n + " of", "%d of" % (int(n) - 1))))
        case("one failed case of %s" % w, exchange(done[k], done[k].replace("0 failed", "1 failed")))
        case("no number of verified cases of %s" % w, [x for x in good if x != done[k]])
        case("other number of cases beside the hash of %s" % w, exchange(tables[k], tables[k].replace(" %s cases" % n, " %d cases" % (int(n) - 1))))
    case("number of verified cases twice", good[:3] + done[:1] + good[3:])
    case("number of verified cases with more text", exchange(done[1], done[1] + " x"))
    case("run not finished", good[:-1])
    case("quick run", good[:-1] + ["QUICK CHECK PASSED. Only a sample"])
    case("no hash of a table", [x for x in good if x != tables[2]])
    case("two hashes of a table", good[:3] + tables[2:3] + good[3:])
    case("other hash of a table", exchange(tables[2], other(tables[2])))
    case("hash of a table with more text", exchange(tables[2], tables[2] + " x"))
    table = os.path.join(box, "C_first.full.tsv")
    put(table, content["C_first"].replace("made-up", "changed", 1))
    case("table changed after the run, manifest renewed", good)
    short = content["C_first"].split("\n", 1)[1]
    put(table, short)
    case("table one row shorter, with its hash in the log", exchange(tables[2], tables[2][:-64] + hashlib.sha256(short.encode()).hexdigest()))
    os.remove(table)
    case("table removed after the run, manifest renewed", good)
    put(table, content["C_first"])
    path = os.path.join(c, "verifiers", "b_first_check.py")
    put(path, text_of(path) + "#\n")
    case("program changed after the run, manifest renewed", good)
    os.remove(os.path.join(box, "verify_all.full.log"))
    put(os.path.join(box, "x"), "x\n")
    run(renew)
    rejects("receipts: log removed", check, "MANIFEST ERROR: receipts")
    shutil.rmtree(os.path.dirname(c))


def list_tests():
    """the manifest is ignored here: these tests show that the case lists are checked by content as well"""
    c = fresh()

    def damage(name, file, f):
        path = os.path.join(c, "data", file)
        old = text_of(path)
        put(path, f(old))
        rejects("lists: " + name, tool(c, "cases.py") + [c], "CASE LIST ERROR")
        put(path, old)

    def L(f):
        return lambda s: "\n".join(f(s.split("\n")[:-1])) + "\n"

    accepts("lists: untouched", tool(c, "cases.py") + [c], "CASE LISTS OK")
    B, C1, C2 = "cases_B.txt", "cases_C_first.txt", "cases_C_second.txt"
    damage("B, case removed", B, L(lambda x: x[:7] + x[8:]))
    damage("B, case duplicated", B, L(lambda x: x[:7] + x[6:]))
    damage("B, case added", B, L(lambda x: x + ["4,4,4"]))
    damage("B, case replaced", B, L(lambda x: x[:-1] + ["3,c,7"]))
    damage("B, order changed", B, L(lambda x: x[::-1]))
    for file, tag in ((C1, "C first"), (C2, "C second")):
        damage(tag + ", first case removed", file, L(lambda x: x[1:]))
        damage(tag + ", last case removed", file, L(lambda x: x[:-1]))
        damage(tag + ", case duplicated", file, L(lambda x: x[:5] + x[4:]))
        damage(tag + ", case replaced by a duplicate", file, L(lambda x: x[:5] + x[4:5] + x[6:]))
        damage(tag + ", case replaced by an excluded one", file, L(lambda x: sorted(x[1:] + ["03,03,30"])))
        damage(tag + ", superfluous case added", file, L(lambda x: sorted(x + ["33,33,33" if "33,33,33" not in x else "mm,mm,mm"])))
        damage(tag + ", malformed case", file, L(lambda x: sorted(x[1:] + ["13,13,3x"])))
        damage(tag + ", file cut off", file, lambda s: s[:len(s) // 2])
        damage(tag + ", file emptied", file, lambda s: "")
    # positive control: the lists for C are tested for coverage; that they are the original files is shown by the manifest
    for file, tag, drop in ((C1, "C first", "13,1c,33"), (C2, "C second", "33,33,3c")):
        path = os.path.join(c, "data", file)
        old = text_of(path)
        rows = old.split()
        put(path, "\n".join(sorted([x for x in rows if x != drop] + ["33,33,33"])) + "\n")
        accepts("lists: %s, a case that is not needed exchanged for another one" % tag, tool(c, "cases.py") + [c],
                "CASE LISTS OK" if drop in rows and "33,33,33" not in rows else "test does not fit the list")
        put(path, old)


def result_tests():
    from_list = text_of(os.path.join(ROOT, "data", "cases_B.txt")).split()
    tail = " variables 344 clauses 4255 cuts 814 links 2206 certificate " + "0123456789abcdef" * 4 + " seconds 0.3"
    good = ["%s\tVERIFIED %s%s\n" % (x, x, tail) for x in from_list]
    path = os.path.join(TMP, "res")
    cmd = tool(ROOT, "run_cases.py") + ["--audit", ROOT, "B_first", "full", path]

    def case(name, rows, ok=False):
        put(path, "".join(rows))
        (accepts if ok else rejects)("results: " + name, cmd, "RESULTS OK" if ok else "RUN FAILED")

    case("complete", good, ok=True)
    case("one case missing", good[1:])
    case("one case twice", good + good[:1])
    case("one case replaced by a copy", good[:-1] + good[:1])
    case("one case failed", good[:-1] + [from_list[-1] + "\tFAILED checker\n"])
    case("result of another case", good[:-1] + [good[-1].split("\t")[0] + "\t" + good[0].split("\t")[1]])
    case("unknown case", good + ["4,4,4\tVERIFIED 4,4,4%s\n" % tail])

    def last(name, old, new):
        case("last line " + name, good[:-1] + [good[-1].replace(old, new)])

    last("cut off after the name", tail, " ")
    last("without a number of clauses", " clauses 4255", "")
    last("with a word in place of a number", "4255", "many")
    last("with a negative number", "4255", "-4255")
    last("with a hash of 63 digits", "f seconds", " seconds")
    last("with a hash of 65 digits", "f seconds", "ff seconds")
    last("without the time", " seconds 0.3", "")
    last("with more text", "seconds 0.3", "seconds 0.3 REJECTED")
    last("of the form of another program", "variables", "vertices")
    last("without a line end", "\n", "")
    case("empty", [])


def certificate_tests():
    work = os.path.join(TMP, "w")
    os.mkdir(work)
    cert, bad = os.path.join(work, "good"), os.path.join(work, "bad")
    so = os.path.join(TMP, "oracle.so")
    subprocess.run([os.environ.get("CC", "cc"), "-O2", "-shared", "-fPIC", "-o", so, os.path.join(ROOT, "verifiers", "c_second_oracle.c")], check=True)

    def suite(which, case, other, edits, oracle=()):
        subprocess.run(PY + [os.path.join(ROOT, "verifiers", which + "_find.py"), *oracle, case, cert], check=True, capture_output=True)
        check = tool(ROOT, which + "_check.py")
        accepts(which + ": genuine certificate", check + [case, cert, work], "VERIFIED " + case)
        rejects(which + ": certificate of another case", check + [other, cert, work], "REJECTED")
        rejects(which + ": unknown case name", check + ["3,3,x", cert, work], "REJECTED")
        L = text_of(cert).splitlines(True)
        for name, f in edits:
            put(bad, "".join(f(list(L))))
            rejects("%s: %s" % (which, name), check + [case, bad, work], "REJECTED")
        for name, body in SOLVER_FAULTS:
            rejects("%s: %s" % (which, name), check + [case, cert, work], "REJECTED", env=fake("cadical", body))
        for name, body in CHECKER_FAULTS:
            rejects("%s: %s" % (which, name), check + [case, cert, work], "REJECTED", env=fake("drat-trim", body))

    def plus(*items):
        return lambda L: L + [json.dumps(x) + "\n" for x in items]

    # B, case 3,3,c: P1 = 4 5 6, P2 = 7 8 9, P3 = 10 11 mu=12 13 14
    def b_edits(cut, link):
        return [
            ("no added clauses", lambda L: []),
            ("half of the clauses removed", lambda L: L[::2]),
            ("line cut off", lambda L: L[:-1] + [L[-1][:-3]]),
            ("deleted set contains mu", plus(cut([12], [2, 4]))),
            ("three deleted vertices", plus(cut([4, 5, 7], [2, 6]))),
            ("a deleted terminal", plus(cut([0], [2, 6]))),
            ("side contains t2", plus(cut([4], [2, 3]))),
            ("side does not contain s2", plus(cut([4], [5, 6]))),
            ("side meets the deleted set", plus(cut([4], [2, 4]))),
            ("paths share a vertex", plus(link([0, 4, 9, 1], [2, 4, 3]))),
            ("path repeats a vertex", plus(link([0, 4, 5, 4, 1], [2, 7, 3]))),
            ("first path in the wrong direction", plus(link([1, 4, 0], [2, 7, 3]))),
            ("path runs through a terminal of the other pair", plus(link([0, 3, 1], [2, 7, 3]))),
            ("one path missing", plus(link([0, 4, 1], [2]))),
            ("vertex number out of range", plus(link([0, 99, 1], [2, 7, 3]))),
            ("negative vertex number", plus(link([0, -1, 1], [2, 7, 3]))),
            ("truth value in place of a vertex", plus(link([0, 4, True], [2, 7, 3]))),
        ]

    suite("b_first", "3,3,c", "3,3,5", b_edits(lambda X, S: ["cut", X, S], lambda R, Q: ["link", R, Q]))
    suite("b_second", "3,3,c", "3,3,5", b_edits(lambda X, S: ["X", X, S], lambda R, Q: [R, Q]))

    # C, case 03,03,m1: P1 = 4 5 6 (B), P2 = 7 8 9 (B), P3 = contracted 10 (A), 11 (B)
    suite("c_first", "03,03,m1", "03,03,31", [
        ("no added clauses", lambda L: []),
        ("half of the clauses removed", lambda L: L[::2]),
        ("line cut off", lambda L: L[:-1] + [L[-1][:-3]]),
        ("deleted set contains a contracted vertex", plus(["cut", [2, 3], [10], [2, 4]])),
        ("three deleted vertices", plus(["cut", [2, 3], [4, 5, 7], [2, 6]])),
        ("side contains a terminal of the other pair", plus(["cut", [2, 3], [4], [2, 0]])),
        ("side contains the target", plus(["cut", [2, 3], [4], [2, 3]])),
        ("cut between different pairs", plus(["cut", [2, 1], [4], [2, 6]])),
        ("both paths join the same pair", plus(["link", [0, 4, 1], [1, 7, 0]])),
        ("paths share a vertex", plus(["link", [0, 4, 1], [2, 4, 3]])),
        ("path runs through a terminal", plus(["link", [0, 2, 1], [2, 7, 3]])),
        ("path from s1 to s2", plus(["link", [0, 4, 2], [2, 7, 3]])),
        ("vertex number out of range", plus(["link", [0, 12, 1], [2, 7, 3]])),
        ("unknown kind of line", plus(["unit", [4], [5]])),
    ])
    n = 12

    def R(p, q):
        return 1 + 2 * (p * n + q)

    def V(p, q):
        return R(p, q) + 1

    def clause(*c):
        def f(L):
            h = L[0].split()
            h[3] = str(int(h[3]) + 1)
            return [" ".join(h) + "\n"] + L[1:] + [" ".join(map(str, c + (0,))) + "\n"]
        return f

    def drop_literal(L):
        k = max(i for i, x in enumerate(L[1:], 1) if not x.startswith("-") and len(x.split()) > 6)
        return L[:k] + [x.split(" ", 1)[1] for x in L[k:k + 1]] + L[k + 1:]

    def base_only(L):
        h = L[0].split()
        h[3] = "203"
        return [" ".join(h) + "\n"] + L[1:204]

    every = [v for v in range(4, 12)]
    suite("c_second", "03,03,m1", "03,03,31", [
        ("only the base clauses", base_only),
        ("clause count wrong", lambda L: L[:-1]),
        ("empty clause added", clause()),
        ("unjustified unit clause added", clause(R(0, 1))),
        ("literal removed from a cut", drop_literal),
        ("deleted set contains a contracted vertex", clause(*[V(2, q) for q in every + [3] if q != 10])),
        ("three deleted vertices", clause(*[V(2, q) for q in every + [3] if q not in (4, 5, 7)])),
        ("cut with real arcs", clause(*[R(2, q) for q in every + [3]])),
        ("paths share a vertex", clause(-R(0, 4), -R(4, 1), -V(2, 4), -V(4, 3))),
        ("path runs through a terminal", clause(-R(0, 2), -R(2, 1), -V(2, 7), -V(7, 3))),
        ("arcs do not form a path", clause(-R(0, 4), -R(5, 1), -V(2, 7), -V(7, 3))),
        ("both paths join the same pair", clause(-R(0, 4), -R(4, 1), -V(1, 7), -V(7, 0))),
        ("mixed signs", clause(-R(0, 4), V(4, 1))),
        ("variable out of range", clause(2 * n * n + 1, 5)),
        ("text in a clause", lambda L: L[:-1] + ["1 x 0\n"]),
    ], oracle=(so,))


def redundancy_tests():
    """positive controls: these certificates differ from the genuine ones, and accepting them is right"""
    work = tempfile.mkdtemp(dir=TMP)
    so, cert, new = (os.path.join(work, x) for x in ("oracle.so", "good", "new"))
    subprocess.run([os.environ.get("CC", "cc"), "-O2", "-shared", "-fPIC", "-o", so, os.path.join(ROOT, "verifiers", "c_second_oracle.c")], check=True)
    for which, case, oracle, extra in (
            ("b_first", "3,3,3", (), ["link", [0, 4, 7, 1], [2, 8, 10, 3]]), ("b_second", "3,3,3", (), [[0, 4, 7, 1], [2, 8, 10, 3]]),
            ("c_first", "1m,1m,1m", (), ["link", [0, 4, 7, 1], [2, 6, 3]]), ("c_second", "1m,1m,1m", (so,), None)):
        subprocess.run(PY + [os.path.join(ROOT, "verifiers", which + "_find.py"), *oracle, case, cert], check=True, capture_output=True)
        L = text_of(cert).splitlines(True)
        check, head = tool(ROOT, which + "_check.py") + [case, new, work], []
        if which == "c_second":                      # base clauses come first; -R(2,3) follows from R(2,3) => V(2,3) and -V(2,3)
            head, L = L[:1], L[1:]
            n = 10
            drop = "-%d 0\n" % (1 + 2 * (2 * n + 3))
            extra_line = "-%d -%d -%d -%d -%d 0\n" % tuple([1 + 2 * (p * n + q) for p, q in ((0, 4), (4, 7), (7, 1))]
                                                         + [2 + 2 * (p * n + q) for p, q in ((2, 6), (6, 3))])
        else:
            drop, extra_line = None, json.dumps(extra) + "\n"

        def write(rows):
            put(new, "".join(("p cnf %s %d\n" % (head[0].split()[2], len(rows)) if head else "",) + tuple(rows)))

        for name, rows in (("first clause repeated", L[:1] + L), ("all clauses twice", L + L), ("last clause repeated", L + L[-1:]),
                           ("clauses in reverse order", L[::-1]), ("superfluous admissible clause added", L + [extra_line])):
            write(rows)
            accepts("redundancy, %s: %s" % (which, name), check, "VERIFIED " + case)
        if drop:
            write([x for x in L if x != drop])
            code, text = run(check)
            report("redundancy, c_second: base clause left out that follows from others", drop in L and code == 0, text)
        # some single clause can be left out; which one, may depend on the version of the solver library
        some = False
        for k in range(20):
            write(L[:k] + L[k + 1:])
            some = some or run(check)[0] == 0
            if some:
                break
        report("redundancy, %s: a single clause that is not needed left out" % which, some, "clause %d of %d" % (k + 1, len(L)))


def header_tests():
    """c_second_check.py reads a CNF: a header that two programs could read in different ways must be refused"""
    work = tempfile.mkdtemp(dir=TMP)
    path = os.path.join(work, "cert")
    cmd = tool(ROOT, "c_second_check.py")
    # case 03,03,30 has a structure, so nothing may be accepted.  drat-trim would read the additional fields as clauses.
    for name, text in (("normal header", "p cnf 338 1\n-3 0\n"), ("additional field 0", "p cnf 338 1 0\n-3 0\n"),
                       ("additional fields 3 0", "p cnf 338 2 3 0\n-3 0\n-59 0\n"), ("no clauses", "p cnf 338 0\n")):
        put(path, text)
        for env_name, env in (("true tools", None), ("solver with an empty proof", fake("cadical", NO_PROOF)),
                              ("solver with a one-line proof", fake("cadical", 'echo 0 > "$4"; exit 20')),
                              ("solver that stores a false formula", fake("cadical", FALSE + "; " + NO_PROOF))):
            rejects("header, %s, %s" % (name, env_name), cmd + ["03,03,30", path, work], "REJECTED", env=env)
    for which, case in (("b_first", "3,3,3"), ("b_second", "3,3,3"), ("c_first", "03,03,30")):
        put(path, "")
        for env_name, env in (("true tools", None), ("solver that stores a false formula", fake("cadical", FALSE + "; " + NO_PROOF))):
            rejects("no added clauses, %s, %s" % (which, env_name), tool(ROOT, which + "_check.py") + [case, path, work], "REJECTED", env=env)
    so = os.path.join(work, "oracle.so")
    subprocess.run([os.environ.get("CC", "cc"), "-O2", "-shared", "-fPIC", "-o", so, os.path.join(ROOT, "verifiers", "c_second_oracle.c")], check=True)
    subprocess.run(tool(ROOT, "c_second_find.py") + [so, "1m,1m,1m", path], check=True, capture_output=True)
    head, rest = text_of(path).split("\n", 1)
    p, cnf, nv, nc = head.split()
    accepts("header, genuine file", cmd + ["1m,1m,1m", path, work], "VERIFIED 1m,1m,1m")
    for name, text in (("field added", head + " 0\n" + rest), ("comment added", head + " c\n" + rest), ("space at the end", head + " \n" + rest),
                       ("two spaces", "p  cnf %s %s\n" % (nv, nc) + rest), ("tabulator", "p\tcnf %s %s\n" % (nv, nc) + rest),
                       ("space in front", " " + head + "\n" + rest), ("leading zero", "p cnf 0%s %s\n" % (nv, nc) + rest),
                       ("leading zero in the count", "p cnf %s 0%s\n" % (nv, nc) + rest), ("plus sign", "p cnf %s +%s\n" % (nv, nc) + rest),
                       ("comment line before it", "c x\n" + head + "\n" + rest), ("header twice", head + "\n" + head + "\n" + rest),
                       ("carriage return", head + "\r\n" + rest), ("count too large", "p cnf %s %d\n" % (nv, int(nc) + 1) + rest),
                       ("count too small", "p cnf %s %d\n" % (nv, int(nc) - 1) + rest), ("other number of variables", "p cnf %d %s\n" % (int(nv) + 2, nc) + rest),
                       ("missing", rest), ("empty file", "")):
        with open(path, "wb") as f:
            f.write(text.encode())
        rejects("header, " + name, cmd + ["1m,1m,1m", path, work], "REJECTED")
    lines = rest.split("\n")
    for name, first in (("two clauses in one line", lines[0] + " " + lines[1]), ("two spaces", lines[0].replace(" ", "  ", 1)),
                        ("repeated literal", lines[0].split()[0] + " " + lines[0]), ("no final 0", lines[0][:-2])):
        put(path, "\n".join([head, first] + lines[1:]))
        rejects("clause line, " + name, cmd + ["1m,1m,1m", path, work], "REJECTED")


def function_tests():
    """the functions that call the two tools, tested directly on tiny formulas"""
    work = tempfile.mkdtemp(dir=TMP)
    for module, name in (("a_second_small", "refute"), ("b_first_check", "refute"), ("c_first_check", "refute"),
                         ("b_second_check", "certify"), ("c_second_check", "certify")):
        def call(clauses):
            code = ("import sys; sys.dont_write_bytecode = True; sys.path.insert(0, sys.argv[1]); import %s as m\n"
                    "try: m.%s(2, %r, sys.argv[2])\n"
                    "except getattr(m, 'Reject', SystemExit) as e: print('REJECTED', e); sys.exit(1)\n"
                    "print('ACCEPTED')" % (module, name, clauses))
            return PY + ["-c", code, os.path.join(ROOT, "verifiers"), work]
        square = [[1, 2], [1, -2], [-1, 2], [-1, -2]]
        accepts(module + ": small contradiction", call(square), "ACCEPTED")
        accepts(module + ": two contradictory units (refuted without search)", call([[1], [-1]]), "ACCEPTED")
        for title, clauses, env in (
                ("satisfiable", square[:3], None), ("no clauses", [], None), ("empty clause", square + [[]], None),
                ("only an empty clause", [[]], None), ("literal 0", square + [[0]], None), ("literal out of range", square + [[3]], None),
                ("empty clause, solver with an empty proof", [[1], []], fake("cadical", NO_PROOF)),
                ("contradictory units, solver with an empty proof", [[1], [-1]], fake("cadical", NO_PROOF)),
                ("satisfiable, one-line proof", square[:3], fake("cadical", 'echo 0 > "$4"; exit 20')),
                ("satisfiable, false formula stored in the input", square[:3], fake("cadical", FALSE + '; echo 0 > "$4"; exit 20')),
                ("satisfiable, contradictory units stored in the input", square[:3], fake("cadical", UNITS + '; echo 0 > "$4"; exit 20'))):
            rejects(module + ": " + title, call(clauses), "REJECTED", env=env)
        # what does drat-trim get?  This one keeps a copy of its input and notes where it was.
        seen = os.path.join(work, "seen")
        spy = fake("drat-trim", 'cp "$1" %s; echo "$1" > %s.path; echo "s VERIFIED"' % (seen, seen))
        put(os.path.join(spy["PATH"].split(os.pathsep)[0], "cadical"), '#!/bin/sh\necho "$3" > %s.solver; echo 0 > "$4"; exit 20\n' % seen)
        os.chmod(os.path.join(spy["PATH"].split(os.pathsep)[0], "cadical"), 0o755)
        code, text = run(call(square), env=spy)
        a, b = (os.path.dirname(text_of(seen + x).strip()) for x in (".path", ".solver"))
        report(module + ": drat-trim gets the clauses from memory, in another folder; both folders are removed",
               code == 0 and text_of(seen) == "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n" and a != b and not a.startswith(b)
               and not os.path.exists(a) and not os.path.exists(b), text)


def proof_tests():
    """what does it mean that a proof is accepted?  drat-trim shows a contradiction; it does not certify every step"""
    work = tempfile.mkdtemp(dir=TMP)
    formula, proof = os.path.join(work, "f.cnf"), os.path.join(work, "p.drat")
    put(formula, "p cnf 4 5\n" + "".join("%d %d 0\n" % tuple(c) for c in SQUARE + [[-3, 4]]))
    put(proof, "3 0\n1 0\n0\n")
    code, text = run(["drat-trim", formula, proof, "-t", "40000"])
    report("proof with an invalid unused step: backward checking accepts it", code == 0 and "\ns VERIFIED\n" in text, text)
    code, text = run(["drat-trim", formula, proof, "-t", "40000", "-f"])
    report("proof with an invalid unused step: forward checking refuses it", code != 0 and "\ns NOT VERIFIED\n" in text and "\ns VERIFIED\n" not in text, text)
    for module, name in (("a_second_small", "refute"), ("b_first_check", "refute"), ("c_first_check", "refute"),
                         ("b_second_check", "certify"), ("c_second_check", "certify")):
        for title, body, clauses, ok in (
                ("invalid unused step, contradictory formula", UNUSED, SQUARE + [[-3, 4]], True),
                ("the same proof, one needed clause removed", UNUSED, SQUARE[:3] + [[-3, 4]], False),
                ("no final empty clause, contradictory formula", NO_END, SQUARE, True),
                ("the same proof, one needed clause removed", NO_END, SQUARE[:3], False),
                ("only a comment, unit propagation refutes the formula", COMMENT, [[1], [-1]], True),
                ("only a comment, a step is needed", COMMENT, SQUARE, False),
                ("only a comment, satisfiable formula", COMMENT, [[1], [2]], False)):
            code = ("import sys; sys.dont_write_bytecode = True; sys.path.insert(0, sys.argv[1]); import %s as m\n"
                    "try: m.%s(4, %r, sys.argv[2])\n"
                    "except getattr(m, 'Reject', SystemExit) as e: print('REJECTED', e); sys.exit(1)\n"
                    "print('ACCEPTED')" % (module, name, clauses))
            cmd = PY + ["-c", code, os.path.join(ROOT, "verifiers"), work]
            (accepts if ok else rejects)("%s: %s" % (module, title), cmd, "ACCEPTED" if ok else "REJECTED", env=fake("cadical", body))
    accepts("a_second_small, n=5, only a comment (unit propagation refutes the formula)", tool(ROOT, "a_second_small.py") + ["5", work],
            "contradiction VERIFIED OK", env=fake("cadical", COMMENT))
    rejects("a_second_small, n=6, only a comment", tool(ROOT, "a_second_small.py") + ["6", work], "NOT VERIFIED", env=fake("cadical", COMMENT))


def runner_tests():
    """the same tool faults seen from run_cases.py and a_second_small.py"""
    work = tempfile.mkdtemp(dir=TMP)
    so = os.path.join(work, "oracle.so")
    subprocess.run([os.environ.get("CC", "cc"), "-O2", "-shared", "-fPIC", "-o", so, os.path.join(ROOT, "verifiers", "c_second_oracle.c")], check=True)
    for name, body in SOLVER_FAULTS:
        rejects("a_second_small, " + name, tool(ROOT, "a_second_small.py") + ["6", work], "NOT VERIFIED", env=fake("cadical", body))
    for name, body in CHECKER_FAULTS:
        rejects("a_second_small, " + name, tool(ROOT, "a_second_small.py") + ["6", work], "NOT VERIFIED", env=fake("drat-trim", body))
    for which, case in (("B_first", "3,3,3"), ("B_second", "3,3,3"), ("C_first", "1m,1m,1m"), ("C_second", "1m,1m,1m")):
        code = ("import sys; sys.dont_write_bytecode = True; sys.path.insert(0, sys.argv[1]); import run_cases\n"
                "t = run_cases.one((%r, %r, sys.argv[2], sys.argv[3]))[1]; print(t); sys.exit(not t.startswith('VERIFIED '))" % (which, case))
        cmd = PY + ["-c", code, os.path.join(ROOT, "verifiers"), work, so]
        accepts("one case of %s, true tools" % which, cmd, "VERIFIED " + case)
        rejects("one case of %s, solver stores a false formula in its input" % which, cmd, "FAILED checker", env=fake("cadical", REWRITER))
        rejects("one case of %s, drat-trim contradicts itself" % which, cmd, "FAILED checker", env=fake("drat-trim", CHECKER_FAULTS[0][1]))
    cmd = tool(ROOT, "run_cases.py") + [ROOT, "B_first", "quick", work, "2"]
    rejects("list B_first: all cases fail, all are reported, then the program fails", cmd, "B_first 5/5 ", env=fake("cadical", "exit 10"))
    rejects("list B_first: solver stores a false formula in its input", cmd, "B_first 5/5 ", env=fake("cadical", REWRITER))


def example_tests():
    c = fresh()
    path = os.path.join(c, "data", "examples.json")
    for key, arc in (("ten_vertices", [0, 3]), ("thirteen_vertices", [1, 0])):
        d = json.loads(text_of(os.path.join(ROOT, "data", "examples.json")))
        d[key].remove(arc)
        put(path, json.dumps(d))
        rejects("examples: arc removed from " + key, tool(c, "examples.py") + [c], "WRONG")


def script_tests():
    env = dict(os.environ, PYTHON=sys.executable)
    for opt in ("", "2"):
        c = fresh()
        path = os.path.join(c, "data", "cases_C_first.txt")
        put(path, text_of(path).split("\n", 1)[1])
        rejects("verify_all.sh stops on a damaged copy" + (" (PYTHONOPTIMIZE=2)" if opt else ""),
                ["bash", os.path.join(c, "verify_all.sh"), "--quick"], "MANIFEST ERROR", env=dict(env, PYTHONOPTIMIZE=opt))
        shutil.rmtree(os.path.join(c, "receipts"), ignore_errors=True)  # otherwise the older log already stops the script
        run(PY + [os.path.join(c, "verifiers", "manifest.py"), c, "--write"])
        rejects("verify_all.sh stops on a damaged list with a renewed manifest" + (" (PYTHONOPTIMIZE=2)" if opt else ""),
                ["bash", os.path.join(c, "verify_all.sh"), "--quick"], "CASE LIST ERROR", env=dict(env, PYTHONOPTIMIZE=opt))
    # The complete script with faulty tools.  In these copies this test program is replaced by one that does nothing (it
    # would start itself again); in some of them also programs for Theorem A, so that the script reaches Theorem B.
    small, second = ["test_tamper.py", "a_first_small.py"], ["test_tamper.py", "a_first_small.py", "a_second_small.py"]
    for title, removed, env, word in (
            ("solver stores a false formula in its input, stage 5", small, fake("cadical", REWRITER), "NOT VERIFIED"),
            ("solver stores a false formula in its input, stage 7", second, fake("cadical", REWRITER), "RUN FAILED"),
            ("drat-trim contradicts itself, stage 5", small, fake("drat-trim", CHECKER_FAULTS[0][1]), "NOT VERIFIED"),
            ("drat-trim contradicts itself, stage 7", second, fake("drat-trim", CHECKER_FAULTS[0][1]), "RUN FAILED"),
            ("solver without a proof, stage 7", second, fake("cadical", 'if [ "$1" = --version ]; then exit 0; fi; ' + NO_PROOF), "RUN FAILED")):
        c = fresh()
        shutil.rmtree(os.path.join(c, "receipts"), ignore_errors=True)
        for x in removed:
            put(os.path.join(c, "verifiers", x), "print('left out in this test')\n")
        run(PY + [os.path.join(c, "verifiers", "manifest.py"), c, "--write"])
        rejects("verify_all.sh, " + title, ["bash", os.path.join(c, "verify_all.sh"), "--quick"], word, env=env)
    rejects("verify_all.sh: unknown option", ["bash", os.path.join(ROOT, "verify_all.sh"), "--fast"], "usage", env=env)
    for name in sorted(os.listdir(os.path.join(ROOT, "verifiers"))):
        if name.endswith(".py"):
            tree = ast.parse(text_of(os.path.join(ROOT, "verifiers", name)))
            report("no assert statement in " + name, not any(isinstance(x, ast.Assert) for x in ast.walk(tree)))


try:
    for f in (manifest_tests, receipt_tests, list_tests, result_tests, certificate_tests, redundancy_tests,
              header_tests, function_tests, proof_tests, runner_tests, example_tests, script_tests):
        a = done
        f()
        print("  %-20s %3d tests" % (f.__name__, done - a), flush=True)
finally:
    shutil.rmtree(TMP, ignore_errors=True)
print("TAMPERING TESTS", "OK" if not wrong else "WRONG", "%d of %d behaved as required" % (done - wrong, done))
sys.exit(1 if wrong else 0)
