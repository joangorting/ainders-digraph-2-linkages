# 2-linkages in semicomplete multipartite and co-bipartite digraphs: answers to three questions

One proof by hand, two computer-assisted proofs.

**Author:** Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark
**ORCID:** [0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957)
**License:** MIT, for the complete archive: the paper, the programs and the data (`LICENSE`)

## Summary of Results

This archive accompanies the paper [`paper/linkages.pdf`](paper/linkages.pdf). It answers three problems posed by Bang-Jensen, Chen, Cheng and Yan in *The unilateral 2-linkage problem* (`arXiv:2610.36895v1`). All three answers are "yes".

| | Result | Kind of proof | Role of the programs |
|---|---|---|---|
| A | Every 4-strong semicomplete multipartite digraph on at least 9 vertices is unilaterally 2-linked. The 8-vertex digraph of that paper is the only exception. | by hand | none in the proof; small orders are tested as a control |
| B | Every 5-strong semicomplete multipartite digraph is 2-linked. | **computer-assisted** | 21 finite cases |
| C | Every 5-strong co-bipartite digraph is unilaterally 2-linked. | **computer-assisted** | a finite list of cases: 1278 in the first list, 539 in the second |

B and C follow from local theorems that assume only three internally disjoint paths for each pair of terminals (for C: three in each of the two directions). The connectivity bounds are best possible; the paper gives the source or the example for each bound.

To our knowledge the three results are new. MathSciNet was not searched, and zbMATH was not searched systematically.

**There is no Lean formalisation, or formalisation in any other proof assistant, of any part of this work.**

## Directory Layout

- `paper/`: LaTeX source `linkages.tex` and PDF `linkages.pdf`.
- `verify_all.sh`: runs all checks, in a quick or a full mode.
- `data/`: the lists of cases (`cases_B.txt`, `cases_C_first.txt`, `cases_C_second.txt`) and two explicit digraphs (`examples.json`).
- `verifiers/`: the programs.
  - `b_first_*.py`, `c_first_*.py`: the first pair of programs, written together with the proofs.
  - `b_second_*.py`, `c_second_*`: the second pair, written later, during an independent review, from the text of the proofs. It shares no code with the first pair and differs in the numbering of the variables, the search strategy, the format of the added clauses and, for C, the list of cases. The numbering of the vertices and the underlying clauses are the same. The parts of both pairs that call `cadical` and `drat-trim` were rewritten on the same occasion, after the first review by an AI system from OpenAI (see the disclosure below); they are separate pieces of code with the same plan.
  - In each pair, `*_find.py` finds the clauses that settle a case, and `*_check.py` checks them without using any code of the finder.
  - `a_first_small.py`, `a_second_small.py`: two separate searches for exceptions to Theorem A on few vertices.
  - `cases.py`: checks that the lists contain exactly the right cases (B) and cover everything that is needed (C).
  - `examples.py`: checks the explicit digraphs of the paper.
  - `run_cases.py`, `manifest.py`, `test_tamper.py`: running the cases, file hashes, tampering tests.
- `receipts/`: log and result tables of one complete run of `./verify_all.sh --full` with the texts, programs and data of this archive, and the versions of the tools. See "Receipts and the manifest" below.
- `MANIFEST.sha256`: SHA-256 hashes of all other files.

## How to Verify

You need `bash`, Python 3 with the package `python-sat`, the SAT solver `cadical`, the proof checker `drat-trim`, and a C compiler. The versions used are in `receipts/tool_versions.txt`.

The answers of `cadical` need not be trusted; those of `drat-trim` have to be (see "What has to be trusted" below). The recorded run used the source file `drat-trim.c` of commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` of https://github.com/marijnheule/drat-trim (SHA-256 of the file: `d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee`), compiled with

```bash
cc -O2 -o drat-trim drat-trim.c
```

```bash
# 1. File hashes only
shasum -a 256 -c MANIFEST.sha256

# 2. Quick check, about 4 minutes. It runs a sample of the cases, so it does NOT verify Theorems B and C.
./verify_all.sh --quick

# 3. Full verification of all cases, by both pairs of programs. See receipts/ for the running time.
./verify_all.sh --full

# 4. Rebuild the PDF (tectonic 0.17.0)
(cd paper && TZ=UTC SOURCE_DATE_EPOCH=1798243200 tectonic -X compile --reruns 2 linkages.tex)
```

Optional settings: `PYTHON=/path/to/python`, `JOBS=4` (parallel cases, default 2), `RESULTS=/some/folder` (keeps the result tables). The script writes nothing into this folder, unless `RESULTS` points into it. It works in a temporary folder and removes that at the end. The script stops with a non-zero exit code at the first stage that fails. Inside stage 7 a failed case does not stop the others: the current list of cases is finished first, the failures are printed, and then the script stops.

The check of the file hashes requires exactly the files that `MANIFEST.sha256` lists, with the listed hashes. It does not look at file permissions and times, and it cannot notice that a file and the manifest were changed together. For that, compare the SHA-256 of `MANIFEST.sha256` itself with a value from another source. A folder `.git` is refused too, because its content would not be checked. In a git clone, first make a clean copy, for example with `git archive HEAD | tar -x -C /some/new/folder`.

### What happens in one case

The finder looks for a finite structure that a counterexample would produce. It adds violated conditions one after another, until a SAT solver reports a contradiction. The checker does not trust the finder. Three of the four checkers build the basic clauses again and test that every added clause is an instance of a condition in the paper. The fourth, `c_second_check.py`, receives all clauses. It tests that each one is in the set of allowed basic clauses, which it computes itself, or is an instance of one of the other conditions, and it uses only the clauses that it has received.

The checker then lets `cadical` write a proof of unsatisfiability, and accepts the case only if `drat-trim`, called with the tested clauses and this proof, verifies the contradiction. `cadical` is not trusted, so the two tools do not share a file:

1. The tested clauses stay in the memory of the checker. `cadical` gets a copy in a new folder.
2. After `cadical` has ended, the checker writes the clauses from memory to a new file in another new folder. `cadical` was not told its name. `drat-trim` reads this file and a copy of the proof.
3. The case is refused if `cadical` has changed its own input file, if the proof is missing or empty, or if `drat-trim` does not end with exit code 0 and exactly one status line, `s VERIFIED`. Contradictory or repeated status lines are refused.
4. A formula with an empty clause is refused before any tool is started. (`drat-trim` would call it trivial and print `s VERIFIED` without looking at the proof. No condition of the paper gives an empty clause.) If a formula is contradictory by unit propagation alone, it is treated like every other formula: `cadical` must write a non-empty proof file, and `drat-trim` finds the contradiction in the clauses. It then needs no step of the proof, so even a file with only a comment is accepted.

**What this establishes.** An accepted case means that the tested clauses are contradictory. This is all that the paper needs from this step. It does not mean that every step of the proof file is valid. `drat-trim` works backwards from the contradiction. In this mode it may ignore invalid steps that are not used, and it may not notice that the final empty clause is missing. `test_tamper.py` contains examples: a proof with an invalid unused step is accepted, and the same proof is refused if one of the needed clauses is removed from the formula.

`c_second_check.py` also requires the exact header `p cnf VARIABLES CLAUSES` with the right numbers and nothing else in this line. It passes on the clauses that it has decoded, not the file. `a_second_small.py` calls the two tools in the same way.

The added clauses and the solver proofs are not stored, because they are large. The finders produce the clauses again. Random choices in them use a fixed seed, and in all runs that we compared they gave the same clauses for each case; other versions of the tools may give other clauses, which are checked in the same way. The result tables contain a hash of them for each case, computed by the checker from the data that it has read.

The list `cases_C_second.txt` is recomputed in full mode and compared with the stored file. The list `cases_C_first.txt` can be recomputed with `python3 verifiers/c_first_find.py --tree`, which takes about 70 minutes; the script does not do this. The proof does not depend on how the lists were found, only on the check that they cover everything.

### Receipts and the manifest

A run cannot contain its own log. So the files are treated as follows.

1. All texts, programs and data were finished first. A manifest was written for this tree, which had no folder `receipts/`.
2. The full mode was run once on this tree. The log therefore says `RECEIPTS none in this copy`, and it counts only the files that existed then.
3. The log, the four result tables and the tool versions were put into `receipts/`, and the manifest was written again. No other file was changed after the start of the run.

You can check this. Step 2 of the script prints two values, and the log of the recorded run contains them as well:

- `PROGRAMS` is the SHA-256 of the manifest lines of `data/`, `verifiers/` and `verify_all.sh`.
- `TREE` is the SHA-256 of all manifest lines except those of `receipts/`.

Both values are the same in the log and in this archive.

```bash
grep -E '  (data/|verifiers/|verify_all.sh)' MANIFEST.sha256 | shasum -a 256   # PROGRAMS
grep -v '  receipts/' MANIFEST.sha256 | shasum -a 256                          # TREE
grep -E '^(PROGRAMS|TREE) ' receipts/verify_all.full.log
```

The script makes this comparison whenever the folder `receipts/` is present. It stops

- if one of the following lines of the log is missing, repeated or not of the exact form from its first to its last character: the two values, the four lines with the number of verified cases, the four lines with the SHA-256 of a result table, and the last line;
- if `PROGRAMS` is different;
- if a result table does not have the SHA-256 that the log gives;
- if the numbers of cases in these lines, in the result tables and in the lists in `data/` are not the same.

If only `TREE` is different, it says so and continues. The other lines of the log are not tested. The receipts are a record, not a proof. Somebody who changes the log, the tables and the manifest together can make them agree. Only a run of your own computes the cases again.

### What is guarded against

- `verify_all.sh` compares all files with the manifest, and it tests the lists of cases by their content as well. The list for B must consist of exactly the 21 cases. A list for C must have the stated number of cases, in normal form, sorted and without duplicates, and it must cover everything that is needed. (This is a test of coverage. Another list with these properties would pass it. It would serve the proof equally well, if all its cases are verified.) The results must then contain each case of the list exactly once.
- No program uses the `assert` statement, so `python -O` does not switch off a check. `test_tamper.py` gives this option to the Python programs that it starts directly. It is not passed on: the finders and checkers that `run_cases.py` starts, and the programs that `verify_all.sh` starts, run without it. If the environment variable `PYTHONOPTIMIZE=2` is set for the complete script, all of them run optimized, except in two tests of the script that set the variable to the empty value.
- The file check also refuses symbolic links, empty folders, `.git`, and every folder or file that cannot be read.
- Each line of a result table must have the complete form that belongs to its program. This is a test of consistency (`run_cases.py --audit`). It computes nothing again, so it does not show that the numbers in a table are true.
- `test_tamper.py` makes 504 tests with the listed faults in files, lists, certificates, result tables, receipts and tools. For the tool faults, `cadical` or `drat-trim` is replaced by a small shell script, which for example claims a success that did not happen; this is tested on single functions, on single cases, and on `verify_all.sh`. The tests of the receipts use a made-up log and made-up tables. In the five tests of `verify_all.sh` with faulty tools, some programs of the copy are replaced by stubs that only print a line, so that the script reaches the faulty tool quickly: the test program itself and `a_first_small.py`, and in three of the five also `a_second_small.py`. All tests must behave as required. They do not show that every other fault would be found.
- The checkers require that every clause is admissible and that the contradiction is verified. **They accept redundant clauses, and they accept that clauses are left out if the remaining ones are still contradictory.** This is correct, because a contradiction in some of the conditions is enough (Section 5.1 of the paper). The tests contain examples of it as positive controls.

### What has to be trusted

For Theorem A: the proof in the paper.

For Theorems B and C:

- the hand arguments in Sections 3 and 4 of the paper;
- that at least one of the two checkers translates the definitions correctly into clauses;
- for C, the coverage check of the lists of cases (`cases.py`), which is a necessary part of the proof;
- the runner (`run_cases.py`), which calls the checker for every case and counts the results;
- `drat-trim`, the Python interpreter, the C compiler and the machine;
- that no program on the machine attacks the check while it runs. `cadical` and the finders run with the rights of the user. Their *answers* need not be trusted. The checker tests each clause. It requires that `cadical` leaves its input file unchanged and writes a nonempty proof file, and that `drat-trim` verifies the contradiction for the formula that the checker itself has written. Backward checking may ignore unused invalid steps, and the formula alone may already yield a contradiction by unit propagation. But a hostile program with full rights could change the checker, `drat-trim` or their files, and nothing here protects against that.

## AI-Assisted Research & Verification Disclosure

This work was conducted by Anders Houlberg (Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research workflow powered by commercial frontier language models from Google, OpenAI, and Anthropic, covering literature analysis, the search for the proofs, program code, writing, and adversarial review. Different parts have been checked in different ways; for each review we name the company whose systems were used:

- **Hand proofs, reviewed by independent AI audits:** Theorem A, Proposition 1.3, and the reductions of Theorems B and C to finitely many cases. The proofs of the three theorems were first reviewed step by step by three separate AI audits, one for each theorem, that had not taken part in writing them. After the proofs had been rewritten for the paper, a further AI audit read a preceding version of the whole text line by line, including Proposition 1.3 and a shortened step in Case 1.1 of Section 2.6, which the earlier audits had not seen. It found no gap in the proofs. (The `MANIFEST.sha256` of that version has the SHA-256 `fd02133851edabd71fe950d17b3eea02e5333dbfafb4bf2f9242989a00075927`.) The wording repairs that it asked for in Lemmas 3.4 and 4.4, the correction of a statement about the literature, the more detailed proofs of Claim 2.8 and of Step 5 of Lemma 2.2, the table of cases, the worked example, and some explanations and changes of names were made after that audit. These four audits were made inside the lab by AI systems from Anthropic.
- **Two reviews by AI systems from another company:** an AI system from OpenAI then reviewed the next version, text and programs. (The `MANIFEST.sha256` of that version has the SHA-256 `0550f9acff18bc12b8df3a172f0468545325c1bf35cf5b6b43af9dee81865283`.) It found no error in Theorems A, B and C. It found that Definition 4.5 was incomplete: it did not say that the three paths have disjoint sets of inner vertices, as the reduction provides and the programs assume. It found weaknesses in the verification programs: a faulty solver could have changed the formula that `drat-trim` read, a malformed file could have been read differently by two programs, and an unreadable folder was not reported. It also found that the effect of the tampering tests was overstated. All this was repaired. A second review by an AI system from OpenAI then read the repaired version, which preceded the present one, text and programs. (The `MANIFEST.sha256` of that version has the SHA-256 `2caca967d70a783b1720eec558dc8ae0febfcb9c2b48818dc599a3e3a09b4769`.) It found no gap in the proofs, one overstated sentence about the checking of solver proofs, and three smaller points (links inside the PDF, the description of a test program, and the test of the recorded log), which are repaired in the present version. Since the first of these two reviews the case lists have not been changed, and in the search programs only comments have been changed. After each of the two reviews all cases were run again. The repairs themselves were made with AI systems from Anthropic.
- **Checked by solver proofs and separate programs:** the finite cases of Theorems B and C. For each case the proof written by the SAT solver was accepted by a separate proof checker, and each theorem was treated by two separately written pairs of programs.
- **Not done:** there is no formalisation in Lean or another proof assistant of any part, and the work has not been through journal peer review.

The final review of the frozen version is done with AI systems from OpenAI and Google. This text was written before that review, so it does not report the outcome.

The human author takes full responsibility for the release.
