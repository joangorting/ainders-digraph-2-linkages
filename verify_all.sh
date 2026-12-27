#!/usr/bin/env bash
# Verification of the release.   usage: ./verify_all.sh [--quick | --full]
#   --quick  about 4 minutes: files, case lists, examples, small orders, a sample of the cases, tampering tests
#   --full   one to two hours: the same with ALL cases of Theorems B and C, by both programs
# Environment: PYTHON (default python3, needs python-sat), JOBS (default 2), RESULTS (directory for result files).
# The script writes nothing into the release folder (unless RESULTS points into it).  It stops at the first stage that
# fails; in stage 7 the current list of cases is finished first.
set -eu -o pipefail
MODE=${1:---quick}
case "$MODE" in --quick) M=quick ;; --full) M=full ;; *) echo "usage: $0 [--quick | --full]"; exit 2 ;; esac
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
PY=${PYTHON:-python3}
JOBS=${JOBS:-2}
V="$ROOT/verifiers"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONPATH || true
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
step() { echo; echo "== $*"; }

step "1. Tools"
for t in cadical drat-trim "${CC:-cc}"; do command -v "$t" >/dev/null || { echo "missing tool: $t"; exit 1; }; done
"$PY" -c 'import sys, pysat; print("python", sys.version.split()[0], " python-sat", pysat.__version__)'
VERSION=$(cadical --version)
echo "cadical $VERSION"
"$PY" -c 'import hashlib, shutil
for t in ("cadical", "drat-trim"): print("sha256 of the program", t, hashlib.sha256(open(shutil.which(t), "rb").read()).hexdigest())'

step "2. Files: MANIFEST.sha256 and receipts"
"$PY" "$V/manifest.py" "$ROOT" --receipts
if [ -d "$ROOT/receipts" ]; then
  echo "result tables of the recorded full run (read only, nothing is recomputed here):"
  for w in B_first B_second C_first C_second; do "$PY" "$V/run_cases.py" --audit "$ROOT" $w full "$ROOT/receipts/$w.full.tsv"; done
fi

step "3. Case lists"
"$PY" "$V/cases.py" "$ROOT"

step "4. Explicit digraphs"
"$PY" "$V/examples.py" "$ROOT"

step "5. Theorem A, small orders (supporting test; the theorem is proved by hand)"
if [ $M = full ]; then N1="5 6 7 8 9"; N2="5 6 7 8 9 10 11"; else N1="5 6 7 8"; N2="5 6 7 8 9 10"; fi
for n in $N1; do "$PY" "$V/a_first_small.py" "$n"; done
for n in $N2; do "$PY" "$V/a_second_small.py" "$n" "$WORK"; done

step "6. Tampering tests"
"$PY" "$V/test_tamper.py" "$ROOT"

step "7. Finite cases of Theorems B and C ($M)"
for w in B_first B_second C_second C_first; do
  "$PY" "$V/run_cases.py" "$ROOT" $w $M "$WORK" "$JOBS"
done
if [ $M = full ]; then
  "${CC:-cc}" -O2 -shared -fPIC -o "$WORK/tree.so" "$V/c_second_oracle.c"
  "$PY" "$V/c_second_find.py" "$WORK/tree.so" --tree > "$WORK/tree.txt"
  cmp "$WORK/tree.txt" "$ROOT/data/cases_C_second.txt"
  echo "second list of Theorem C recomputed from its 110 root cases: identical"
fi
for w in B_first B_second C_first C_second; do
  "$PY" "$V/run_cases.py" --audit "$ROOT" $w $M "$WORK/$w.results"
  if [ -n "${RESULTS:-}" ]; then mkdir -p "$RESULTS"; cp "$WORK/$w.results" "$RESULTS/$w.$M.tsv"; fi
done

echo
if [ $M = full ]; then
  echo "FULL VERIFICATION PASSED: all 21 + 21 cases of Theorem B and all 1278 + 539 cases of Theorem C."
else
  echo "QUICK CHECK PASSED. Only a sample of the cases was run (B: 5 of 21, C: 25 of 1278 and 11 of 539)."
  echo "This is not a verification of Theorems B and C. Use --full for that."
fi
