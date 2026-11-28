#!/bin/sh
# Evaluates the statements of lean/Uscale/Spec.lean on concrete floats against CPython's own
# _Py_dg_dtoa (CLAUDE.md rule 1), end to end:
#   1. tools/spec_cases.py writes the cases (hand-picked floats, then random bit patterns);
#   2. pycheck --batch adds dtoa's raw output (digits, decpt, sign) to each;
#   3. tools/SpecCheck.lean compares that with the reference (lean/Uscale/SpecRef.lean, proven
#      to be the one output each statement allows), and runs the mutation controls.
# Exits nonzero if any step fails, any case differs, or any control never differs.
#
#   tools/spec_check.sh [--random N] [--seed S]     (arguments go to spec_cases.py)
#
# Needs the baseline build (make -C harness cpython) and lake on PATH (elan). The case and dtoa
# files stay in build/spec_check/ for inspection.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
out="$root/build/spec_check"
mkdir -p "$out"

make -s -C "$root/harness"
"$root/build/cpython/python" -I "$root/tools/spec_cases.py" "$@" > "$out/cases.txt"
"$root/build/harness/pycheck" --batch < "$out/cases.txt" > "$out/dtoa.txt"
echo "spec_check: dtoa output in build/spec_check/dtoa.txt"

cd "$root/lean"
# Build the reference (lean/Uscale/SpecRef.lean, which imports Spec.lean) first, so the check
# never runs against a stale .olean.
lake build -q Uscale.SpecRef
start=$(date +%s)
status=0
lake env lean --run ../tools/SpecCheck.lean "$out/dtoa.txt" || status=$?
echo "spec_check: SpecCheck took $(( $(date +%s) - start )) s, exit $status"
exit "$status"
