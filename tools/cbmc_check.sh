#!/bin/sh
# tools/cbmc_check.sh: CBMC proves properties of c/uscale.c's leaf functions
# for every input (D-38; docs/TESTING.md, "CBMC").
#
#   tools/cbmc_check.sh            every check
#   tools/cbmc_check.sh mul fields only the named checks
#
# Each check is a function check_NAME in tests/cbmc_check.c, which includes
# c/uscale.c whole, so that its static functions are visible. CBMC explores
# every value of the harness's nondet inputs, so a check that holds holds
# for all of them: it is a proof about the C, as CBMC reads C (LP64, the
# host's types), not a test. The checks and what each proves are listed in
# tests/cbmc_check.c. Every check also proves, on the code it reaches, the
# absence of out-of-bounds accesses, bad pointers, signed overflow, shifts
# out of range and lossy conversions, and that every assert holds.
#
# Before the checks, a control (check_control) must fail: a false claim
# about bit_length64. It shows that the harness's assertions are live,
# which they would not be under -DNDEBUG, for instance.
#
# CBMC is found as $CBMC, else cbmc on PATH, else built from nixpkgs with
# Nix (`nix build nixpkgs#cbmc`, from the public binary cache, no key).
# Written against CBMC 6.11.0. Logs go to build/cbmc/. Test code: no Lean
# twin.
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
OUT=$ROOT/build/cbmc
HARNESS=$ROOT/tests/cbmc_check.c
COMMON="--drop-unused-functions --bounds-check --pointer-check
        --signed-overflow-check --conversion-check --unwinding-assertions"

die() { echo "cbmc_check: $*" >&2; exit 1; }

find_cbmc() {
    if [ -n "${CBMC:-}" ]; then
        echo "$CBMC"
    elif command -v cbmc >/dev/null 2>&1; then
        command -v cbmc
    elif command -v nix >/dev/null 2>&1; then
        p=$(nix build --no-link --print-out-paths nixpkgs#cbmc) ||
            die "nix build nixpkgs#cbmc failed"
        echo "$p/bin/cbmc"
    else
        die "no cbmc: set CBMC, put cbmc on PATH, or install Nix"
    fi
}

# NAME:EXTRA, EXTRA's words joined by commas. --unsigned-overflow-check
# goes where no unsigned wrap is meant. digit_string's loops run at most 10
# and 20 times; --unwind 22 with --unwinding-assertions proves that bound.
CHECKS="mul:--unsigned-overflow-check
        fields:--unsigned-overflow-check
        unpack64:--unsigned-overflow-check
        bit_length64:--unsigned-overflow-check
        floor_div_pow2:
        digit_string:--unwind,22"

# run NAME EXTRA: runs check_NAME, prints the verdict line, returns CBMC's
# status (0: every property holds, 10: one fails).
run() {
    log=$OUT/$1.log
    t0=$(date +%s)
    # shellcheck disable=SC2086
    "$CB" "$HARNESS" -I "$ROOT/c" --function "check_$1" $COMMON \
        $(echo "$2" | tr , ' ') > "$log" 2>&1 && st=0 || st=$?
    t=$(($(date +%s) - t0))
    n=$(sed -n 's/^\*\* \([0-9]*\) of \([0-9]*\) failed.*/\1 \2/p' "$log")
    echo "$1: ${n#* } properties, ${n% *} failed, ${t} s (exit $st)"
    return $st
}

CB=$(find_cbmc)
mkdir -p "$OUT"
echo "cbmc_check: $("$CB" --version), $CB"

if run control "" > "$OUT/control.verdict"; then
    die "the control check passed: the harness's assertions are not live"
fi
grep -q "VERIFICATION FAILED" "$OUT/control.log" ||
    die "the control check did not run: see $OUT/control.log"
echo "control: fails, as it must ($(cut -d: -f2 "$OUT/control.verdict"))"

want=${*:-}
fail=0
for c in $CHECKS; do
    name=${c%%:*}
    if [ -n "$want" ]; then
        case " $want " in *" $name "*) ;; *) continue ;; esac
    fi
    run "$name" "${c#*:}" || fail=1
done
[ $fail = 0 ] || die "a check failed: see build/cbmc/*.log"
echo "cbmc_check: OK, every property holds for every input"
