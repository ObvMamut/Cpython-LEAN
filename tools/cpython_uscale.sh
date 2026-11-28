#!/bin/sh
# tools/cpython_uscale.sh: the pinned CPython with _Py_dg_dtoa routed to
# c/uscale.c.
#
#   tools/cpython_uscale.sh [build]         set up build/cpython-uscale, build
#   tools/cpython_uscale.sh test [ARGS]     build, then the float test subset
#   tools/cpython_uscale.sh fulltest [ARGS] build, then the whole test suite
#
# build/cpython-uscale is a local git clone of build/cpython (the baseline the
# harness pins), at the same commit. The script copies the four files below
# from c/ into its Python/ (less PR 4's parsing, tools/strip_parse.py, in
# every mode but pr4), applies the router patches, configures it plainly
# once (./configure, as harness/Makefile does for the baseline), runs make,
# then "make smelly", the check CPython's CI runs on exported symbols.
# Running it again copies only files that changed and keeps the build, so
# make recompiles only what changed. ARGS go to "python -m test".
#
# USCALE_MODES picks the modes routed to the new code:
#   0    (the default) mode 0 only: tools/dtoa_router.patch, PR 1
#   023  modes 0, 2 and 3: tools/dtoa_router.patch, then
#        tools/dtoa_router_modes23.patch, PR 2
#   pr3  as 023, then tools/dtoa_pr3.patch, which removes Gay's digit
#        generation from dtoa.c: PR 3
#   pr4  as pr3, then tools/dtoa_strtod.patch, which parses 16 to 19 digits
#        with uscale in _Py_dg_strtod: PR 4's draft (D-39)
# Switching re-applies the patches; make then rebuilds dtoa.o and relinks.
#
# USCALE_SRC=DIR takes the four files from DIR instead of c/, to try a
# candidate core without touching c/.
#
# USCALE_DST=DIR builds in DIR instead of build/cpython-uscale, so that two
# configurations can be kept side by side (tools/pr1.sh uses
# build/cpython-pr1). USCALE_CONFIGURE="ARGS" passes ARGS to ./configure on
# the first build of a tree, for example --disable-gil.
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
BASE=$ROOT/build/cpython
DST=${USCALE_DST:-$ROOT/build/cpython-uscale}
# git -C and GIT_INDEX_FILE below need an absolute path.
case $DST in
/*) ;;
*)  DST=$PWD/$DST ;;
esac
case ${USCALE_MODES:-0} in
0)   PATCHES="$ROOT/tools/dtoa_router.patch" ;;
023) PATCHES="$ROOT/tools/dtoa_router.patch
              $ROOT/tools/dtoa_router_modes23.patch" ;;
pr3) PATCHES="$ROOT/tools/dtoa_router.patch
              $ROOT/tools/dtoa_router_modes23.patch
              $ROOT/tools/dtoa_pr3.patch" ;;
pr4) PATCHES="$ROOT/tools/dtoa_router.patch
              $ROOT/tools/dtoa_router_modes23.patch
              $ROOT/tools/dtoa_pr3.patch
              $ROOT/tools/dtoa_strtod.patch" ;;
*)   echo "cpython_uscale: USCALE_MODES must be 0, 023, pr3 or pr4" >&2; exit 2 ;;
esac
SRC=${USCALE_SRC:-$ROOT/c}
# PRs 1 to 3 do not carry PR 4's parsing (D-39), so neither do their trees.
if [ "${USCALE_MODES:-0}" != pr4 ]; then
    python3 "$ROOT/tools/strip_parse.py" "$ROOT/build/strip/${DST##*/}" "$SRC"
    SRC=$ROOT/build/strip/${DST##*/}
fi
FILES="uscale.c uscale.h uscale_mul.h uscale_pow10.h"
COMMIT=$(sed -n 's/^CPYTHON_COMMIT[[:space:]]*:=[[:space:]]*//p' \
         "$ROOT/harness/Makefile")
JOBS=$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN)

# The tests that exercise float formatting most (docs/TESTING.md, "CPython
# suite"), and their neighbours. test_str is the old test_unicode, which no
# longer exists at the baseline.
SUBSET="test_float test_strtod test_format test_fstring test_complex
        test_json test_statistics test_math test_types test_str
        test_tokenize test_pickle test_marshal test_decimal test_builtin"

die() {
    echo "cpython_uscale: $*" >&2
    exit 1
}

tree_diff() {
    git -C "$DST" diff --no-color --no-ext-diff --src-prefix=a/ \
        --dst-prefix=b/ >"$DST/.git/uscale-tree.diff" || return 1
    grep -v '^index ' "$DST/.git/uscale-tree.diff" || true
}

# The diff the patches make, applied in order to the baseline in a scratch
# index, so the work tree is not touched. Two patches may change the same
# file, so this is not their concatenation.
patch_diff() {
    idx=$DST/.git/uscale-index
    rm -f "$idx"
    GIT_INDEX_FILE=$idx git -C "$DST" read-tree "$COMMIT" || return 1
    for p in $PATCHES; do
        GIT_INDEX_FILE=$idx git -C "$DST" apply --cached "$p" || return 1
    done
    GIT_INDEX_FILE=$idx git -C "$DST" diff --cached --no-color --no-ext-diff \
        --src-prefix=a/ --dst-prefix=b/ >"$idx.diff" || return 1
    rm -f "$idx"
    grep -v '^index ' "$idx.diff"
}

setup() {
    test -n "$COMMIT" || die "no CPYTHON_COMMIT in harness/Makefile"
    test -d "$BASE/.git" ||
        die "no baseline in build/cpython: run 'make -C harness cpython'"
    if [ ! -d "$DST/.git" ]; then
        echo "cpython_uscale: cloning build/cpython into $DST"
        git clone -q --no-checkout "$BASE" "$DST"
        git -C "$DST" -c advice.detachedHead=false checkout -q "$COMMIT"
    fi
    test "$(git -C "$DST" rev-parse HEAD)" = "$COMMIT" ||
        die "$DST is not at $COMMIT"

    for f in $FILES; do
        test -f "$SRC/$f" || die "missing $SRC/$f"
        if ! cmp -s "$SRC/$f" "$DST/Python/$f"; then
            cp "$SRC/$f" "$DST/Python/$f"
            echo "cpython_uscale: copied $f from $SRC"
        fi
    done

    # The tracked files must differ from the baseline by exactly the
    # patches. If they differ in any other way (an older version of a patch,
    # the other USCALE_MODES, a stray edit), restore them to the baseline and
    # apply the patches again. index lines are left out, since their
    # abbreviation length may vary.
    # Both diffs go through variables so that a failing git stops the script
    # (a failure inside [ "$(...)" ] would not).
    want=$(patch_diff) || die "the patches do not apply to $COMMIT"
    have=$(tree_diff) || die "git diff failed in $DST"
    if [ "$have" != "$want" ]; then
        changed=$(git -C "$DST" diff --name-only)
        if [ -n "$changed" ]; then
            echo "cpython_uscale: restoring" $changed
            # shellcheck disable=SC2086
            git -C "$DST" checkout -q "$COMMIT" -- $changed
        fi
        for p in $PATCHES; do
            git -C "$DST" apply "$p"
            echo "cpython_uscale: applied tools/$(basename "$p")"
        done
        have=$(tree_diff) || die "git diff failed in $DST"
        test "$have" = "$want" ||
            die "$DST differs from the baseline plus the patches"
    fi
    echo "cpython_uscale: modes ${USCALE_MODES:-0} routed to uscale.c"
}

build() {
    setup
    start=$(date +%s)
    if [ ! -f "$DST/Makefile" ]; then
        echo "cpython_uscale: ./configure ${USCALE_CONFIGURE:-}"
        # shellcheck disable=SC2086
        (cd "$DST" && ./configure -q ${USCALE_CONFIGURE:-})
    fi
    log=$DST/build-uscale.log
    echo "cpython_uscale: make -j$JOBS, log in $log"
    if ! make -C "$DST" -j"$JOBS" >"$log" 2>&1; then
        tail -n 40 "$log"
        die "make failed"
    fi
    # Warnings in the new code, from CPython's own flags.
    if grep -n 'uscale.*warning' "$log"; then
        die "warnings in the uscale files"
    fi
    if ! make -C "$DST" smelly >"$log.smelly" 2>&1; then
        cat "$log.smelly"
        die "make smelly failed"
    fi
    grep -E '^(OK|Found)' "$log.smelly"
    echo "cpython_uscale: built in $(( $(date +%s) - start )) s"
    "$DST/python" -c 'import sys; print("float_repr_style:",
        sys.float_repr_style, "| repr:", 0.1, 1e23, 2.0**-1074, -0.0,
        1125899906842624.25)'
}

run_tests() {
    start=$(date +%s)
    status=0
    (cd "$DST" && ./python -m test -j0 "$@") || status=$?
    echo "cpython_uscale: python -m test took $(( $(date +%s) - start )) s," \
         "exit status $status"
    return $status
}

cmd=${1:-build}
[ $# -gt 0 ] && shift
case $cmd in
build)
    build
    ;;
test)
    build
    # shellcheck disable=SC2086
    run_tests $SUBSET "$@"
    ;;
fulltest)
    build
    run_tests "$@"
    ;;
*)
    echo "usage: tools/cpython_uscale.sh" \
         "[build | test [ARGS] | fulltest [ARGS]]" >&2
    exit 2
    ;;
esac
