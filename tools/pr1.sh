#!/bin/sh
# tools/pr1.sh: PR 1 as it would be sent (docs/PR1_DRAFT.md), mode 0 only.
#
#   tools/pr1.sh [patch]       write build/pr1/pr1.patch
#   tools/pr1.sh test [N]      the patch, then build it and run its checks
#
# patch: tools/pr1_core.py cuts the mode 0 core out of c/ into
# build/pr1/Python. A scratch clone of the pinned baseline, build/pr1/tree,
# gets tools/dtoa_router.patch, those four files and a NEWS entry, and the
# whole change against the baseline is written to build/pr1/pr1.patch. The
# patch is generated, so it is never edited by hand: change c/ or the
# router patch and run this again.
#
# test: checks that the patch applies to a fresh checkout of the baseline,
# then builds it in build/cpython-pr1 (tools/cpython_uscale.sh with
# USCALE_SRC and USCALE_DST; its make smelly and warning checks included),
# runs the float test subset, compiles the cut core with strict warnings,
# and compares the Python-level output (tests/py_format_diff.py, N random
# patterns, default 200000) with the baseline's, byte for byte. Modes 2 and
# 3 still run Gay's code in this build, so the whole output must match.
#
# Upstream, the owner regenerates the patch against current CPython main
# and reruns everything there; the NEWS entry's name then comes from
# "blurb add" with the real issue number.
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
BASE=$ROOT/build/cpython
OUT=$ROOT/build/pr1
TREE=$OUT/tree
COMMIT=$(sed -n 's/^CPYTHON_COMMIT[[:space:]]*:=[[:space:]]*//p' \
         "$ROOT/harness/Makefile")
FILES="uscale.c uscale.h uscale_mul.h uscale_pow10.h"
NEWS=Misc/NEWS.d/next/Core_and_Builtins/2026-11-28-00-00-00.gh-issue-NNNNNN.uscale.rst

die() {
    echo "pr1: $*" >&2
    exit 1
}

make_patch() {
    test -d "$BASE/.git" ||
        die "no baseline in build/cpython: run 'make -C harness cpython'"
    python3 "$ROOT/tools/pr1_core.py" "$OUT/Python"
    if [ ! -d "$TREE/.git" ]; then
        git clone -q --no-checkout "$BASE" "$TREE"
    fi
    git -C "$TREE" -c advice.detachedHead=false checkout -q -f "$COMMIT"
    git -C "$TREE" clean -q -fdx
    git -C "$TREE" apply "$ROOT/tools/dtoa_router.patch"
    for f in $FILES; do
        cp "$OUT/Python/$f" "$TREE/Python/$f"
    done
    cat > "$TREE/$NEWS" <<'EOF'
:func:`repr` and :func:`str` of a :class:`float` are faster: the shortest
digits now come from Russ Cox's uscale algorithm instead of David Gay's
dtoa.c. The output is unchanged.
EOF
    git -C "$TREE" add -A
    git -C "$TREE" diff --cached --no-color --no-ext-diff --stat \
        --src-prefix=a/ --dst-prefix=b/
    git -C "$TREE" diff --cached --no-color --no-ext-diff \
        --src-prefix=a/ --dst-prefix=b/ > "$OUT/pr1.patch"
    echo "pr1: wrote build/pr1/pr1.patch," \
         "$(git -C "$TREE" diff --cached --numstat |
            awk '{ s += $1 } END { print s }') added lines," \
         "against CPython $COMMIT"
}

run_test() {
    n=${1:-200000}
    fresh=$OUT/fresh
    rm -rf "$fresh"
    git clone -q --no-checkout "$BASE" "$fresh"
    git -C "$fresh" -c advice.detachedHead=false checkout -q "$COMMIT"
    git -C "$fresh" apply --check "$OUT/pr1.patch" ||
        die "pr1.patch does not apply to a fresh checkout of $COMMIT"
    rm -rf "$fresh"
    echo "pr1: the patch applies to a fresh checkout of the baseline"

    # -O3 -DNDEBUG too: some of GCC's warnings, -Wmaybe-uninitialized
    # among them, only come with the release optimizations (D-30).
    for opt in "" -DUSCALE_PORTABLE_MUL -DNDEBUG "-O3 -DNDEBUG"; do
        # shellcheck disable=SC2086
        gcc -std=c11 -O2 -Wall -Wextra -Wpedantic -Werror -Wconversion \
            -Wsign-conversion -Wshadow -Wmissing-prototypes $opt \
            -I"$OUT/Python" -c "$OUT/Python/uscale.c" -o "$OUT/uscale.o"
    done
    echo "pr1: the cut core compiles cleanly with strict warnings" \
         "(default, portable multiply, NDEBUG, -O3 NDEBUG)"

    USCALE_DST=$ROOT/build/cpython-pr1 USCALE_SRC=$OUT/Python USCALE_MODES=0 \
        "$ROOT/tools/cpython_uscale.sh" test
    for f in $FILES; do
        cmp -s "$OUT/Python/$f" "$ROOT/build/cpython-pr1/Python/$f" ||
            die "build/cpython-pr1/Python/$f is not the cut file"
    done

    "$BASE/python" -I "$ROOT/tests/py_format_diff.py" --count "$n" \
        --seed 20261128 > "$OUT/py-base.txt"
    "$ROOT/build/cpython-pr1/python" -I "$ROOT/tests/py_format_diff.py" \
        --count "$n" --seed 20261128 > "$OUT/py-pr1.txt"
    cmp "$OUT/py-base.txt" "$OUT/py-pr1.txt" ||
        die "Python-level output differs from the baseline"
    echo "pr1: Python-level output identical to the baseline," \
         "$(wc -l < "$OUT/py-pr1.txt") lines"
}

cmd=${1:-patch}
[ $# -gt 0 ] && shift
case $cmd in
patch) make_patch ;;
test)  make_patch; run_test "$@" ;;
*)     echo "usage: tools/pr1.sh [patch | test [N]]" >&2; exit 2 ;;
esac
