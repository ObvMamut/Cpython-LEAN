#!/bin/sh
# tools/pr2.sh: PR 2 as it would be sent, on top of PR 1 (docs/PR2_DRAFT.md).
#
#   tools/pr2.sh [patch]     write build/pr2/pr2.patch
#   tools/pr2.sh test        the patch, then check it
#
# patch: tools/pr1.sh patch leaves PR 1's state in build/pr1/tree. PR 2
# replaces PR 1's cut core with c/ less PR 4's parsing (modes 0, 2 and 3;
# tools/strip_parse.py), applies tools/dtoa_router_modes23.patch and adds a
# NEWS entry. build/pr2/pr2.patch is the change from PR 1's state to that.
#
# test: applies pr1.patch and then pr2.patch to a fresh checkout of the
# baseline, and checks that the result is the tree that
# "USCALE_MODES=023 tools/cpython_uscale.sh" builds and tests in
# build/cpython-uscale: the same tracked files and the same four uscale
# files, apart from the two NEWS entries. So the full suite, the
# differential tests and the benchmarks run there cover PR 1 + PR 2 as
# sent, and this script needs no build of its own.
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
BASE=$ROOT/build/cpython
TREE=$ROOT/build/pr1/tree
OUT=$ROOT/build/pr2
BUILT=$ROOT/build/cpython-uscale
COMMIT=$(sed -n 's/^CPYTHON_COMMIT[[:space:]]*:=[[:space:]]*//p' \
         "$ROOT/harness/Makefile")
FILES="uscale.c uscale.h uscale_mul.h uscale_pow10.h"
NEWS=Misc/NEWS.d/next/Core_and_Builtins/2026-11-28-00-00-01.gh-issue-NNNNNN.uscale.rst

die() {
    echo "pr2: $*" >&2
    exit 1
}

make_patch() {
    mkdir -p "$OUT"
    "$ROOT/tools/pr1.sh" patch > "$OUT/pr1.log"
    pr1_tree=$(git -C "$TREE" write-tree)
    python3 "$ROOT/tools/strip_parse.py" "$OUT/core"
    for f in $FILES; do
        cp "$OUT/core/$f" "$TREE/Python/$f"
    done
    git -C "$TREE" apply "$ROOT/tools/dtoa_router_modes23.patch"
    cat > "$TREE/$NEWS" <<'EOF'
Formatting a :class:`float` with ``'e'``, ``'f'``, ``'g'`` or ``'%'``, and
:func:`round` with a :class:`float` argument, are faster: the digits now
come from Russ Cox's uscale algorithm instead of David Gay's dtoa.c. The
output is unchanged.
EOF
    git -C "$TREE" add -A
    git -C "$TREE" diff --cached --no-color --no-ext-diff --stat \
        --src-prefix=a/ --dst-prefix=b/ "$pr1_tree"
    git -C "$TREE" diff --cached --no-color --no-ext-diff \
        --src-prefix=a/ --dst-prefix=b/ "$pr1_tree" > "$OUT/pr2.patch"
    echo "pr2: wrote build/pr2/pr2.patch," \
         "$(git -C "$TREE" diff --cached --numstat "$pr1_tree" |
            awk '{ a += $1; d += $2 } END { print a " added, " d " removed" }')" \
         "lines, on top of build/pr1/pr1.patch"
}

run_test() {
    test -x "$BUILT/python" ||
        die "no build/cpython-uscale: run USCALE_MODES=023 tools/cpython_uscale.sh"
    fresh=$OUT/fresh
    rm -rf "$fresh"
    git clone -q --no-checkout "$BASE" "$fresh"
    git -C "$fresh" -c advice.detachedHead=false checkout -q "$COMMIT"
    git -C "$fresh" apply "$ROOT/build/pr1/pr1.patch" ||
        die "pr1.patch does not apply to a fresh checkout of $COMMIT"
    git -C "$fresh" apply "$OUT/pr2.patch" ||
        die "pr2.patch does not apply on top of pr1.patch"
    echo "pr2: pr1.patch, then pr2.patch, apply to a fresh checkout"
    # The tracked files: the same diff against the baseline, NEWS aside.
    a=$(git -C "$fresh" diff --no-color --no-ext-diff -- . ':!Misc/NEWS.d' |
        grep -v '^index ')
    b=$(git -C "$BUILT" diff --no-color --no-ext-diff | grep -v '^index ')
    [ "$a" = "$b" ] ||
        die "PR 1 + PR 2 differ from build/cpython-uscale's tracked files"
    for f in $FILES; do
        cmp -s "$fresh/Python/$f" "$BUILT/Python/$f" ||
            die "Python/$f differs from build/cpython-uscale's"
    done
    for f in $FILES; do
        cmp -s "$fresh/Python/$f" "$OUT/core/$f" ||
            die "Python/$f is not c/$f less the parsing (tools/strip_parse.py)"
    done
    rm -rf "$fresh"
    echo "pr2: PR 1 + PR 2 are exactly the tree built and tested in" \
         "build/cpython-uscale (modes 0, 2 and 3), NEWS entries aside"
}

cmd=${1:-patch}
[ $# -gt 0 ] && shift
case $cmd in
patch) make_patch ;;
test)  make_patch; run_test ;;
*)     echo "usage: tools/pr2.sh [patch | test]" >&2; exit 2 ;;
esac
