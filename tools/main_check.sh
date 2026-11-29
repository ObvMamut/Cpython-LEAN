#!/bin/sh
# tools/main_check.sh: whether the results measured on the pinned baseline
# carry over to CPython's main (or to REV), and whether PRs 1 to 4 build and
# pass the whole test suite there. Run it before opening each PR.
#
#   tools/main_check.sh [REV [N]]   REV: a branch or tag of python/cpython,
#                                   default main; N: the last PR to build,
#                                   1 to 4, default 4
#
# It clones python/cpython at REV, depth 1, into build/main/src, then:
#
# 1. Compares Python/dtoa.c and Include/internal/pycore_dtoa.h with the
#    pinned baseline's (build/cpython). If both are byte-identical, Gay's
#    code and the code the PRs change are the same at REV, so every
#    differential result measured on the pinned baseline holds at REV too.
#    If not, it says so and goes on: the harness's oracle is the pinned
#    build, so its suites must then be rerun against REV.
# 2. For each k from 1 to N, a copy of build/main/src in build/main/prK gets
#    PRs 1 to k as they would be sent: build/pr1/pr1.patch and
#    build/pr2/pr2.patch (written first by tools/pr1.sh and tools/pr2.sh),
#    tools/dtoa_pr3.patch, then tools/dtoa_strtod.patch with c/uscale.c and
#    c/uscale.h, PR 4's other two files. Each tree is configured plainly,
#    built with no warning in the uscale files, checked with make smelly,
#    and runs the whole test suite (python -m test -j6).
#
# Network: one shallow clone from github.com per run. Each tree takes about
# four minutes on 20 cores.
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
REV=${1:-main}
N=${2:-4}
JOBS=${JOBS:-$(nproc)}
OUT=$ROOT/build/main
PIN=$ROOT/build/cpython

die() {
    echo "main_check: $*" >&2
    exit 1
}

case $N in
1|2|3|4) ;;
*) die "N must be 1, 2, 3 or 4, not $N" ;;
esac
test -d "$PIN/.git" ||
    die "no baseline in build/cpython: run 'make -C harness cpython'"

mkdir -p "$OUT"
rm -rf "$OUT/src"
git clone -q --depth 1 --branch "$REV" https://github.com/python/cpython \
    "$OUT/src"
echo "main_check: $REV is $(git -C "$OUT/src" log -1 --format='%h, %cd' \
    --date=short); the pin is $(git -C "$PIN" log -1 --format='%h, %cd' \
    --date=short)"

same=yes
for f in Python/dtoa.c Include/internal/pycore_dtoa.h; do
    if cmp -s "$OUT/src/$f" "$PIN/$f"; then
        echo "main_check: $f is byte-identical to the pin's"
    else
        echo "main_check: $f DIFFERS from the pin's"
        same=no
    fi
done
if [ $same = yes ]; then
    echo "main_check: the pinned baseline's differential results hold at $REV"
else
    echo "main_check: rerun the differential suites against $REV"
fi

"$ROOT/tools/pr1.sh" patch >/dev/null
"$ROOT/tools/pr2.sh" patch >/dev/null

k=1
while [ $k -le "$N" ]; do
    dst=$OUT/pr$k
    rm -rf "$dst"
    cp -a "$OUT/src" "$dst"
    case $k in
    1) set -- "$ROOT/build/pr1/pr1.patch" ;;
    2) set -- "$ROOT/build/pr1/pr1.patch" "$ROOT/build/pr2/pr2.patch" ;;
    3) set -- "$ROOT/build/pr1/pr1.patch" "$ROOT/build/pr2/pr2.patch" \
              "$ROOT/tools/dtoa_pr3.patch" ;;
    4) set -- "$ROOT/build/pr1/pr1.patch" "$ROOT/build/pr2/pr2.patch" \
              "$ROOT/tools/dtoa_pr3.patch" "$ROOT/tools/dtoa_strtod.patch" ;;
    esac
    for p in "$@"; do
        git -C "$dst" apply "$p" ||
            die "PR $k: $(basename "$p") does not apply to $REV"
    done
    if [ $k = 4 ]; then
        cp "$ROOT/c/uscale.c" "$ROOT/c/uscale.h" "$dst/Python/"
    fi
    echo "main_check: PR $k: PRs 1 to $k apply; building in $dst"
    (cd "$dst" && ./configure -q >configure.log 2>&1) ||
        die "PR $k: configure failed, see $dst/configure.log"
    make -C "$dst" -j"$JOBS" >"$dst/build.log" 2>&1 ||
        { tail -n 20 "$dst/build.log"; die "PR $k: make failed"; }
    if grep -n 'uscale.*warning' "$dst/build.log"; then
        die "PR $k: warnings in the uscale files"
    fi
    make -C "$dst" smelly >"$dst/smelly.log" 2>&1 ||
        { cat "$dst/smelly.log"; die "PR $k: make smelly failed"; }
    if "$dst/python" -m test -j6 >"$dst/test.log" 2>&1; then
        echo "main_check: PR $k: $(grep -E '^Total tests:' "$dst/test.log")," \
            "$(grep -E '^Result:' "$dst/test.log")"
    else
        tail -n 30 "$dst/test.log"
        die "PR $k: the test suite failed, see $dst/test.log"
    fi
    k=$((k + 1))
done
echo "main_check: OK, PRs 1 to $N build and pass the test suite on $REV"
