#!/bin/sh
# tools/cross_check.sh: the C core on other targets (docs/TESTING.md,
# "Other platforms").
#
#   tools/cross_check.sh          build everything, then run and compare
#   tools/cross_check.sh run      run and compare what is already built
#
# tests/lean_twin_check.c and tests/mul_test.c are built statically, with
# the multiply each toolchain selects and with -DUSCALE_PORTABLE_MUL, for:
#
#   i386           32-bit LE  gcc of the i386/debian image, run natively
#   armhf          32-bit LE  Debian's cross gcc, run under qemu-arm
#   powerpc        32-bit BE  Debian's cross gcc, qemu-ppc
#   aarch64        64-bit LE  Debian's cross gcc, qemu-aarch64
#   s390x          64-bit BE  Debian's cross gcc, qemu-s390x
#   ppc64          64-bit BE  Debian's cross gcc, qemu-ppc64
#   aarch64-clang  64-bit LE  Lean's clang, Debian's arm64 libc, qemu-aarch64
#                             (Lean's clang has no s390x or ppc backend)
#
# The compilers run in throwaway debian:bookworm containers (docker run
# --rm, no privileges, the script calling itself inside); the binaries run
# on the host. Each "lean_twin_check --gen" output must equal the host's
# (x86_64, gcc, unsigned __int128) byte for byte, and mul_test must find no
# mismatch. Everything goes to build/portability/. Test code: no Lean twin.
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
OUT=$ROOT/build/portability
FLAGS="-std=c11 -Wall -Wextra -pedantic -Werror -O2 -g -Ic -Iharness"
CROSS="armhf:arm-linux-gnueabihf powerpc:powerpc-linux-gnu
       aarch64:aarch64-linux-gnu s390x:s390x-linux-gnu
       ppc64:powerpc64-linux-gnu"
CROSS_PKGS="gcc-arm-linux-gnueabihf libc6-dev-armhf-cross
            gcc-powerpc-linux-gnu libc6-dev-powerpc-cross
            gcc-aarch64-linux-gnu libc6-dev-arm64-cross
            gcc-s390x-linux-gnu libc6-dev-s390x-cross
            gcc-powerpc64-linux-gnu libc6-dev-ppc64-cross"
TARGETS="i386: armhf:qemu-arm powerpc:qemu-ppc aarch64:qemu-aarch64
         s390x:qemu-s390x ppc64:qemu-ppc64 aarch64-clang:qemu-aarch64"

# build_one NAME CC [CC ARGS]: the four binaries into $OUT/NAME.
build_one() {
    d=$OUT/$1
    shift
    mkdir -p "$d"
    "$@" --version | head -n 1 > "$d/cc.txt"
    for v in "" _portable; do
        def=
        [ -z "$v" ] || def=-DUSCALE_PORTABLE_MUL
        # shellcheck disable=SC2086
        "$@" $FLAGS $def -o "$d/ltc$v" tests/lean_twin_check.c \
            harness/inputs.c -lm
        # shellcheck disable=SC2086
        "$@" $FLAGS $def -o "$d/mul_test$v" tests/mul_test.c \
            harness/inputs.c -lm
    done
}

apt_install() {
    apt-get update -qq >/dev/null
    DEBIAN_FRONTEND=noninteractive apt-get install -qq -y \
        --no-install-recommends "$@" >/dev/null
}

docker_run() {  # PLATFORM IMAGE SUBCOMMAND [docker args]
    p=$1 img=$2 sub=$3
    shift 3
    docker run --rm --platform "$p" -v "$ROOT:/src" -w /src "$@" "$img" \
        sh tools/cross_check.sh "$sub" "$(id -u):$(id -g)"
}

# compare NAME RUNNER: every --gen run and mul_test, as report lines.
compare() {
    d=$OUT/$1 run=$2
    for v in "" _portable; do
        for a in "default:" "400k:--count 400000 --seed 7" \
                 "4m:--count 4000000 --seed 11"; do
            l=${a%%:*} ref=$OUT/host/ref.${a%%:*}.txt
            out=$d/ltc$v.$l.txt
            # shellcheck disable=SC2086
            $run "$d/ltc$v" --gen ${a#*:} > "$out"
            if cmp -s "$out" "$ref"; then
                res=identical
                rm "$out"
            else
                res="$(paste "$ref" "$out" |
                       awk -F '\t' '$1 != $2 { n++ } END { print n + 0 }')"
                res="$res DIFFERING LINES, kept in $out"
            fi
            path=${v#_}
            printf '%-12s %-9s %-8s %8s lines  %s\n' "$1" \
                "${path:-default}" "$l" "$(wc -l < "$ref")" "$res"
        done
        $run "$d/mul_test$v" > "$d/mul_test$v.txt" || echo "$1: mul_test FAILED"
        sed "s/^/$1: /" "$d/mul_test$v.txt"
    done
}

case ${1:-all} in
_build-cross)       # inside debian:bookworm (amd64)
    trap 'chown -R "$2" "$OUT"' EXIT
    # shellcheck disable=SC2086
    apt_install $CROSS_PKGS
    for t in $CROSS; do
        build_one "${t%%:*}" "${t#*:}-gcc" -static
    done
    # Lean's clang keeps its builtin headers in include/clang, and ships
    # compiler-rt for x86_64 only: libgcc instead.
    build_one aarch64-clang /lean/bin/clang --target=aarch64-linux-gnu \
        -isystem /lean/include/clang --rtlib=libgcc --unwindlib=libgcc \
        -fuse-ld=lld -static
    ;;
_build-i386)        # inside i386/debian:bookworm
    trap 'chown -R "$2" "$OUT"' EXIT
    apt_install gcc libc6-dev
    build_one i386 gcc -static
    ;;
all|run)
    mkdir -p "$OUT/host"
    if [ "${1:-all}" = all ]; then
        (cd "$ROOT" && build_one host gcc)
        lean_tc=$(cd "$ROOT/lean" && "$HOME/.elan/bin/lean" --print-prefix)
        docker_run linux/amd64 debian:bookworm _build-cross \
            -v "$lean_tc:/lean:ro"
        docker_run linux/386 i386/debian:bookworm _build-i386
    fi
    for a in "default:" "400k:--count 400000 --seed 7" \
             "4m:--count 4000000 --seed 11"; do
        # shellcheck disable=SC2086
        "$OUT/host/ltc" --gen ${a#*:} > "$OUT/host/ref.${a%%:*}.txt"
    done
    echo "reference: $(cat "$OUT/host/cc.txt"), x86_64; case kinds:"
    cut -c 1 "$OUT/host/ref.4m.txt" | sort | uniq -c | tr -s ' \n' '  '
    echo
    status=0
    compare host "" > "$OUT/host/report.txt" || status=1
    pids=
    for t in $TARGETS; do
        compare "${t%%:*}" "${t#*:}" > "$OUT/${t%%:*}/report.txt" &
        pids="$pids $!"
    done
    for p in $pids; do
        wait "$p" || status=1
    done
    for t in host $TARGETS; do
        echo "== ${t%%:*}: $(cat "$OUT/${t%%:*}/cc.txt")"
        cat "$OUT/${t%%:*}/report.txt"
    done
    ! grep -q -e DIFFERING -e FAILED "$OUT"/*/report.txt || status=1
    [ $status = 0 ] && echo "cross_check: OK" || echo "cross_check: FAIL"
    exit $status
    ;;
*)
    echo "usage: tools/cross_check.sh [run]" >&2
    exit 2
    ;;
esac
