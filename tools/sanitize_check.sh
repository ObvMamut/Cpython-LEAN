#!/bin/sh
# tools/sanitize_check.sh: the C core under ASan and UBSan (docs/TESTING.md,
# "Other platforms").
#
#   tools/sanitize_check.sh [DIFFCHECK ARGS]
#       default: --count 2000000 --subnormals 200000
#                --cases build/hard_cases.txt
#
# The host's gcc has no sanitizer runtimes, so the sanitized builds run in a
# throwaway debian:trixie container (gcc 14 and glibc 2.41, as on the host,
# so build/cpython's static libpython links), as the calling user, with the
# repository mounted at its own path. harness/Makefile builds everything,
# with OUT and CFLAGS overridden, into build/sanitize/:
#   asan-ubsan/lean_twin_check  each --gen output must equal, byte for byte,
#                               the plain host build's (plain/)
#   ubsan/diffcheck{,_portable} and asan-ubsan/diffcheck{,_portable}: no
#                               mismatch against _Py_dg_dtoa
#   ubsan/parsecheck and asan-ubsan/parsecheck, --count 1000000
#                               --subnormals 100000: no mismatch against
#                               _Py_dg_strtod (D-39)
# -fno-sanitize-recover=all makes any report fatal. The checks run without
# LeakSanitizer: it starts and stops a whole interpreter, which keeps memory
# at exit by design. Test code: no Lean twin.
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
S=$ROOT/build/sanitize
SAN="-O1 -g -std=c11 -Wall -Wextra -fno-omit-frame-pointer"
SAN="$SAN -fno-sanitize-recover=all"
ARGSETS="default: 400k:--count_400000_--seed_7 4m:--count_4000000_--seed_11
         20m:--count_20000000_--seed_13"

gen_sha() {  # BINARY LABEL:ARGS -> sha256 of its --gen output, exit status
    a=$(echo "${2#*:}" | tr _ ' ')
    # shellcheck disable=SC2086
    { "$1" --gen $a; echo $? > "$S/status"; } | sha256sum | cut -c 1-64
    test "$(cat "$S/status")" = 0
}

case ${1:-} in
_inside)            # in the container, as the calling user
    shift
    make -s -C harness OUT="$S/asan-ubsan" \
        CFLAGS="$SAN -fsanitize=undefined,address" \
        "$S/asan-ubsan/lean_twin_check" "$S/asan-ubsan/diffcheck" \
        "$S/asan-ubsan/diffcheck_portable" "$S/asan-ubsan/parsecheck"
    make -s -C harness OUT="$S/ubsan" CFLAGS="$SAN -fsanitize=undefined" \
        "$S/ubsan/diffcheck" "$S/ubsan/diffcheck_portable" \
        "$S/ubsan/parsecheck"
    echo "== $(gcc --version | head -n 1)"
    export UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1
    for a in $ARGSETS; do
        got=$(gen_sha "$S/asan-ubsan/lean_twin_check" "$a") || got=FAILED
        res=identical
        [ "$got" = "$(cat "$S/plain/ref.${a%%:*}.sha")" ] ||
            res="DIFFERENT ($got)"
        echo "lean_twin_check asan+ubsan --gen ${a%%:*}: $res"
    done
    pids=
    for b in ubsan/diffcheck ubsan/diffcheck_portable \
             asan-ubsan/diffcheck asan-ubsan/diffcheck_portable; do
        log=$S/$(echo "$b" | tr / .).log
        ASAN_OPTIONS=detect_leaks=0 "$S/$b" "$@" > "$log" 2>&1 &
        pids="$pids $!:$b"
    done
    for b in ubsan/parsecheck asan-ubsan/parsecheck; do
        log=$S/$(echo "$b" | tr / .).log
        ASAN_OPTIONS=detect_leaks=0 "$S/$b" --count 1000000 \
            --subnormals 100000 > "$log" 2>&1 &
        pids="$pids $!:$b"
    done
    for p in $pids; do
        st=0
        wait "${p%%:*}" || st=$?
        log=$S/$(echo "${p#*:}" | tr / .).log
        case ${p#*:} in
        *parsecheck) echo "== ${p#*:}: exit status $st, last lines of $log" ;;
        *) echo "== ${p#*:} $*: exit status $st, last lines of $log" ;;
        esac
        tail -n 8 "$log"
    done
    exit 0
    ;;
_container)         # in the container, as root
    apt-get update -qq >/dev/null
    DEBIAN_FRONTEND=noninteractive apt-get install -qq -y \
        --no-install-recommends gcc libc6-dev make git >/dev/null
    shift
    ids=$1
    shift
    exec setpriv --reuid="${ids%:*}" --regid="${ids#*:}" --clear-groups \
        env HOME=/tmp sh "$0" _inside "$@"
    ;;
esac

[ $# -gt 0 ] ||
    set -- --count 2000000 --subnormals 200000 --cases build/hard_cases.txt
make -s -C "$ROOT/harness" OUT="$S/plain" "$S/plain/lean_twin_check"
for a in $ARGSETS; do
    gen_sha "$S/plain/lean_twin_check" "$a" > "$S/plain/ref.${a%%:*}.sha"
done
docker run --rm --platform linux/amd64 -v "$ROOT:$ROOT" -w "$ROOT" \
    debian:trixie sh tools/sanitize_check.sh _container \
    "$(id -u):$(id -g)" "$@" | tee "$S/report.txt"
# Passed only if every run reported, and each one passed.
[ "$(grep -c ': identical$' "$S/report.txt")" = 4 ] &&
    [ "$(grep -c 'exit status 0,' "$S/report.txt")" = 6 ] &&
    echo "sanitize_check: OK" || { echo "sanitize_check: FAIL"; exit 1; }
