#!/bin/sh
# tools/diff_big.sh: the long differential run (docs/TESTING.md, "Long
# runs"), split into shards that run in parallel.
#
#   tools/diff_big.sh [COUNT [SUBNORMALS [SHARDS [SEED]]]]
#
# Runs build/harness/diffcheck and build/harness/diffcheck_portable (make -C
# harness diff builds them) on COUNT random patterns and SUBNORMALS random
# subnormals in total, all modes, split into SHARDS processes with seeds
# SEED, SEED + 1, ... The structured and boundary sets are left to the
# ordinary run (--no-structured). Each shard writes its report to
# build/diff_big/<multiply>-<shard>.log (DIFF_BIG_OUT=DIR writes to DIR
# instead). Exits nonzero if any shard reports a mismatch or fails.
#
# Defaults: 10^9 patterns, 10^8 subnormals, 12 shards, seed 1000. On the
# development machine that takes about 12 minutes per multiply path.
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
COUNT=${1:-1000000000}
SUB=${2:-100000000}
SHARDS=${3:-12}
SEED=${4:-1000}
OUT=${DIFF_BIG_OUT:-$ROOT/build/diff_big}
mkdir -p "$OUT"
status=0

for bin in diffcheck diffcheck_portable; do
    exe=$ROOT/build/harness/$bin
    test -x "$exe" || { echo "diff_big: no $exe; run make -C harness diff" >&2; exit 2; }
    start=$(date +%s)
    pids=""
    i=0
    while [ "$i" -lt "$SHARDS" ]; do
        # The last shard takes the remainder.
        n=$((COUNT / SHARDS)); s=$((SUB / SHARDS))
        if [ "$i" -eq $((SHARDS - 1)) ]; then
            n=$((COUNT - n * (SHARDS - 1))); s=$((SUB - s * (SHARDS - 1)))
        fi
        "$exe" --no-structured --count "$n" --subnormals "$s" \
            --seed $((SEED + i)) > "$OUT/$bin-$i.log" 2>&1 &
        pids="$pids $!"
        i=$((i + 1))
    done
    for p in $pids; do
        wait "$p" || status=1
    done
    calls=0
    i=0
    while [ "$i" -lt "$SHARDS" ]; do
        line=$(grep '^diffcheck: OK, all' "$OUT/$bin-$i.log" || true)
        if [ -z "$line" ]; then
            echo "diff_big: $bin shard $i (seed $((SEED + i))) did not pass:"
            tail -n 20 "$OUT/$bin-$i.log"
            status=1
        else
            calls=$((calls + $(echo "$line" | sed 's/[^0-9]*\([0-9]*\) calls.*/\1/')))
        fi
        i=$((i + 1))
    done
    echo "diff_big: $bin, $COUNT random + $SUB subnormal patterns," \
         "$SHARDS shards, seeds $SEED..$((SEED + SHARDS - 1)):" \
         "$calls calls matched in passing shards," \
         "$(( $(date +%s) - start )) s"
done
exit $status
