#!/bin/sh
# bench/core_layouts.sh: two versions of c/uscale.c compared under four code
# layouts (docs/TESTING.md#benchmarks, D-30).
#
#   bench/core_layouts.sh A/uscale.c B/uscale.c
#
# GCC places and pads code differently in every build, and that alone moves
# a core_bench row by 1% to 2.5%, even for a function whose machine code is
# unchanged (D-35; the 10% once put down to it was mostly core_ab.py's old
# order bias). So this builds core_bench
# from A and from B with four function and loop alignments, A/Bs each pair
# with bench/core_ab.py (4 alternating runs), and prints each row's change
# under every layout, then the median. Each source's own directory comes
# first on the include path, so A or B may be a copy with its own headers.
# The builds go to build/core_layouts/.
#
# Harness code, not the implementation: no Lean twin.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
[ $# -eq 2 ] || { echo "usage: $0 A/uscale.c B/uscale.c" >&2; exit 2; }
flags="-std=c11 -DNDEBUG -g -O3 -fno-omit-frame-pointer \
-mno-omit-leaf-frame-pointer -fno-strict-overflow -fno-semantic-interposition \
-fvisibility=hidden"
out=build/core_layouts
i=0
for align in "-falign-functions=16 -falign-loops=16" \
             "-falign-functions=32 -falign-loops=1" \
             "-falign-functions=64 -falign-loops=32" \
             "-falign-functions=128 -falign-jumps=16"; do
    i=$((i + 1))
    mkdir -p "$out/$i"
    for side in A B; do
        if [ "$side" = A ]; then src=$1; else src=$2; fi
        # shellcheck disable=SC2086
        ${CC:-gcc} $flags $align -I"$(dirname "$src")" -Ic -Iharness \
            -o "$out/$i/$side" bench/core_bench.c harness/inputs.c "$src" -lm
    done
    python3 bench/core_ab.py "$out/$i/A" "$out/$i/B" 4 > "$out/$i/ab.txt"
done
python3 - "$out" <<'PY'
import glob, re, statistics, sys
rows = {}
for f in sorted(glob.glob(sys.argv[1] + "/*/ab.txt")):
    for line in open(f):
        m = re.match(r"(\S.*?)\s+[\d.]+\s+[\d.]+\s+([+-][\d.]+)%", line)
        if m:
            rows.setdefault(m.group(1), []).append(float(m.group(2)))
print(f"{'row':26s}" + "".join(f"{'L' + str(i + 1):>8s}" for i in range(4))
      + "   median")
for r, v in rows.items():
    print(f"{r:26s}" + "".join(f"{x:+7.1f}%" for x in v)
          + f"  {statistics.median(v):+6.1f}%")
PY
