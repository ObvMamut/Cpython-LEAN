#!/bin/sh
# Regenerates c/uscale_pow10.h from the Lean table (tools/ExportPow10.lean).
# Needs lake on PATH (elan). It builds the one Lean module the export reads,
# Uscale.PackedTable, which also runs the table's kernel checks.
# The banner names the commit, marked -dirty if lean/ or this tool has uncommitted changes.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
commit=$(git -C "$root" rev-parse HEAD)
if [ -n "$(git -C "$root" status --porcelain -- lean tools/ExportPow10.lean)" ]; then
    commit="$commit-dirty"
fi
mkdir -p "$root/c"
cd "$root/lean"
lake build -q Uscale.PackedTable >&2
lake env lean --run ../tools/ExportPow10.lean "$commit" > "$root/c/uscale_pow10.h.tmp"
mv "$root/c/uscale_pow10.h.tmp" "$root/c/uscale_pow10.h"
echo "wrote c/uscale_pow10.h (Lean commit $commit)"
