#!/bin/sh
# The by-hand checks of docs/PROOF.md#trust-base, until CI exists:
#   1. lean/ builds, and no declaration uses sorry;
#   2. the main theorems use only propext, Classical.choice and Quot.sound (tools/Axioms.lean);
#   3. outside comments, lean/Uscale has no sorry, admit, axiom declaration or native_decide;
#   4. c/uscale_pow10.h is what tools/export_pow10.sh generates (skip with --no-header).
# Needs lake on PATH (elan) and python3.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"

echo "== lake build"
log=$(lake build 2>&1) || { echo "$log" | tail -20; echo "FAIL: build"; exit 1; }
echo "$log" | grep -E "^Build completed" || true
if echo "$log" | grep -q "declaration uses 'sorry'"; then
    echo "$log" | grep -B2 "declaration uses 'sorry'"; echo "FAIL: sorry"; exit 1
fi

echo "== axioms"
out=$(lake env lean ../tools/Axioms.lean)
n=$(grep -c "^#print axioms" ../tools/Axioms.lean)
m=$(echo "$out" | grep -c "axioms" || true)
bad=$(echo "$out" | grep "depends on axioms" | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' \
      | sed 's/^ *//' | grep -v -x -e propext -e Classical.choice -e Quot.sound || true)
if [ -n "$bad" ] || [ "$m" -ne "$n" ]; then
    echo "$out"; echo "FAIL: unexpected axioms (${bad:-none}) or $m of $n reported"; exit 1
fi
echo "  ok: $n theorems, axioms within propext, Classical.choice, Quot.sound"

echo "== forbidden terms outside comments"
python3 - Uscale <<'PY'
import pathlib, re, sys
bad = []
for f in sorted(pathlib.Path(sys.argv[1]).rglob("*.lean")):
    s = f.read_text()
    out, i, depth = [], 0, 0          # strip nested /- -/ blocks and -- lines
    while i < len(s):
        if s.startswith("/-", i): depth += 1; i += 2; continue
        if depth and s.startswith("-/", i): depth -= 1; i += 2; continue
        if not depth and s.startswith("--", i):
            j = s.find("\n", i); i = len(s) if j < 0 else j; continue
        if not depth: out.append(s[i])
        elif s[i] == "\n": out.append("\n")
        i += 1
    for n, line in enumerate("".join(out).splitlines(), 1):
        if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(private\s+)?axiom\s", line):
            bad.append(f"{f}:{n}: {line.strip()}")
print("\n".join(bad) if bad else "  ok")
sys.exit(1 if bad else 0)
PY

if [ "${1:-}" != "--no-header" ]; then
    echo "== header"
    tmp=$(mktemp)
    cp "$root/c/uscale_pow10.h" "$tmp"
    "$root/tools/export_pow10.sh" > /dev/null
    if diff -I 'Lean commit:' "$tmp" "$root/c/uscale_pow10.h" > /dev/null; then
        cp "$tmp" "$root/c/uscale_pow10.h"; rm -f "$tmp"
        echo "  ok: the regenerated header is identical apart from the commit line"
    else
        cp "$tmp" "$root/c/uscale_pow10.h"; rm -f "$tmp"
        echo "FAIL: c/uscale_pow10.h differs from the generated header"; exit 1
    fi
fi
echo "all checks passed"
