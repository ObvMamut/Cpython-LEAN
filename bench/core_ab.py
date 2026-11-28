"""bench/core_ab.py: A/B of two core_bench binaries (docs/TESTING.md#benchmarks).

    python3 bench/core_ab.py A B [RUNS [OUT.json]]

Runs A and B alternately, RUNS times each (default 4), pinned to core 7 with
taskset, takes each row's minimum per binary, and prints B's change against
A, flagging changes over 3% (D-28's rule). Alternating spreads a slow moment
of the machine over both sides. OUT.json, if given, gets both sets of minima.

Harness code, not the implementation: no Lean twin.
"""
import json
import os
import subprocess
import sys
import tempfile


def main():
    a, b = sys.argv[1], sys.argv[2]
    runs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    res = {a: [], b: []}
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, "r.json")
        for _ in range(runs):
            for exe in (a, b):
                subprocess.run(["taskset", "-c", "7", exe, "--json", out],
                               check=True, stdout=subprocess.DEVNULL)
                with open(out) as f:
                    res[exe].append(json.load(f)["ns_per_call"])
    ma = {k: min(r[k] for r in res[a]) for k in res[a][0]}
    mb = {k: min(r[k] for r in res[b]) for k in res[b][0]}
    print(f"{'row':24s} {'A ns':>7s} {'B ns':>7s} {'B/A':>7s}")
    for k in ma:
        d = 100 * (mb[k] / ma[k] - 1)
        flag = ("  <-- slower >3%" if d > 3
                else "  faster >3%" if d < -3 else "")
        print(f"{k:24s} {ma[k]:7.1f} {mb[k]:7.1f} {d:+6.1f}%{flag}")
    if len(sys.argv) > 4:
        with open(sys.argv[4], "w") as f:
            json.dump({"A": ma, "B": mb}, f, indent=1)


if __name__ == "__main__":
    main()
