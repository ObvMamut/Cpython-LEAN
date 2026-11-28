"""bench/core_ab.py: A/B of two core_bench binaries (docs/TESTING.md#benchmarks).

    python3 bench/core_ab.py A B [RUNS [OUT.json]]

Runs A and B in RUNS rounds (default 4), pinned to core 7 with taskset, and
prints B's change against A, flagging changes over 3% (D-28's rule).

The development machine's clock is not steady: auto-cpufreq turns turbo on
and off, which halves or doubles the speed, and after it turns turbo on the
speed decays from run to run (D-35). So a fixed order, A then B, with each
binary's minimum, was biased against B: two copies of one binary read up to
7% apart. Instead:
- one run of each binary is made first and thrown away;
- the order alternates, AB in even rounds and BA in odd ones, so a drift
  favours each side equally often;
- B's change for a row is the median, over the rounds, of B's time over A's
  in the same round. A round that straddles a change of clock is an outlier,
  and the median ignores it.
The A ns and B ns columns are each binary's fastest run, for scale; the
change is the paired median, not their ratio. OUT.json, if given, gets both
sets of minima and the paired ratios.

Harness code, not the implementation: no Lean twin.
"""
import json
import os
import statistics
import subprocess
import sys
import tempfile


def main():
    a, b = sys.argv[1], sys.argv[2]
    runs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    res = {a: [], b: []}
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, "r.json")

        def run(exe):
            subprocess.run(["taskset", "-c", "7", exe, "--json", out],
                           check=True, stdout=subprocess.DEVNULL)
            with open(out) as f:
                return json.load(f)["ns_per_call"]

        run(a)
        run(b)
        for i in range(runs):
            for exe in ((a, b) if i % 2 == 0 else (b, a)):
                res[exe].append(run(exe))
    ma = {k: min(r[k] for r in res[a]) for k in res[a][0]}
    mb = {k: min(r[k] for r in res[b]) for k in res[b][0]}
    ratio = {k: statistics.median(rb[k] / ra[k]
                                  for ra, rb in zip(res[a], res[b]))
             for k in ma}
    print(f"{'row':24s} {'A ns':>7s} {'B ns':>7s} {'B/A':>7s}")
    for k in ma:
        d = 100 * (ratio[k] - 1)
        flag = ("  <-- slower >3%" if d > 3
                else "  faster >3%" if d < -3 else "")
        print(f"{k:24s} {ma[k]:7.1f} {mb[k]:7.1f} {d:+6.1f}%{flag}")
    if len(sys.argv) > 4:
        with open(sys.argv[4], "w") as f:
            json.dump({"A": ma, "B": mb, "B/A": ratio}, f, indent=1)


if __name__ == "__main__":
    main()
