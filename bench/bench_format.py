"""Time float formatting on one interpreter (docs/TESTING.md#benchmarks).

Run it once with the baseline and once with the patched interpreter, then compare:

    build/cpython/python -I bench/bench_format.py --json build/bench-base.json
    build/cpython-uscale/python -I bench/bench_format.py --json build/bench-new.json
    python3 bench/compare.py build/bench-base.json build/bench-new.json

Input classes, after floatium's: random bit patterns (finite only), financial values
(two decimals), scientific values (a few significant digits over a wide exponent range),
and integer valued floats. Operations: repr(x), f"{x:.4f}", f"{x:.17g}" and round(x, 2);
float(s) on the strings repr(x) writes, the parsing PR 4's draft speeds up (D-39); and float(s)
on x written with 25 significant digits, f"{x:.24e}", which PR 4 parses from its first 19 (D-43).

The stdlib timeit is used, not pyperf, so nothing needs installing into the patched build.
Each figure is the minimum over --repeat runs of one pass over all inputs, in ns per call.
"""
import argparse
import json
import math
import random
import struct
import sys
import timeit


def random_bits(rng, n):
    out = []
    while len(out) < n:
        x = struct.unpack("<d", struct.pack("<Q", rng.getrandbits(64)))[0]
        if math.isfinite(x):
            out.append(x)
    return out


def financial(rng, n):
    return [rng.randrange(0, 10**8) / 100 for _ in range(n)]


def scientific(rng, n):
    out = []
    for _ in range(n):
        digits = rng.randrange(1, 7)
        mant = rng.randrange(10 ** (digits - 1), 10**digits)
        out.append(float(f"{mant}e{rng.randrange(-30, 31) - digits + 1}"))
    return out


def integer_valued(rng, n):
    return [float(rng.randrange(0, 2**53)) for _ in range(n)]


CLASSES = {
    "random bits": random_bits,
    "financial": financial,
    "scientific": scientific,
    "integer": integer_valued,
}

OPS = {
    "repr": "for x in xs: repr(x)",
    ".4f": "for x in xs: f'{x:.4f}'",
    ".17g": "for x in xs: f'{x:.17g}'",
    "round 2": "for x in xs: round(x, 2)",
    "float(repr)": "for s in ss: float(s)",
    "float(25 digits)": "for s in ls: float(s)",
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=10000, help="inputs per class")
    ap.add_argument("--repeat", type=int, default=15)
    ap.add_argument("--seed", type=int, default=20261127)
    ap.add_argument("--json", help="write the results here")
    args = ap.parse_args()

    results = {"python": sys.version, "n": args.n, "repeat": args.repeat,
               "seed": args.seed, "ns_per_call": {}}
    for cname, gen in CLASSES.items():
        xs = gen(random.Random(args.seed), args.n)
        ss = [repr(x) for x in xs]
        ls = [f"{x:.24e}" for x in xs]
        # 'round 2' overflows to OverflowError only for inf; inputs are finite.
        for oname, stmt in OPS.items():
            t = timeit.Timer(stmt, globals={"xs": xs, "ss": ss, "ls": ls})
            t.timeit(1)  # warm up
            best = min(t.repeat(repeat=args.repeat, number=1))
            ns = best / len(xs) * 1e9
            results["ns_per_call"][f"{cname} / {oname}"] = ns
            print(f"{cname:12s} {oname:8s} {ns:8.1f} ns")
    if args.json:
        with open(args.json, "w") as f:
            json.dump(results, f, indent=1)


if __name__ == "__main__":
    main()
