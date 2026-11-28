"""tests/ft_stress.py: float formatting from many threads at once, on a
free-threaded CPython (docs/TESTING.md, "Other platforms").

Each value is formatted single-threaded first: repr, .4f, .17g, .3e,
round(x, 2) and round(x, -3). Then THREADS threads, released together by a
barrier, format the whole list again PASSES times each, every thread starting
at its own offset, and compare every result with the first one. The round
results are compared by their bit patterns, so -0.0 and 0.0 differ.

    build/cpython-ft/python -I -X gil=0 tests/ft_stress.py [--threads N]
        [--values N] [--passes N] [--seed S]

It fails if the GIL is enabled, since the point is to run without it.
Test code, not the implementation: no Lean twin.
"""
import argparse
import random
import struct
import sys
import threading
import time


def make_values(n, seed):
    """Random bit patterns, money-like values, and halves at a few scales."""
    rng = random.Random(seed)
    out = []
    while len(out) < n:
        kind = rng.randrange(4)
        if kind < 2:
            x = struct.unpack("<d", struct.pack("<Q", rng.getrandbits(64)))[0]
            if x != x or x in (float("inf"), float("-inf")):
                continue
        elif kind == 2:
            x = rng.randrange(10**9) / 100 * rng.choice((1, -1))
        else:
            x = (rng.randrange(10**6) + 0.5) / 10 ** rng.randrange(6)
        out.append(x)
    return out


def bits(x):
    return struct.pack("<d", x)


def results(x):
    return (repr(x), f"{x:.4f}", f"{x:.17g}", f"{x:.3e}",
            bits(round(x, 2)), bits(round(x, -3)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--values", type=int, default=100_000)
    ap.add_argument("--passes", type=int, default=2)
    ap.add_argument("--seed", type=int, default=20261128)
    args = ap.parse_args()

    gil = getattr(sys, "_is_gil_enabled", lambda: True)()
    print(f"ft_stress: {sys.version.splitlines()[0]}")
    print(f"ft_stress: sys._is_gil_enabled() = {gil}")
    if gil:
        print("ft_stress: FAIL, the GIL is enabled (use a --disable-gil "
              "build and -X gil=0)")
        return 1

    xs = make_values(args.values, args.seed)
    t0 = time.perf_counter()
    expected = [results(x) for x in xs]
    single = time.perf_counter() - t0

    n = len(xs)
    barrier = threading.Barrier(args.threads)
    checked = [0] * args.threads
    bad = [0] * args.threads
    first_bad = [None] * args.threads

    def worker(t):
        start = t * n // args.threads
        barrier.wait()
        for _ in range(args.passes):
            for i in range(start, start + n):
                i %= n
                got = results(xs[i])
                checked[t] += 1
                if got != expected[i]:
                    bad[t] += 1
                    if first_bad[t] is None:
                        first_bad[t] = (xs[i], got, expected[i])

    threads = [threading.Thread(target=worker, args=(t,))
               for t in range(args.threads)]
    t0 = time.perf_counter()
    for th in threads:
        th.start()
    for th in threads:
        th.join()
    multi = time.perf_counter() - t0

    nvalues = sum(checked)
    nbad = sum(bad)
    print(f"ft_stress: {n} values x 6 results, single-threaded in "
          f"{single:.2f} s")
    print(f"ft_stress: {args.threads} threads x {args.passes} passes: "
          f"{nvalues} values, {6 * nvalues} results compared in "
          f"{multi:.2f} s, {nbad} values differ")
    for t, fb in enumerate(first_bad):
        if fb is not None:
            print(f"  thread {t}: x = {fb[0]!r}: got {fb[1]}, "
                  f"expected {fb[2]}")
    if nbad or nvalues != args.threads * args.passes * n:
        print("ft_stress: FAIL")
        return 1
    print("ft_stress: OK, every thread got the single-threaded results")
    return 0


if __name__ == "__main__":
    sys.exit(main())
