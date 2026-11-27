"""tests/py_format_diff.py: Python-level output for many floats, to diff two interpreters.

Run it under the baseline and under the patched build, and compare:

    build/cpython/python -I tests/py_format_diff.py --count N --seed S > base.txt
    build/cpython-uscale/python -I tests/py_format_diff.py --count N --seed S > new.txt
    cmp base.txt new.txt

This checks the router glue end to end (the sign, the special values, nrv_alloc and the result
buffer, pystrtod.c's and floatobject.c's use of the digits), which harness/diffcheck.c does not
see: it calls the core directly. Each line is one float: repr, str, format with 'e', 'f', 'g'
and '%' at several precisions, '.17g', '.0f', round(x, n) for several n (OverflowError shown as
such), and the same for -x. The inputs are special values, edge cases, and random bit patterns
from a seeded generator, so both runs see the same ones.

Test code, not the implementation: no Lean twin.
"""

import random
import struct
import sys


def from_bits(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


EDGES = [0.0, float("inf"), float("nan"), 5e-324, 1e-323, 2.2250738585072014e-308,
         2.225073858507201e-308, 1.7976931348623157e308, 0.1, 0.2, 0.3, 0.5, 1.5, 2.5,
         0.125, 0.375, 1234.5, 1e23, 9.999999999999999e22, 8.41e21, 5e-310, 2.675, 1.005,
         9007199254740993.0, 123456789012345678.0, 1e16, 1e17, 1e18, 1e22, 1.0, 10.0, 100.0,
         0.5e-323, 2.0 ** 89, 2.0 ** -1074, 2.0 ** 1023, 1125899906842624.25]
PRECISIONS = [0, 1, 2, 3, 5, 10, 15, 16, 17, 18, 19, 20, 25, 40, 100, 330, 767, 800]
ROUND_N = [-310, -308, -20, -5, -1, 0, 1, 2, 3, 5, 10, 15, 17, 20, 50, 300, 323, 324, 400]


def line(x):
    parts = [repr(x), str(x), format(x, ".17g"), format(x, ".0f")]
    for p in PRECISIONS:
        parts.append(format(x, ".%de" % p))
        parts.append(format(x, ".%dg" % p))
        if p <= 340:
            parts.append(format(x, ".%df" % p))
        if p <= 20:
            parts.append(format(x, ".%d%%" % p))
    for n in ROUND_N:
        try:
            parts.append(repr(round(x, n)))
        except OverflowError:
            parts.append("OverflowError")
    return " ".join(parts)


def main():
    count, seed = 20000, 20261127
    args = sys.argv[1:]
    while args:
        if args[0] == "--count":
            count = int(args[1])
        elif args[0] == "--seed":
            seed = int(args[1])
        else:
            sys.exit("usage: py_format_diff.py [--count N] [--seed S]")
        args = args[2:]
    rng = random.Random(seed)
    xs = list(EDGES)
    xs += [from_bits(rng.getrandbits(64)) for _ in range(count)]
    xs += [from_bits(rng.getrandbits(52)) for _ in range(count // 10)]
    xs += [rng.randrange(10 ** 6) / 10 ** rng.randrange(8) for _ in range(count // 10)]
    out = sys.stdout
    for x in xs:
        out.write(line(x) + "\n")
        out.write(line(-x) + "\n")


main()
