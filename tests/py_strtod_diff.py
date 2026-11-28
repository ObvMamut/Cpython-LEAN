"""tests/py_strtod_diff.py: float(s) for many decimal strings, to diff two interpreters.

Run it under the baseline and under the patched build, and compare:

    build/cpython/python -I tests/py_strtod_diff.py --count N --seed S > base.txt
    build/cpython-pr3/python -I tests/py_strtod_diff.py --count N --seed S > new.txt
    cmp base.txt new.txt

PR 3 (tools/dtoa_pr3.patch) deletes code from dtoa.c that _Py_dg_strtod must not need, so the
parser has to give the same double for every string. Each line is one string and the bits of
float(s), as 16 hex digits, or the exception's name. The output does not go through repr, so
the printer cannot hide or cause a difference. The strings, from a seeded generator so both runs
see the same ones:
- fixed hard cases: the subnormal and overflow boundaries, the halfway point below 5e-324,
  2.2250738585072011e-308 and other known slow or wrong inputs, very long digit strings;
- random decimals, 1 to 40 significant digits, exponents from -360 to +330;
- exact halfway points between neighbouring doubles, written out in full, and the same string
  nudged just above, by a final digit, and just below, by truncation: with more than 40
  digits, these are the close cases that _Py_dg_strtod settles with bigcomp;
- random doubles to 17 and to 16 significant digits, and the 17-digit string with its last
  digit one lower and one higher;
- exact halfway points cut to 16, 17, 18 and 19 significant digits, and each cut plus one:
  decimals just below and just above the halfway point that are short enough for
  uscale_strtod_digits, which PR 4's draft routes inputs of at most 19 digits to (D-39).

Test code, not the implementation: no Lean twin.
"""

import random
import struct
import sys

FIXED = [
    "0", "-0", "0.0", "1e-400", "-1e-400", "1e400", "-1e400", "1e309", "1e308",
    "2.4703282292062327e-324", "2.4703282292062328e-324", "2.4703282292062326e-324",
    "4.9406564584124654e-324", "5e-324", "7.4109846876186982e-324", "1e-324", "3e-324",
    "2.2250738585072011e-308", "2.2250738585072012e-308", "2.2250738585072014e-308",
    "2.225073858507201136057409796709131975934819546351645648e-308",
    "1.7976931348623157e308", "1.7976931348623158e308", "1.7976931348623159e308",
    "179769313486231580793728971405303415079934132710037826936173778980444968292764750946"
    "649017977587207096330286416692887910946555547851940402630657488671505820681908902000"
    "708383676273854845817711531764475730270069855571366959622842914819860834936475292719"
    "074168444365510704342711559699508093042880177904174497792",
    "0.1", "0.2", "0.3", "1e23", "8.41e21", "9007199254740993", "9007199254740992.5",
    "9007199254740993.0000000000000000000000000000001", "1.00000000000000011102230246251565",
    "1.0000000000000001110223024625156540423631668090820312500000000000000000000001",
    "1.00000000000000011102230246251565404236316680908203125",
    "0.500000000000000166533453693773481063544750213623046875", ".5", "5.", "-.5e-1",
    "000000000000000000000000000000000001.5", "1e+0000000000000000000000000022",
    "1e-99999999999999999999", "1e99999999999999999999", "123456789e-330",
    "1" + "0" * 400, "0." + "0" * 400 + "1", "9" * 800, "0." + "9" * 800,
    "1" * 10000 + "e-10000", "inf", "-inf", "nan", "-nan", "infinity", "1_000.25",
    "  1.5  ", "1e", "1.5e+", "e5", ".", "-", "",
]


def from_bits(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


def to_bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def halfway_parts(b):
    """(num, q) with num * 2^q the halfway point above the positive finite double with bits b."""
    e = (b >> 52) & 0x7FF
    m = b & ((1 << 52) - 1)
    if e:
        m |= 1 << 52
    else:
        e = 1
    # x = m * 2^(e - 1075); the midpoint with the next double is (2m + 1) * 2^(e - 1076).
    return 2 * m + 1, e - 1076


def halfway(b):
    """The exact decimal halfway point above the positive finite double with bits b."""
    num, q = halfway_parts(b)
    if q >= 0:
        return str(num << q)
    digits = str(num * 5 ** -q).rjust(-q + 1, "0")
    return digits[:q] + "." + digits[q:]


def random_decimal(rng):
    nd = rng.randint(1, 40)
    d = str(rng.randrange(1, 10)) + "".join(rng.choice("0123456789") for _ in range(nd - 1))
    point = rng.randint(0, nd)
    s = d[:point] + "." + d[point:] if point < nd else d
    return s + "e" + str(rng.randint(-360, 330))


def halfway_cuts(b):
    """The halfway point above b cut to 16..19 significant digits, and each cut plus one."""
    num, q = halfway_parts(b)
    n, p = (num << q, 0) if q >= 0 else (num * 5 ** -q, q)
    k = len(str(n))
    for nd in range(16, 20):
        d, e = (n // 10 ** (k - nd), p + k - nd) if k > nd else (n, p)
        yield "%de%d" % (d, e)
        yield "%de%d" % (d + 1, e)


def nudged(h):
    """h, then h just above and just below: an extra final digit, and h truncated."""
    frac = "." in h
    cut = random.Random(h).randint(41, max(41, len(h) - 1))
    yield h
    yield h + ("1" if frac else ".1")
    yield h + ("000001" if frac else ".000001")
    point = h.find(".") if frac else len(h)
    yield h[:cut] if cut > point else h[:cut] + "e" + str(point - cut)


def strings(count, seed):
    rng = random.Random(seed)
    yield from FIXED
    # Between 0 and 5e-324, the largest subnormal and the smallest normal,
    # and the largest double and 2^1024.
    for b in [0, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x7FEFFFFFFFFFFFFF]:
        yield from nudged(halfway(b))
    for _ in range(count):
        yield random_decimal(rng)
    for _ in range(count // 4):
        yield from nudged(halfway(rng.getrandbits(63) % 0x7FF0000000000000))
    for _ in range(count // 4):
        x = from_bits(rng.getrandbits(63) % 0x7FF0000000000000)
        r = "%.16e" % x
        mant, exp = r.split("e")
        yield r
        yield "%.15e" % x
        last = int(mant[-1])
        yield mant[:-1] + str(max(0, last - 1)) + "e" + exp
        yield mant[:-1] + str(min(9, last + 1)) + "e" + exp
    for _ in range(count // 4):
        yield from halfway_cuts(rng.getrandbits(63) % 0x7FF0000000000000)


def main():
    count, seed = 100000, 20261128
    args = sys.argv[1:]
    while args:
        if args[0] == "--count":
            count = int(args[1])
        elif args[0] == "--seed":
            seed = int(args[1])
        else:
            sys.exit("usage: py_strtod_diff.py [--count N] [--seed S]")
        args = args[2:]
    out = sys.stdout
    for s in strings(count, seed):
        try:
            v = "%016x" % to_bits(float(s))
        except Exception as exc:  # the same exception from both interpreters
            v = type(exc).__name__
        out.write("%s %s\n" % (s if len(s) <= 200 else s[:100] + "..." + s[-100:], v))


main()
