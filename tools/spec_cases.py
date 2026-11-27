"""Cases for tools/SpecCheck.lean: lines "0xBITS MODE NDIGITS".

tools/spec_check.sh feeds these to `pycheck --batch`, which adds dtoa's raw
output, and SpecCheck.lean compares that output with the statements in
lean/Uscale/Spec.lean. Run with the baseline build:

    build/cpython/python -I tools/spec_cases.py [--random N] [--seed S]

Families, in this order:
  hand    hand-picked floats (the SPEC.md examples, the edges of the format,
          powers of ten and their neighbours, ties), each in mode 0, in mode 2
          with every ndigits of MODE2_ND, and in mode 3 with every ndigits of
          MODE3_ND, which includes the clamp edges of gh-158446.
  pow2    every power of two, both signs, in mode 0.
  ties    exact ties (--ties T of each kind): in mode 0, and at a decimal
          place in modes 2 and 3. See tie_cases below.
  random  N uniformly random 64-bit patterns, each once in mode 0, once in
          mode 2 and once in mode 3, with ndigits drawn as described in
          random_cases.

Mode 3 never asks for more than 1100 places: dtoa allocates in proportion to
ndigits, and no double has a nonzero digit beyond place 1074.
"""

import argparse
import math
import random
import struct
import sys

MODE2_ND = [-5, 0, 1, 2, 3, 5, 10, 15, 16, 17, 18, 20, 30, 50, 800]
MODE3_ND = [-2147483648, -2147482624, -2147482623, -400, -310, -20, -5, -2,
            -1, 0, 1, 2, 3, 5, 10, 17, 20, 60, 330, 1100]
MODE3_ND_MAX = 1100


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def hand_floats():
    """The hand-picked floats, as bit patterns, in a fixed order."""
    tiny = 5e-324
    base = [
        0.1, 0.3, 2 / 3, 1.0, tiny, 3 * tiny,
        2.2250738585072009e-308,    # the largest subnormal
        2.0 ** -1022,               # the smallest normal
        sys.float_info.max,
        1e23, 1e22, 1e21, 1e15, 1e16, 1e17,
        2.0 ** 53, 2.0 ** 53 + 2,
        2.0 ** 89,                  # repr ...902, 16-digit rounding ...901
        2.0 ** 50 + 0.25,           # a mode 0 tie: ...624.2 and ...624.3
        2.0 ** -25,                 # a power of two with a mode 0 tie
        126435781 / 8192,           # a mode 0 tie: repr 15434.055297851562
        0.125, 0.375, 1234.5, 15.0, 5.0, 1e-10,
        123456789012345678.0,
    ]
    out = []
    for x in base:
        out.append(bits(x))
        out.append(bits(-x))
        # The neighbours on both sides, and their negatives.
        for y in (math.nextafter(x, 0.0), math.nextafter(x, math.inf)):
            if math.isfinite(y) and y != 0.0:
                out.append(bits(y))
                out.append(bits(-y))
    # Zeros, infinities and NaNs (quiet, signalling, signed).
    out += [bits(0.0), bits(-0.0), bits(math.inf), bits(-math.inf),
            0x7FF8000000000000, 0xFFF8000000000000,
            0x7FF0000000000001, 0xFFF0000000000001, 0x7FFFFFFFFFFFFFFF]
    seen, uniq = set(), []
    for b in out:
        if b not in seen:
            seen.add(b)
            uniq.append(b)
    return uniq


def hand_cases():
    for b in hand_floats():
        yield b, 0, 0
        for nd in MODE2_ND:
            yield b, 2, nd
        for nd in MODE3_ND:
            yield b, 3, nd


def floor_log10(b):
    """floor(log10 |x|) for the finite nonzero pattern b, exactly."""
    e, f = b >> 52 & 0x7FF, b & ((1 << 52) - 1)
    m, q = (f, -1074) if e == 0 else (f | 1 << 52, e - 1075)
    # |x| = m * 2^q; compare with powers of ten in integers.
    j = math.floor(math.log10(m) + q * math.log10(2))
    num, den = (m << q, 1) if q >= 0 else (m, 1 << -q)

    def ge_pow10(k):    # |x| >= 10^k
        return num * 10 ** -k >= den if k < 0 else num >= den * 10 ** k

    while not ge_pow10(j):
        j -= 1
    while ge_pow10(j + 1):
        j += 1
    return j


def pow2_cases():
    """Every power of two, both signs, in mode 0. Above the smallest normal,
    the gap below a power of two is half the gap above. That is the only place
    where the closest decimal that reads back can differ from x correctly
    rounded to the same number of digits (2**89)."""
    for e in range(-1074, 1024):
        x = math.ldexp(1.0, e)
        yield bits(x), 0, 0
        yield bits(-x), 0, 0


def signed(rng, x):
    return bits(-x if rng.randrange(2) else x)


def tie_cases(rng, n):
    """Exact ties, n of each kind, random signs.

    mode 0  x = m * 2^q in the binade with quantum 2^q, whose lowest set bit
            is 2^(k-1), k < 0, with 10^k < 2^q. Then x * 10^-k is half an odd
            integer, so x is halfway between two multiples of 10^k, and both
            read back as x. Mode 0 has a tie when no shorter decimal reads
            back (docs/SPEC.md, SPEC_01).
    place   x = m * 2^q, m odd, q < 0, has exactly -q decimal places and the
            last is 5. Rounding at -q - 1 places is a tie: mode 3 with ndigits
            -q - 1, and mode 2 with the matching ndigits j - q.
    integer x = (10c + 5) * 10^(t-1) < 2^53 ties at t places before the
            point: mode 3 with ndigits -t, and mode 2 with ndigits j + 1 - t
            when that is at least 1 (so not for 5e15, t = 16)."""
    log2_10 = math.log2(10)
    for _ in range(n):
        k = rng.randint(-24, -1)
        q = rng.randint(max(math.ceil(k * log2_10), k - 52), k - 1)
        s = k - 1 - q                       # m = (2r + 1) * 2^s in [2^52, 2^53)
        r = rng.randrange(1 << (51 - s), 1 << (52 - s))
        yield signed(rng, math.ldexp((2 * r + 1) << s, q)), 0, 0
    for _ in range(n):
        q = rng.randint(-1074, -1)
        b = signed(rng, math.ldexp(rng.randrange(1, 1 << 53, 2), q))
        yield b, 3, -q - 1
        yield b, 2, floor_log10(b) - q
    for _ in range(n):
        t = rng.randint(1, 16)
        c = rng.randrange(((1 << 53) // 10 ** (t - 1) - 5) // 10 + 1)
        b = signed(rng, float((10 * c + 5) * 10 ** (t - 1)))
        yield b, 3, -t
        if floor_log10(b) + 1 - t >= 1:     # not for 5e15 itself
            yield b, 2, floor_log10(b) + 1 - t


def random_cases(rng, n):
    """Each pattern once per mode:
    mode 0, ndigits uniform in [-20, 40] (mode 0 ignores it, and
            DtoaMode0Correct says so for every ndigits);
    mode 2, ndigits uniform in [0, 25], or one time in eight in [26, 800];
    mode 3, ndigits near the digits (-j-2 + [0, 20], j = floor(log10 |x|)),
            or uniform in [-330, 340], half and half."""
    for _ in range(n):
        b = rng.getrandbits(64)
        yield b, 0, rng.randint(-20, 40)
        if rng.randrange(8):
            yield b, 2, rng.randint(0, 25)
        else:
            yield b, 2, rng.randint(26, 800)
        e, f = b >> 52 & 0x7FF, b & ((1 << 52) - 1)
        if rng.randrange(2) and e != 0x7FF and (e or f):
            nd = -floor_log10(b) - 2 + rng.randint(0, 20)
        else:
            nd = rng.randint(-330, 340)
        yield b, 3, min(nd, MODE3_ND_MAX)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--random", type=int, default=20000,
                    help="random bit patterns (default 20000)")
    ap.add_argument("--ties", type=int, default=2000,
                    help="exact ties of each kind (default 2000)")
    ap.add_argument("--seed", type=int, default=20261127)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    out = sys.stdout
    out.write(f"# tools/spec_cases.py --random {args.random} --ties {args.ties} "
              f"--seed {args.seed}\n")
    count = 0
    for cases in (hand_cases(), pow2_cases(), tie_cases(rng, args.ties),
                  random_cases(rng, args.random)):
        for b, mode, nd in cases:
            out.write(f"0x{b:016x} {mode} {nd}\n")
            count += 1
    print(f"spec_cases: {count} cases", file=sys.stderr)


if __name__ == "__main__":
    main()
