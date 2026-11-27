"""Mode 0 tie rule (docs/SPEC.md, SPEC_01), checked with exact arithmetic.

For each positive float x, compute every shortest decimal that rounds back
to x, using the round trip interval of x (closed iff its significand m is
even, since parsing rounds ties to even). Then check that repr(x) is the
closest of them, and, when two are equally close, which one repr picks.

Run with the baseline build:

    build/cpython/python -I tools/tie_cases.py [--samples N] [--seed S]

Families of inputs:
  targeted  x = o * 2^(v+q), o odd, for every binade q in [-80, 0] and every
            v in [0, 52]. Ties at precision 10^k need x = t * 2^(k-1) with
            t odd and 10^k < 2^q, so this covers every binade where they fit.
  midpoint  short decimals d * 10^k (d < 1000) that lie exactly halfway
            between two floats, so the shortest answer is on the boundary.
  random    uniformly random finite bit patterns, as a control.
"""

import argparse
import math
import random
import struct
import sys
from fractions import Fraction


def fields(x):
    """(m, q, narrow_below) with x = m * 2^q, for finite x > 0."""
    bits = struct.unpack("<Q", struct.pack("<d", x))[0]
    e, f = bits >> 52 & 0x7FF, bits & ((1 << 52) - 1)
    if e == 0:
        return f, -1074, False
    # At a power of two (above the smallest normal) the gap below is half.
    return f | 1 << 52, e - 1075, f == 0 and e > 1


def shortest(x):
    """(k, lo_c, hi_c, X, lo, hi): the shortest decimals rounding to x are
    c * 10^k for lo_c <= c <= hi_c; X is x as an exact Fraction, and lo, hi
    are the ends of its round trip interval."""
    m, q, narrow_below = fields(x)
    X = Fraction(m) * Fraction(2) ** q
    half = Fraction(2) ** (q - 1)
    lo = X - (half / 2 if narrow_below else half)
    hi = X + half
    closed = m % 2 == 0
    k = math.floor(math.log10(x)) + 2
    while True:
        p = Fraction(10) ** k
        a, b = math.ceil(lo / p), math.floor(hi / p)
        if not closed:
            if a * p == lo:
                a += 1
            if b * p == hi:
                b -= 1
        if a <= b:
            return k, a, b, X, lo, hi
        k -= 1


def classify(x):
    """(kind, c_repr, c1, c2, on_edge): kind is 'tie' (c1, c2 equally
    close), 'ok' (c1 is the closest and repr gave it) or 'bad'. on_edge says
    repr's value is an end of the round trip interval."""
    k, a, b, X, lo, hi = shortest(x)
    p = Fraction(10) ** k
    r = Fraction(repr(x)) / p
    c_repr = r.numerator if r.denominator == 1 else None
    if c_repr is None or not a <= c_repr <= b:
        return "bad", c_repr, None, None, False  # not a shortest candidate
    on_edge = c_repr * p in (lo, hi)
    below = math.floor(X / p)
    near = [c for c in (below, below + 1) if a <= c <= b]
    dist = {c: abs(c * p - X) for c in near}
    best = min(dist.values())
    closest = [c for c in near if dist[c] == best]
    if len(closest) == 2:
        return "tie", c_repr, closest[0], closest[1], on_edge
    kind = "ok" if c_repr == closest[0] else "bad"
    return kind, c_repr, closest[0], None, on_edge


def targeted(rng, samples):
    for q in range(-80, 1):
        for v in range(0, 53):
            lo, hi = 1 << (52 - v), 1 << (53 - v)
            for _ in range(samples if hi - lo > 1 else 1):
                o = rng.randrange(lo, hi) | 1 if hi - lo > 1 else 1
                yield math.ldexp(o << v, q)


def midpoints():
    for k in range(-30, 300):
        p = Fraction(10) ** k
        for d in range(1, 1000):
            if d % 10 == 0:
                continue
            v = d * p
            x = float(v)    # correctly rounded, ties to even
            if x == 0 or math.isinf(x):
                continue
            m, q, narrow_below = fields(x)
            gap = Fraction(2) ** (q - 1)
            if v == Fraction(x) + gap or v == Fraction(x) - (
                    gap / 2 if narrow_below else gap):
                yield x


def randoms(rng, n):
    while n:
        x = struct.unpack("<d", struct.pack("<Q", rng.getrandbits(64)))[0]
        x = abs(x)
        if math.isfinite(x) and x > 0:
            n -= 1
            yield x


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--samples", type=int, default=40,
                    help="floats per (binade, v) pair in the targeted family")
    ap.add_argument("--random", type=int, default=200000)
    ap.add_argument("--seed", type=int, default=20261127)
    args = ap.parse_args()
    rng = random.Random(args.seed)

    print(f"tie_cases: Python {sys.version.split()[0]} "
          f"({sys.version.split('(')[1].split(',')[0]}), seed {args.seed}")
    print(f"{'family':<9} {'floats':>8} {'ties':>8} {'->even':>8} "
          f"{'->odd':>6} {'closest':>8} {'on_edge':>8} {'bad':>4}")
    failures = 0
    examples = {}   # binade q -> first tie seen there
    families = [("targeted", targeted(rng, args.samples)),
                ("midpoint", midpoints()),
                ("random", randoms(rng, args.random))]
    for name, xs in families:
        n = ties = even = odd = ok = edge = bad = 0
        for x in xs:
            n += 1
            kind, c, c1, c2, on_edge = classify(x)
            edge += on_edge
            if kind == "tie":
                ties += 1
                if c % 2 == 0:
                    even += 1
                else:
                    odd += 1
                examples.setdefault(fields(x)[1], (x, c1, c2))
            elif kind == "ok":
                ok += 1
            else:
                bad += 1
                if bad <= 5:
                    print(f"  BAD {name}: x={x!r} hex={x.hex()} c_repr={c} best={c1}")
        failures += odd + bad
        print(f"{name:<9} {n:>8} {ties:>8} {even:>8} {odd:>6} {ok:>8} "
              f"{edge:>8} {bad:>4}")

    if examples:
        qs = sorted(examples)
        print(f"ties seen in {len(qs)} binades, q = {qs[0]} .. {qs[-1]} "
              f"(x = m * 2^q, 2^52 <= m < 2^53)")
        for q in sorted({qs[0], qs[len(qs) // 2], qs[-1]}):
            x, c1, c2 = examples[q]
            print(f"  q = {q}: x = {x.hex()} = {Fraction(x)}, both "
                  f"...{str(c1)[-3:]} and ...{str(c2)[-3:]} round trip, "
                  f"repr gives {x!r}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
