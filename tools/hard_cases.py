"""Hardest binary64 inputs for decimal printing, found by exact search.

Writes the structured "hard cases" list for the differential drivers
(docs/TESTING.md, Structured inputs):

    python3 -I tools/hard_cases.py > build/hard_cases.txt
    python3 -I tools/hard_cases.py --selftest     # search against brute force

Harness/test code, not the implementation: no Lean twin. Standard library
only, exact integer arithmetic throughout (no floats in any decision).

What "hard" means
-----------------
Write a positive double as v = m * 2^q: 2^52 <= m < 2^53 and -1074 <= q <= 971
for normals, q = -1074 and 1 <= m < 2^52 for subnormals. Subnormals are split
by bit length into 52 ranges 2^j <= m < 2^(j+1), so there are 2098 ranges,
called binades below, each with a fixed q and a fixed number of bits.

Rounding at the decimal place 10^k is hard when an exact quantity lands
extremely close to a rounding boundary:

  mode 2 (n significant digits, n = 1..18).  Within a binade, take the m
      for which v lies in one decade [10^E, 10^(E+1)), so the last kept
      digit is at k = E - n + 1. The boundary is frac(v / 10^k) = 1/2.
  mode 3 (p places after the point, ndigits = p, -308 <= p <= 323).  The
      same boundary with k = -p fixed over the whole binade. p is taken
      wherever the result has n_eff = E + 1 + p = 0..18 digits for some m in
      the binade (so n_eff = 19 can occur in the upper decade of a binade
      that crosses a power of ten); n_eff = 0 is the boundary between ""
      and "1".
  mode 0 (shortest).  The round trip interval of v ends at the midpoints
      (2m + 1) * 2^(q - 1) (upper) and (2m - 1) * 2^(q - 1) (lower; at a
      power of two the lower one is (4m - 1) * 2^(q - 2), which is the upper
      midpoint of the largest double of the binade below, so it is covered).
      The boundary is a midpoint lying on a decimal D = c * 10^j with at
      most n digits, j = E - n + 1, n = 1..17, E the decade of the midpoint.
      A midpoint just above D puts D just inside the interval of the double
      below it and just outside the interval of the double above it, and so
      on; a midpoint exactly on D is decided by the even rule (the interval
      is closed iff m is even).

The search
----------
In every case the quantity is linear in m modulo 1: v / 10^k = m * A / B and
midpoint / 10^j = (2m + 1) * A / B, with A / B = 2^q / 10^k (resp.
2^(q-1) / 10^j) in lowest terms. So "the m in [mlo, mhi] nearest the
boundary from above" is

    min over 0 <= x < N of (a * x + b) mod B,

for a suitable a and b, and "from below" is the same with a and b negated.
This is the modular minimisation that V. Paxson, "A Program for Testing
IEEE Decimal-Binary Conversion" (1991), solves per exponent with continued
fractions to find the inputs that need the most precision; Russ Cox's
modfirst (the least m with m * c mod M in a range) answers the same
question. `minmod` below solves it exactly by a Euclid-like recursion: the
minimum of (a x + b) mod B is reached at x = 0, at the last x, or just after
(or just before) a wrap past a multiple of B, and the values there form the
same problem modulo a or B - a, which is at most B / 2. Each level halves B
or more and about halves N, so there are at most about log2(N) <= 53 levels,
however large B is (up to 2^768 here).

Exact ties have a closed form: m * A = B / 2 (mod B) means m = B / 2 (mod B)
for even B (A is then odd), and (2m + 1) * A = 0 (mod B) means
m = (B - 1) / 2 (mod B) for odd B. Consecutive solutions alternate the
parity of the last kept digit (resp. of m), so the first two and last two in
the binade are listed.

For each (binade, decade, n) the output has the nearest m above the
boundary, the nearest below, and up to four exact ties; in mode 0 both
doubles next to each chosen midpoint. Mode 3 keeps only the nearer of the
two sides per (binade, p), plus the ties, except at n_eff = 0, which mode 2
has no counterpart for. When the optimum has n_eff = 1..18 it is one of
mode 2's per-decade optima at the same place k (n = E + 1 + p), so the
other side is already in the file, as a mode 2 line; a driver can also run
mode 2 lines in mode 3 at p = n - 1 - E. A near miss is kept only when it
lies within one ulp of the boundary and |d| < 2^-8 (d defined below); the
problems that fail this have no hard input at all: a sliver of a binade cut
by a power of ten, a subnormal range with few bits, or a rounding place
below the last bit. The output is deterministic: every choice is the
smallest m attaining the minimum.

Output
------
One case per line, `HEXBITS MODE NDIGITS  # kind n=N k=K d=D`:

  HEXBITS  the 64-bit pattern of the positive double, 0x + 16 hex digits.
  MODE     0, 2 or 3, the _Py_dg_dtoa mode; NDIGITS its ndigits argument
           (0 for mode 0, n for mode 2, p for mode 3).
  kind     modes 2, 3: above, below (v / 10^k just above or below the
           half), tie (exactly on it).
           mode 0: hi-in, hi-out, hi-on, lo-in, lo-out, lo-on: the
           decimal D is just inside, just outside, or exactly on the upper
           (hi) or lower (lo) end of the round trip interval of this double.
  n        digits: mode 2 the requested n; mode 3 the digits E + 1 + p the
           result has before any carry; mode 0 the most digits D can have.
  k        the decimal place of the boundary: v is rounded to a multiple of
           10^k (modes 2, 3), D is a multiple of 10^k (mode 0).
  d        the signed distance in units of 10^k, rounded to 7 digits:
           frac(v / 10^k) - 1/2 for modes 2 and 3, (midpoint - D) / 10^k
           for mode 0. 0 means an exact tie or an exact hit.

The inputs are positive; the drivers may also run their negations.
"""

import argparse
import datetime
import math
import multiprocessing
import random
import sys
import time
from fractions import Fraction

MANT = 1 << 52          # 2^52, the hidden bit
QMIN, QMAX = -1074, 971
N2 = range(1, 19)       # mode 2: n = 1..18
N3 = range(0, 19)       # mode 3: n_eff = 0..18
N0 = range(1, 18)       # mode 0: n = 1..17
PMIN, PMAX = -308, 323  # mode 3: round()'s range, NDIGITS_MIN..NDIGITS_MAX
KEEP = Fraction(1, 256)  # keep a near miss when |d| < 2^-8


def minmod(n, M, a, b):
    """(min over 0 <= x < n of (a*x + b) mod M, the smallest x attaining it).

    Requires n >= 1 and M >= 1. Exact; depth about log2(n)."""
    a %= M
    b %= M
    if a == 0:
        return b, 0
    if n <= 8:
        best, bx = b, 0
        for x in range(1, n):
            v = (a * x + b) % M
            if v < best:
                best, bx = v, x
        return best, bx
    if 2 * a <= M:
        # Increasing runs. Run j >= 1 starts at x_j = ceil((j*M - b) / a)
        # with value (b - j*M) mod a; runs j = 1..J start before n.
        best, bx = b, 0
        J = (a * (n - 1) + b) // M
        if J:
            v, j = minmod(J, a, -M, b - M)     # j = (run index) - 1
            if v < best:
                best, bx = v, ((j + 1) * M - b + a - 1) // a
        return best, bx
    # Decreasing runs, f(x) = (b - c*x) mod M with c = M - a < M / 2. Run j
    # >= 0 ends at x_j = (b + j*M) // c with value (b + j*M) mod c; runs
    # j < J end before n. The cut last run has its minimum at x = n - 1.
    c = M - a
    best, bx = (b - c * (n - 1)) % M, n - 1
    if n * c > b:
        J = (n * c - b + M - 1) // M
        v, j = minmod(J, c, M, b)
        x = (b + j * M) // c
        if v < best or (v == best and x < bx):
            best, bx = v, x
    return best, bx


def ratio(q, k):
    """(A, B) coprime with A / B = 2^q / 10^k = 2^(q-k) * 5^(-k)."""
    A, B = 1, 1
    if k >= 0:
        B = 5 ** k
    else:
        A = 5 ** -k
    if q >= k:
        A <<= q - k
    else:
        B <<= k - q
    return A, B


def residues(r0, B, lo, hi):
    """The first two and last two m in [lo, hi] with m = r0 (mod B)."""
    first = lo + (r0 - lo) % B
    last = hi - (hi - r0) % B
    return sorted({m for m in (first, first + B, last - B, last)
                   if lo <= m <= hi})


def fixed_cases(q, lo, hi, k, nearer=False):
    """Modes 2 and 3: m in [lo, hi] with frac(m * 2^q / 10^k) nearest 1/2.

    Returns [(kind, m, d)] with d = frac - 1/2 as a Fraction: the nearest
    above, the nearest below (only the nearer of the two if `nearer`), and
    the exact ties."""
    A, B = ratio(q, k)
    if B == 1:
        return []                                # v / 10^k is an integer
    n = hi - lo + 1
    near = []
    keep = min(KEEP, Fraction(A, B))             # 2^-8, and one ulp 2^q
    T = B // 2 + 1                               # smallest r above B/2
    v, x = minmod(n, B, A, A * lo - T)           # r - T, r = m*A mod B
    if v < B - T:
        d = Fraction(2 * (T + v) - B, 2 * B)
        if d < keep:
            near.append(("above", lo + x, d))
    T = (B + 1) // 2 - 1                         # largest r below B/2
    v, x = minmod(n, B, -A, T - A * lo)          # T - r
    if v <= T:
        d = Fraction(2 * (T - v) - B, 2 * B)
        if -d < keep:
            near.append(("below", lo + x, d))
    if nearer and near:
        near = [min(near, key=lambda c: abs(c[2]))]
    if B % 2 == 0:                               # A odd: m = B/2 (mod B)
        near += [("tie", m, Fraction(0)) for m in residues(B // 2, B, lo, hi)]
    return near


def short_cases(q, lo, hi, j):
    """Mode 0: midpoints (2m + 1) * 2^(q-1), m in [lo, hi], nearest a
    multiple D of 10^j. Yields (side, m, d), d = (midpoint - D) / 10^j."""
    A, B = ratio(q - 1, j)                       # s = (2m + 1) * A mod B
    n = hi - lo + 1
    keep = min(KEEP, Fraction(2 * A, B))         # 2^-8, and one ulp 2^q
    if B > 1:
        v, x = minmod(n, B, 2 * A, 2 * A * lo + A - 1)       # s - 1
        if v + 1 < B and Fraction(v + 1, B) < keep:
            yield "above", lo + x, Fraction(v + 1, B)
        v, x = minmod(n, B, -2 * A, -2 * A * lo - A - 1)     # B - s - 1
        if v + 1 < B and Fraction(v + 1, B) < keep:
            yield "below", lo + x, -Fraction(v + 1, B)
    if B % 2:                                    # (2m + 1) = 0 (mod B)
        for m in residues((B - 1) // 2, B, lo, hi):
            yield "on", m, Fraction(0)


def to_bits(m, q):
    """Bit pattern of m * 2^q, or None if it overflows."""
    while m >= 2 * MANT:
        m >>= 1
        q += 1
    if m >= MANT:
        e = q + 1075
        return None if e > 2046 else e << 52 | (m - MANT)
    assert q == QMIN and m > 0
    return m


def binades():
    """(q, lo, hi): the doubles m * 2^q, lo <= m <= hi, of one bit length."""
    for b in range(52):
        yield QMIN, 1 << b, (2 << b) - 1
    for q in range(QMIN, QMAX + 1):
        yield q, MANT, 2 * MANT - 1


def flog10(x):
    """floor(log10(x)) for a positive Fraction x, exactly."""
    e = math.floor(math.log10(x.numerator) - math.log10(x.denominator))
    while x < Fraction(10) ** e:
        e -= 1
    while x >= Fraction(10) ** (e + 1):
        e += 1
    return e


def decades(alpha, beta, s, lo, hi):
    """(E, lo', hi'): the parts of [lo, hi] on which (alpha*m + beta) * 2^s
    lies in [10^E, 10^(E+1))."""
    scale = Fraction(2) ** s
    e1 = flog10((alpha * lo + beta) * scale)
    e2 = flog10((alpha * hi + beta) * scale)
    for E in range(e1, e2 + 1):
        if E < e2:   # the last m with value < 10^(E+1)
            top = -((beta - Fraction(10) ** (E + 1) / scale) // alpha) - 1
        else:
            top = hi
        if lo <= top:
            yield E, lo, top
        lo = top + 1


def fmt_d(d):
    return "0" if d == 0 else f"{d.numerator / d.denominator:+.6e}"


def binade_cases(args):
    """All output lines for one binade, as (mode, ndigits, bits, n, line)."""
    q, lo, hi = args
    out = []

    def emit(mode, nd, bits, n, kind, k, d):
        if bits is not None:
            out.append((mode, nd, bits, n,
                        f"0x{bits:016X} {mode} {nd}  # {kind} n={n} k={k} "
                        f"d={fmt_d(d)}"))

    # Mode 2, per decade of v.
    for E, a, b in decades(1, 0, q, lo, hi):
        for n in N2:
            k = E - n + 1
            for kind, m, d in fixed_cases(q, a, b, k):
                emit(2, n, to_bits(m, q), n, kind, k, d)

    # Mode 3, over the whole binade for each p; both sides at n_eff = 0.
    ds = [E for E, _, _ in decades(1, 0, q, lo, hi)]
    p0 = N3[0] - 1 - ds[-1]
    for p in range(max(PMIN, p0), min(PMAX, N3[-1] - 1 - ds[0]) + 1):
        for kind, m, d in fixed_cases(q, lo, hi, -p, nearer=p > p0):
            n_eff = flog10(Fraction(m) * Fraction(2) ** q) + 1 + p
            emit(3, p, to_bits(m, q), n_eff, kind, -p, d)

    # Mode 0, per decade of the upper midpoint.
    for E, a, b in decades(2, 1, q - 1, lo, hi):
        for n in N0:
            j = E - n + 1
            for side, m, d in short_cases(q, a, b, j):
                # The midpoint is the upper end for m, the lower for m + 1.
                hi_kind = {"above": "hi-in", "below": "hi-out",
                           "on": "hi-on"}[side]
                lo_kind = {"above": "lo-out", "below": "lo-in",
                           "on": "lo-on"}[side]
                emit(0, 0, to_bits(m, q), n, hi_kind, j, d)
                emit(0, 0, to_bits(m + 1, q), n, lo_kind, j, d)
    return out


def selftest(seed):
    """minmod and the case finders against brute force."""
    rng = random.Random(seed)
    for _ in range(20000):
        M = rng.randrange(1, 1 << rng.randrange(1, 40))
        n = rng.randrange(1, 3000)
        a, b = rng.randrange(-M, 2 * M), rng.randrange(-M, 2 * M)
        want = min(((a * x + b) % M, x) for x in range(n))
        got = minmod(n, M, a, b)
        assert got == want, (n, M, a, b, got, want)
    print("minmod: 20000 random problems agree with brute force")

    # Real (q, k) pairs on random windows of 2000 m, against brute force.
    checked = 0
    for _ in range(400):
        q = rng.randrange(QMIN, QMAX + 1)
        lo = rng.randrange(MANT, 2 * MANT - 2000)
        hi = lo + 1999
        E = flog10(Fraction(lo) * Fraction(2) ** q)
        k = E - rng.choice(list(N2)) + 1
        ulp = Fraction(2) ** q / Fraction(10) ** k     # in units of 10^k
        for finder, value in (
                (fixed_cases, lambda m: Fraction(m) * Fraction(2) ** q),
                (short_cases,
                 lambda m: Fraction(2 * m + 1) * Fraction(2) ** (q - 1))):
            got = {kind: (m, d) for kind, m, d in finder(q, lo, hi, k)
                   if kind not in ("tie", "on")}
            ds = []
            for m in range(lo, hi + 1):
                y = value(m) / Fraction(10) ** k
                if finder is fixed_cases:
                    ds.append((y - math.floor(y) - Fraction(1, 2), m))
                else:
                    ds.append((y - round(y), m))
            for kind, sign in (("above", 1), ("below", -1)):
                cand = [(sign * d, m) for d, m in ds if sign * d > 0]
                want = None
                if cand:
                    d, m = min(cand)
                    if d < min(KEEP, ulp):
                        want = (m, sign * d)
                assert got.get(kind) == want, (finder, q, lo, k, kind)
                checked += want is not None
    print(f"fixed_cases, short_cases: 1600 windows agree with brute force "
          f"({checked} nearest cases kept)")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--jobs", type=int, default=0,
                    help="worker processes (default: all cores)")
    ap.add_argument("--date", default=datetime.date.today().isoformat(),
                    help="date for the header (default: today)")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--seed", type=int, default=20261127)
    args = ap.parse_args()
    if args.selftest:
        return selftest(args.seed)

    t0 = time.monotonic()
    jobs = args.jobs or multiprocessing.cpu_count()
    with multiprocessing.Pool(jobs) as pool:
        parts = pool.map(binade_cases, list(binades()), chunksize=4)
    seen, rows = set(), []
    for row in sorted(r for part in parts for r in part):
        key = row[:3]               # (mode, ndigits, bits)
        if key not in seen:         # keep the smallest n, sorted first
            seen.add(key)
            rows.append(row)
    elapsed = time.monotonic() - t0

    counts = {}
    for mode, _, _, _, line in rows:
        kind = line.split("# ")[1].split()[0]
        counts[mode, kind] = counts.get((mode, kind), 0) + 1
    w = sys.stdout.write
    w("# Hardest binary64 inputs for decimal printing: exact search.\n")
    w(f"# Generated {args.date} by: python3 -I tools/hard_cases.py "
      "> build/hard_cases.txt\n")
    w(f"# Python {sys.version.split()[0]}, {len(rows)} cases; the lines "
      "are deterministic.\n")
    w("# Method, kinds and fields: see the docstring of "
      "tools/hard_cases.py (after Paxson 1991).\n")
    w("# Format: HEXBITS MODE NDIGITS  # kind n=DIGITS k=PLACE "
      "d=DISTANCE (units of 10^k; 0 = exact)\n")
    w("# Positive doubles only; negate for the other sign.\n")
    for (mode, kind), c in sorted(counts.items()):
        w(f"#   mode {mode} {kind:<7} {c:>7}\n")
    for row in rows:
        w(row[4] + "\n")
    print(f"hard_cases: {len(rows)} cases in {elapsed:.1f} s on {jobs} "
          "processes", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
