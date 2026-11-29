/* c/uscale.c: the digits of _Py_dg_dtoa in modes 0, 2 and 3, from Russ Cox's
 * uscale algorithm (docs/ARCHITECTURE.md, "The three paths").
 *
 *   mode 0      uscale_dtoa_short: Short, the shortest round-trip digits
 *   modes 2, 3  uscale_dtoa_fixed. Mode 2: FixedWidth up to 18 digits, the
 *               exact path with fixed-size integers beyond. Mode 3: one
 *               uscale call when its shift is in range, the exact path
 *               otherwise, with no decimal exponent
 *
 * Written from the Lean definitions, not from Go's or the Ruby PR's code
 * (D-04): lean/Uscale/Twins.lean and the files it imports. Each function
 * names its Lean twin and the theorem that covers it, and follows the twin
 * step by step. The Lean proves the algorithm; nothing proves that this C
 * implements it (README.md). The ties are a shared generated table
 * (uscale_pow10.h), the same structure step by step, and differential
 * testing, against dtoa.c (harness/diffcheck.c) and against the Lean twins
 * themselves (tests/lean_twin_check.c, tools/LeanTwinDump.lean).
 *
 * Where the C must differ from its twin, its comment says so. Three kinds
 * of difference recur:
 * - Words. The twins compute on N and Z, the C on uint64_t and int. Each
 *   comment gives the ranges on which the two agree: nothing wraps around
 *   except where the twin wraps too (sub64).
 * - Floor division. The twins' / on Z by 2^k is floor division. C11's /
 *   truncates, and >> of a negative int is implementation-defined, so the C
 *   calls floor_div_pow2.
 * - Big integers. The exact path's naturals are arrays of 32-bit limbs on
 *   the stack, with a capacity check that the 2560-bit bound
 *   (Uscale.exact_calls_fit) says never fails.
 *
 * C rules (docs/ARCHITECTURE.md#rules-for-the-c): C11, PEP 7, no heap, no
 * global mutable state, and no floating point after the bits of x are read.
 */
#include <assert.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "uscale.h"
#include "uscale_mul.h"
#include "uscale_pow10.h"

/* binary64 is 64 bits wide, and int is 32 bits: the exponent arithmetic
   below is sized for it, and dtoa.c's ndigits clamp INT_MAX - 1024 is then
   Uscale.clampNdigits's 2^31 - 1 - 1024. A C89 form of the checks, since
   MSVC compiles CPython without /std:c11, and _Static_assert needs it. */
typedef char uscale_double_is_64_bits[sizeof(double) == 8 ? 1 : -1];
typedef char uscale_int_is_32_bits[INT_MAX == 2147483647 ? 1 : -1];


/* ---- 1. Helpers for N and Z ------------------------------------------- */

/* Lean twin: x / 2 ^ k on Z, as lean/Uscale/Logs.lean writes it (core's
 *   Int division, floor division for a positive divisor)
 * Covered by: Uscale.ediv_two_pow_eq_floor, x / 2^k = floor(x / 2^k)
 *
 * Differs in form: C11's / truncates toward zero, and >> of a negative int
 * is implementation-defined (C11 6.5.7p5), so the truncated quotient is
 * lowered by one when the remainder is negative. 0 <= k <= 30. */
static int
floor_div_pow2(int x, int k)
{
    int d = 1 << k;
    int q = x / d;

    return x % d < 0 ? q - 1 : q;
}

/* Lean twin: Int.toNat (core), max(x, 0)
 * Covered by: none needed, core's definition. */
static unsigned int
to_nat(int x)
{
    return x > 0 ? (unsigned int)x : 0;
}

/* Lean twin: Nat.size (Mathlib), the bit length of m, which
 *   lean/Uscale/Unpack.lean uses for Go's bits.Len64
 * Covered by: none needed, Nat.size is the definition the proofs use
 *   (Uscale.unpack64_subnormal, Uscale.size_mant_le).
 *
 * Binary search: each step keeps n + (bit length of m) unchanged, and ends
 * with m = 0 or m = 1. */
static int
bit_length64(uint64_t m)
{
    int n = 0;

    if (m >> 32 != 0) {
        m >>= 32;
        n += 32;
    }
    if (m >> 16 != 0) {
        m >>= 16;
        n += 16;
    }
    if (m >> 8 != 0) {
        m >>= 8;
        n += 8;
    }
    if (m >> 4 != 0) {
        m >>= 4;
        n += 4;
    }
    if (m >> 2 != 0) {
        m >>= 2;
        n += 2;
    }
    if (m >> 1 != 0) {
        m >>= 1;
        n += 1;
    }
    return n + (int)m;
}

/* Lean twin: 10 ^ n on N, as fixed_width writes it
 * Covered by: none needed, the power itself. 0 <= n <= 19, so that 10^n
 * < 2^64. */
static uint64_t
pow10_u64(int n)
{
    uint64_t r = 1;

    assert(0 <= n && n <= 19);
    for (int i = 0; i < n; i++) {
        r *= 10;
    }
    return r;
}


/* ---- 2. The fields of a binary64 pattern (lean/Uscale/Spec.lean) ------ */

/* Lean twin: Uscale.expField (lean/Uscale/Spec.lean), b / 2^52 % 2^11
 * Covered by: none needed, a definition of the specification. */
static int
exp_field(uint64_t b)
{
    return (int)(b >> 52 & 0x7ff);
}

/* Lean twin: Uscale.fracField (lean/Uscale/Spec.lean), b % 2^52
 * Covered by: none needed, a definition of the specification. */
static uint64_t
frac_field(uint64_t b)
{
    return b & ((UINT64_C(1) << 52) - 1);
}

/* Lean twin: Uscale.mant (lean/Uscale/Spec.lean)
 * Covered by: none needed, a definition of the specification. */
static uint64_t
mant(uint64_t b)
{
    return exp_field(b) == 0 ? frac_field(b)
                             : (UINT64_C(1) << 52) + frac_field(b);
}

/* Lean twin: Uscale.expo (lean/Uscale/Spec.lean)
 * Covered by: none needed, a definition of the specification. */
static int
expo(uint64_t b)
{
    return exp_field(b) == 0 ? -1074 : exp_field(b) - 1075;
}


/* ---- 3. Cox's logarithms (lean/Uscale/Logs.lean) ---------------------- */

/* Lean twin: Uscale.log10_pow2 (lean/Uscale/Logs.lean),
 *   x * 78913 / 2^18 = floor(x * log10(2))
 * Covered by: Uscale.log10_pow2_eq, for |x| <= 1650.
 * The callers pass x in [-1074, 1023], so |x * 78913| < 2^27. */
static int
log10_pow2(int x)
{
    return floor_div_pow2(x * 78913, 18);
}

/* Lean twin: Uscale.log2_pow10 (lean/Uscale/Logs.lean),
 *   x * 108853 / 2^15 = floor(x * log2(10))
 * Covered by: Uscale.log2_pow10_eq, for |x| <= 642, and
 *   Uscale.pe_eq_log2_pow10, pe p = log2_pow10 p - 127.
 * The callers pass p in [-309, 341]: |p * 108853| < 2^26. */
static int
log2_pow10(int x)
{
    return floor_div_pow2(x * 108853, 15);
}

/* Lean twin: Uscale.skewed (lean/Uscale/Logs.lean),
 *   (e * 631305 - 261663) / 2^21 = floor(log10(3/4 * 2^e))
 * Covered by: Uscale.skewed_eq, for |e| <= 2936.
 * Short passes e in [-1073, 971]: |e * 631305 - 261663| < 2^30. */
static int
skewed(int e)
{
    return floor_div_pow2(e * 631305 - 261663, 21);
}


/* ---- 4. unpack64 (lean/Uscale/Unpack.lean) ---------------------------- */

/* Lean twin: Uscale.unpack64 (lean/Uscale/Unpack.lean)
 * Covered by: Uscale.unpack64_correct (m * 2^e = |x|, 2^63 <= m < 2^64),
 *   Uscale.unpack64_normal, Uscale.unpack64_subnormal.
 *
 * Reads the pattern b of a double as m * 2^e, m normalized to 64 bits; the
 * masks drop the sign bit. Differs from the twin at b = 0 (and -0) only,
 * which the callers never pass: there s would be 64, and m << 64 is
 * undefined in C, while the twin gives 0. */
static void
unpack64(uint64_t b, uint64_t *mp, int *ep)
{
    const int shift = 64 - 53;
    const int min_exp = -(1074 + shift);
    uint64_t m = UINT64_C(1) << 63
                 | (b & ((UINT64_C(1) << 52) - 1)) << shift;
    int e = (int)(b >> 52 & ((UINT64_C(1) << shift) - 1));

    if (e == 0) {
        int s;

        m &= (UINT64_C(1) << 63) - 1;
        assert(m != 0);
        s = 64 - bit_length64(m);
        *mp = m << s;
        *ep = min_exp - s;
        return;
    }
    *mp = m;
    *ep = (e - 1) + min_exp;
}


/* ---- 5. The fast uscale (lean/Uscale/Fast.lean) ----------------------- */

/* Lean twin: Uscale.Scaler (lean/Uscale/Fast.lean): the table entry
 * pm = hi * 2^64 - lo for 10^p, and the shift s. */
struct uscale_scaler {
    uint64_t hi;
    uint64_t lo;
    int s;
};

/* Lean twin: the pair (hi, lo) that Uscale.pow10_entry returns
 * (lean/Uscale/PackedTable.lean): the table entry pm = hi * 2^64 - lo. */
struct uscale_pm {
    uint64_t hi;
    uint64_t lo;
};

/* Lean twin: Uscale.pow10_entry (lean/Uscale/PackedTable.lean): the small
 *   powers are its first branch, the rest is Uscale.pow10_rebuild, and the
 *   read of the correction is Uscale.fixRead.
 * Covered by: Uscale.pow10_entry_eq, which gives {pmHi p, pmLo p}, the
 *   entry for 10^p in Cox's form (lean/Uscale/FastTable.lean), for
 *   -308 <= p <= 341 and lp = log2_pow10 p; Uscale.packShift_range, every
 *   shift
 *   count below is in [0, 63].
 *
 * The packed table (uscale_pow10.h) holds one entry in 16, so the
 * entry for 10^p is rebuilt:
 * - 0 <= p <= 27: 10^p = 5^p * 2^p with 5^p < 2^63, so
 *   pm = 5^p * 2^(127 - (lp - p)) is a multiple of 2^64: hi is 5^p shifted
 *   left by 63 - (lp - p), and lo = 0. This keeps the most common p as fast
 *   as a table read.
 * - Otherwise, with i = p - USCALE_POW10_MIN and r = i % 16, the base
 *   entry pm(p - r) times 5^r, a 192-bit product (w2, w1, w0), shifted
 *   right by t = lp - log2_pow10(p - r) - r, is within one of pm(p), and the
 *   2-bit correction c in the table gives pm(p) = floor + c - 1, added to
 *   (hi, lo) as fix = c - 1 mod 2^64. Then hi rounds the high word up when
 *   the low word is not zero, and lo = -low word mod 2^64. */
static struct uscale_pm
pow10_entry(int p, int lp)
{
    struct uscale_pm pm;
    unsigned int i, r;
    int t;
    uint64_t f, fix, w0, w1, w2, carry, hi, lo;

    assert(USCALE_POW10_MIN <= p && p <= USCALE_POW10_MAX);
    if (0 <= p && p <= 27) {
        pm.hi = uscale_pow5[p] << (63 - (lp - p));
        pm.lo = 0;
        return pm;
    }
    i = (unsigned int)(p - USCALE_POW10_MIN);
    r = i % USCALE_POW10_STEP;
    t = lp - log2_pow10(p - (int)r) - (int)r;
    f = uscale_pow5[r];
    fix = (uscale_pow10_fix[i / 32] >> (i % 32 * 2) & 3) - 1;
    w2 = uscale_mul64(uscale_pow10_base[i / USCALE_POW10_STEP][0], f, &w1);
    carry = uscale_mul64(uscale_pow10_base[i / USCALE_POW10_STEP][1], f, &w0);
    w1 += carry;
    w2 += w1 < carry;
    assert(0 <= t && t <= 63);
    /* (w2, w1, w0) >> t. Shifting by 63 - t, then by 1, is defined for
       t = 0 too. */
    hi = w2 << (63 - t) << 1 | w1 >> t;
    lo = w1 << (63 - t) << 1 | w0 >> t;
    lo += fix;
    hi += (uint64_t)(lo < fix) - (fix >> 63);
    pm.hi = hi + (lo != 0);
    pm.lo = 0 - lo;
    return pm;
}

/* Lean twin: Uscale.prescale (lean/Uscale/Fast.lean),
 *   prescale e p lp = <pmHi p, pmLo p, -(e + lp + 3)>
 * Covered by: Uscale.uscale_correct_of_shiftOk (lean/Uscale/FastRange.lean),
 *   with lp = log2_pow10 p; the entry {pmHi p, pmLo p} is pow10_entry's,
 *   by Uscale.pow10_entry_eq (lean/Uscale/PackedTable.lean).
 *
 * -308 <= p <= 341, the table's range, for every p that Short and
 * FixedWidth make (Uscale.short_shiftOk_normal, _skewed, _subnormal,
 * Uscale.fixed_shiftOk), and mode 3 calls it only for -309 <= p <= 341 with
 * 1 <= s <= 63, which rules out -309 (dtoa_mode3), so p is in the table. */
static struct uscale_scaler
prescale(int e, int p, int lp)
{
    struct uscale_scaler c;
    struct uscale_pm pm = pow10_entry(p, lp);

    c.hi = pm.hi;
    c.lo = pm.lo;
    c.s = -(e + lp + 3);
    return c;
}

/* Lean twin: Uscale.uscale (lean/Uscale/Fast.lean), Cox's optimized uscale
 * Covered by: Uscale.uscale_correct_of_shiftOk (lean/Uscale/FastRange.lean):
 *   for 2^62 <= x < 2^64 with 2^9 | x, it is the exact unrounded value
 *   <x * 2^e * 10^p>; the shiftOk checks there give 1 <= s <= 63 for every
 *   e and p that Short and FixedWidth use, and mode 3 tests 1 <= s <= 63
 *   itself before it calls uscale (Uscale.dtoa_mode3_fast).
 *
 * The twin's (c.s % 64).toNat and c.s.toNat are both s for s in [1, 63];
 * the C writes c.s & 63 and c.s. sub64 is uint64_t subtraction, which
 * wraps the same way. */
static uint64_t
uscale(uint64_t x, struct uscale_scaler c)
{
    uint64_t mid;
    uint64_t hi = uscale_mul64(x, c.hi, &mid);

    assert(1 <= c.s && c.s <= 63);
    if ((hi & ((UINT64_C(1) << (c.s & 63)) - 1)) == 0) {
        uint64_t lo2;
        uint64_t mid2 = uscale_mul64(x, c.lo, &lo2);
        uint64_t sticky = mid - mid2 > 1 ? 1 : 0;

        hi -= mid < mid2 ? 1 : 0;
        return hi >> c.s | sticky;
    }
    return hi >> c.s | 1;
}


/* ---- 6. Unrounded numbers (lean/Uscale/UnroundedOps.lean) ------------- */

/* An unrounded number u = <z> = 2 floor(2z) + [2z not an integer]: the
 * integer part of z, the 1/2 bit and a sticky bit. Every u here comes from
 * uscale with s >= 1, so u < 2^63 and u + 3 cannot wrap. */

/* Lean twin: Uscale.u_floor (lean/Uscale/UnroundedOps.lean), (u + 0) >> 2
 * Covered by: Uscale.u_floor_unrounded, floor(z). */
static uint64_t
u_floor(uint64_t u)
{
    return (u + 0) >> 2;
}

/* Lean twin: Uscale.u_round (lean/Uscale/UnroundedOps.lean),
 *   (u + 1 + ((u >> 2) & 1)) >> 2
 * Covered by: Uscale.u_round_unrounded, z rounded half to even. */
static uint64_t
u_round(uint64_t u)
{
    return (u + 1 + ((u >> 2) & 1)) >> 2;
}

/* Lean twin: Uscale.u_ceil (lean/Uscale/UnroundedOps.lean), (u + 3) >> 2
 * Covered by: Uscale.u_ceil_unrounded, ceil(z). */
static uint64_t
u_ceil(uint64_t u)
{
    return (u + 3) >> 2;
}

/* Lean twin: Uscale.u_nudge (lean/Uscale/UnroundedOps.lean),
 *   ((u : Z) + delta).toNat
 * Covered by: Uscale.u_ceil_nudge_unrounded, Uscale.u_floor_nudge_unrounded.
 *
 * delta is -1, 0 or 1 (Short's odd bit). Like the twin, and unlike Go,
 * u = 0 nudged down gives 0 rather than wrapping. */
static uint64_t
u_nudge(uint64_t u, int delta)
{
    assert(-1 <= delta && delta <= 1);
    if (delta < 0) {
        return u == 0 ? 0 : u - 1;
    }
    return u + (uint64_t)delta;
}

/* Lean twin: Uscale.u_div (lean/Uscale/UnroundedOps.lean),
 *   (u / d) | (u & 1) | (u % d != 0)
 * Covered by: Uscale.u_div_unrounded, <z / d> for d >= 1. */
static uint64_t
u_div(uint64_t u, uint64_t d)
{
    return (u / d) | (u & 1) | (u % d != 0 ? 1 : 0);
}


/* ---- 7. Cox's trimZeros (lean/Uscale/UnroundedOps.lean) --------------- */

/* d * 10^k: the twins' pairs N x Z. d < 2^64 everywhere it is used. */
struct uscale_dk {
    uint64_t d;
    int k;
};

/* Lean twin: Uscale.trimInv5 and Uscale.trimDiv10
 *   (lean/Uscale/TrimWord.lean): 5^-n mod 2^64, which exists since 5^n is
 *   odd, and (2^64 - 1) / 10^n, for the n that trim_step and trim_zeros
 *   use, 1, 2, 4 and 8. The other entries are not used.
 * Covered by: Uscale.trim_test, which checks the four pairs. */
static const uint64_t uscale_inv5[9] = {
    0, 0xcccccccccccccccdu, 0x8f5c28f5c28f5c29u, 0, 0xd288ce703afb7e91u,
    0, 0, 0, 0xc767074b22e90e21u,
};
static const uint64_t uscale_div10[9] = {
    0, 0x1999999999999999u, 0x28f5c28f5c28f5cu, 0, 0x68db8bac710cbu,
    0, 0, 0, 0x2af31dc461u,
};

/* Lean twin: Uscale.trim_step_word (lean/Uscale/TrimWord.lean)
 * Covered by: Uscale.trim_step_word_eq: it is Uscale.trim_step
 *   (lean/Uscale/UnroundedOps.lean) for d < 2^64, so
 *   Uscale.trim_step_spec holds (value kept, d stays positive).
 * n is 1, 2, 4 or 8.
 *
 * q is d * 5^-n mod 2^64 rotated right by n. Uscale.trim_test: 10^n
 * divides d exactly when q <= (2^64 - 1) / 10^n, and q is then d / 10^n.
 * For d = 10^n y the product is 2^n y, which the rotation brings down to
 * y. Otherwise either the product's low n bits are not all zero, and the
 * rotation puts them at the top of q, above the bound, or they are, and
 * q <= the bound would give d = q * 10^n. GCC
 * compiles d % 10^n == 0 to this same test; writing it out lets the
 * quotient be q, with no second multiply. */
static struct uscale_dk
trim_step(int n, struct uscale_dk xp)
{
    uint64_t m = xp.d * uscale_inv5[n];
    uint64_t q = m >> n | m << (64 - n);

    if (q <= uscale_div10[n]) {
        xp.d = q;
        xp.k += n;
    }
    return xp;
}

/* Lean twin: Uscale.trim_zeros_word (lean/Uscale/TrimWord.lean), Cox's
 *   unoptimized trimZeros: cut one zero or return, then cut 8, 4, 2 and 1
 * Covered by: Uscale.trim_zeros_word_eq: it is Uscale.trim_zeros
 *   (lean/Uscale/UnroundedOps.lean) for x < 2^64, so
 *   Uscale.trim_zeros_spec holds, for 0 < x with fewer than 17 trailing
 *   zeros, and Uscale.trim_zeros_twice for fixed_path. The first cut is
 *   trim_step's test for n = 1. */
static struct uscale_dk
trim_zeros(uint64_t x, int p)
{
    struct uscale_dk r;
    uint64_t m = x * uscale_inv5[1];
    uint64_t q = m >> 1 | m << 63;

    r.d = x;
    r.k = p;
    if (q > uscale_div10[1]) {
        return r;
    }
    r.d = q;
    r.k = p + 1;
    return trim_step(1, trim_step(2, trim_step(4, trim_step(8, r))));
}


/* ---- 8. Mode 0: Short (lean/Uscale/Twins.lean) ------------------------ */

/* Lean twin: Uscale.digit_string (lean/Uscale/Digits.lean)
 * Covered by: Uscale.digit_string_eq: it writes digitString d and returns
 *   ndigits d, the specification's (lean/Uscale/Spec.lean);
 *   Uscale.digit_string_length_le: for d < 2^64 at most 20 characters, the
 *   size of digits[].
 *
 * digitString d = (Nat.digits 10 d).reverse.map (48 + .): the decimal digits
 * of d, most significant first, in ASCII. d = 0 gives "", as in Lean. Writes
 * them NUL-terminated into buf, which has room for ndigits d + 1 bytes, and
 * returns how many there are. They are written two per division by 100,
 * from the end of a local array, then copied. */
static int
digit_string(uint64_t d, char *buf)
{
    char digits[20];            /* 2^64 - 1 has 20 decimal digits */
    char *p = digits + 20;
    int n;

    while (d >= 100) {
        uint64_t q = d / 100;
        uint32_t r = (uint32_t)(d - 100 * q);
        uint32_t tens = (r * 103) >> 10;    /* r / 10, for r < 100 */

        *--p = (char)('0' + (r - 10 * tens));
        *--p = (char)('0' + tens);
        d = q;
    }
    if (d >= 10) {
        uint32_t r = (uint32_t)d, tens = (r * 103) >> 10;

        *--p = (char)('0' + (r - 10 * tens));
        *--p = (char)('0' + tens);
    }
    else if (d != 0) {
        *--p = (char)('0' + d);
    }
    n = (int)(digits + 20 - p);
    for (int i = 0; i < n; i++) {
        buf[i] = p[i];
    }
    buf[n] = '\0';
    return n;
}

/* Lean twin: Uscale.dtoa_digits (lean/Uscale/Router23.lean), less the sign,
 *   which the router sets: <digitString r.1, r.2 + ndigits r.1>
 * Covered by: Uscale.encodes_digits (lean/Uscale/Router23.lean).
 *
 * Writes digit_string(r.d) into buf (ndigits r.d + 1 bytes, at most 21) and
 * sets *decpt; returns the number of digits. */
static int
dtoa_digits(struct uscale_dk r, char *buf, int *decpt)
{
    int n = digit_string(r.d, buf);

    *decpt = r.k + n;
    return n;
}

/* Lean twin: Uscale.short_digits (lean/Uscale/Twins.lean), Cox's Short
 * Covered by: Uscale.short_correct (lean/Uscale/TwinsProof.lean), which proves
 *   Uscale.ShortCorrect short_digits (lean/Uscale/Spec.lean); at the exact
 *   level Uscale.short_q_unpack_correct (lean/Uscale/Short.lean).
 *
 * b is the pattern of a positive, finite, nonzero double v. Returns (d, k)
 * with d * 10^k the shortest decimal that reads back as v, the closest of
 * those, the even one on a tie, and d without a trailing zero: 1 to 17
 * digits.
 *
 * The words: m < 2^64 has its low z bits zero (z = 11, or z = 11 + s for a
 * subnormal, s being unpack64's normalizing shift, so 12 <= z <= 63), so
 * mx = m + 2^(z-1) < 2^64, and m >= 2^63 so
 * mn >= 2^63 - 2^62 does not go below zero; the twin's N subtraction never
 * truncates here. */
static struct uscale_dk
short_digits(uint64_t b)
{
    const int min_exp = -1085;
    uint64_t m, mn, mx, odd, dmin, dmax;
    int e, skew, z, p;
    struct uscale_scaler pre;
    struct uscale_dk r;

    unpack64(b, &m, &e);
    skew = m == UINT64_C(1) << 63 && min_exp < e;
    /* z: extra zero bits at the bottom of m; 11 for a 53-bit significand */
    z = skew ? 11 : e < min_exp ? 11 + (min_exp - e) : 11;
    p = skew ? -skewed(e + z) : -log10_pow2(e + z);
    /* min = m - 1/4 * 2^z or m - 1/2 * 2^z, max = m + 1/2 * 2^z */
    mn = skew ? m - (UINT64_C(1) << (z - 2)) : m - (UINT64_C(1) << (z - 1));
    mx = m + (UINT64_C(1) << (z - 1));
    odd = (m >> z) & 1;
    pre = prescale(e, p, log2_pow10(p));
    dmin = u_ceil(u_nudge(uscale(mn, pre), (int)odd));
    dmax = u_floor(u_nudge(uscale(mx, pre), -(int)odd));
    if (dmin <= dmax / 10 * 10) {
        return trim_zeros(dmax / 10, -(p - 1));
    }
    if (dmin < dmax) {
        r.d = u_round(uscale(m, pre));
        r.k = -p;
        return r;
    }
    r.d = dmin;
    r.k = -p;
    return r;
}

/* Lean twin: the finite nonzero case of Uscale.dtoa_mode0
 *   (lean/Uscale/Router.lean), which is Uscale.dtoa b 0 nd
 *   (lean/Uscale/Twins.lean): <digitString d, k + ndigits d> with
 *   (d, k) = short_digits b, b = |x|
 * Covered by: Uscale.dtoa_mode0_correct (lean/Uscale/TwinsProof.lean), from
 *   Uscale.dtoa_mode0_correct_of_short and Uscale.short_correct; it proves
 *   Uscale.DtoaMode0Correct (lean/Uscale/Spec.lean).
 *
 * See uscale.h. x is read only for its bits. With d * 10^k the shortest
 * decimal and n the number of digits of d,
 *   x ~= d * 10^k = 0.d1...dn * 10^(k + n), so decpt = k + n. */
int
uscale_dtoa_short(double x, char *buf, int *decpt)
{
    uint64_t bits;
    struct uscale_dk r;

    memcpy(&bits, &x, sizeof bits);
    /* Positive, finite and nonzero: the router has returned the special
       values and cleared the sign bit already. */
    assert(bits != 0 && bits < UINT64_C(0x7ff0000000000000));
    r = short_digits(bits);
    /* 1 to 17 digits, no trailing zero: IsShortest, so the buffer fits. */
    assert(r.d != 0 && r.d % 10 != 0 && r.d < UINT64_C(100000000000000000));
    return dtoa_digits(r, buf, decpt);
}


/* ---- 9. Modes 2 and 3, n <= 18: FixedWidth (lean/Uscale/Twins.lean) --- */

/* Lean twin: Uscale.fixed_width (lean/Uscale/Twins.lean), Cox's FixedWidth
 * Covered by: Uscale.fixed_correct (lean/Uscale/TwinsProof.lean), which proves
 *   Uscale.FixedCorrect fixed_width (lean/Uscale/Spec.lean); at the exact
 *   level Uscale.fixed_correct_q (lean/Uscale/Fixed.lean).
 *
 * n significant digits of the positive finite pattern b, 1 <= n <= 18,
 * correctly rounded, ties to even: (d, k) with exactly n digits in d.
 * 10^n <= 10^18 < 2^63, and d <= 10^n, so every value fits a uint64_t. */
static struct uscale_dk
fixed_width(uint64_t b, int n)
{
    uint64_t m, u, d;
    int e, p;
    struct uscale_dk r;

    assert(1 <= n && n <= 18);
    unpack64(b, &m, &e);
    p = n - 1 - log10_pow2(e + 63);
    u = uscale(m, prescale(e, p, log2_pow10(p)));
    d = u_round(u);
    if (pow10_u64(n) <= d) {
        r.d = u_round(u_div(u, 10));
        r.k = -(p - 1);
        return r;
    }
    r.d = d;
    r.k = -p;
    return r;
}

/* Lean twin: Uscale.fixed_path (lean/Uscale/Router23.lean) with
 *   fixed = fixed_width: FixedWidth, then trimZeros twice, since at n = 18
 *   FixedWidth can return c * 10^17, with 17 zeros
 * Covered by: Uscale.fixed_path_correct, given Uscale.fixed_correct. */
static struct uscale_dk
fixed_path(uint64_t a, int n)
{
    struct uscale_dk f = fixed_width(a, n);
    struct uscale_dk t = trim_zeros(f.d, f.k);

    return trim_zeros(t.d, t.k);
}


/* ---- 10. Fixed-size naturals for the exact path ----------------------- */

/* The exact path's naturals (lean/Uscale/Exact.lean) have no Lean twin of
 * their own: there they are N, here arrays of 32-bit limbs on the stack.
 * Each function below is the N operation it names, on values below
 * 2^(32 * USCALE_BIG_LIMBS), and fails (returns -1) rather than exceed that.
 * They are tested through the functions that use them: the exact path and
 * the decimal exponent, against the Lean twins (whose N is GMP's) in
 * tests/lean_twin_check.c, and against dtoa.c in harness/diffcheck.c.
 *
 * The capacity: Uscale.exact_calls_fit (mode 2) and
 * Uscale.mode3_fast_exact_fits (mode 3) prove that every numerator and
 * denominator the router builds is below 2^2560 = 80 limbs, and so are the
 * two sides of pow10_le (at most 10^309 * 2^1074 < 2^2101 and
 * (2^53 - 1) * 2^971 * 10^323 < 2^2098). The 81st limb holds 2r < 2 den
 * and q + 1 in div_round_even. 32-bit limbs, rather than the
 * 64-bit words of the fast path, keep every intermediate product and
 * quotient in a uint64_t on any C11 compiler. */
#define USCALE_BIG_LIMBS 81

/* USCALE_COLD marks a function that is rarely called: GCC and Clang then
 * optimize it for size and keep it out of line, as with CPython's
 * _Py_HOT_FUNCTION the other way (Include/pyport.h). It is empty where
 * __has_attribute is missing, as on MSVC; the two #ifs are needed because a
 * compiler without it would reject __has_attribute(cold) in a #if. */
#if defined(__has_attribute)
#  if __has_attribute(cold)
#    define USCALE_COLD __attribute__((cold))
#  endif
#endif
#ifndef USCALE_COLD
#  define USCALE_COLD
#endif

struct uscale_big {
    int n;                          /* limbs in use: w[n - 1] != 0, or
                                       n = 0 for zero */
    uint32_t w[USCALE_BIG_LIMBS];   /* least significant first */
};

/* Lean twin: none, representation only: the same N with its leading zero
 *   limbs dropped
 * Covered by: none needed; tested with the exact path (below). */
static void
big_normalize(struct uscale_big *a)
{
    while (a->n > 0 && a->w[a->n - 1] == 0) {
        a->n--;
    }
}

/* Lean twin: the cast of a word to N
 * Covered by: none needed; tested with the exact path (below). */
static void
big_set_u64(struct uscale_big *a, uint64_t v)
{
    a->w[0] = (uint32_t)v;
    a->w[1] = (uint32_t)(v >> 32);
    a->n = 2;
    big_normalize(a);
}

/* Lean twin: compare on N (core): -1, 0 or 1 as a < b, a = b or a > b
 * Covered by: none needed; tested with the exact path (below). */
static int
big_cmp(const struct uscale_big *a, const struct uscale_big *b)
{
    if (a->n != b->n) {
        return a->n < b->n ? -1 : 1;
    }
    for (int i = a->n - 1; i >= 0; i--) {
        if (a->w[i] != b->w[i]) {
            return a->w[i] < b->w[i] ? -1 : 1;
        }
    }
    return 0;
}

/* Lean twin: a * f on N, f >= 1
 * Covered by: none needed; tested with the exact path (below).
 * Each limb step is at most (2^32 - 1)^2 + 2^32 - 1 < 2^64. */
static int
big_mul_u32(struct uscale_big *a, uint32_t f)
{
    uint64_t carry = 0;

    assert(f != 0);
    for (int i = 0; i < a->n; i++) {
        uint64_t t = (uint64_t)a->w[i] * f + carry;

        a->w[i] = (uint32_t)t;
        carry = t >> 32;
    }
    if (carry != 0) {
        if (a->n == USCALE_BIG_LIMBS) {
            return -1;
        }
        a->w[a->n++] = (uint32_t)carry;
    }
    return 0;
}

/* Lean twin: a * base ^ k on N, base >= 2, as exact_num, exact_den and
 *   pow10_le write it
 * Covered by: none needed; tested with the exact path (below).
 * k factors of base, gathered into products below 2^32. */
static int
big_mul_pow(struct uscale_big *a, uint32_t base, unsigned int k)
{
    assert(base >= 2);
    while (k > 0) {
        uint32_t f = 1;

        while (k > 0 && f <= UINT32_MAX / base) {
            f *= base;
            k--;
        }
        if (big_mul_u32(a, f) < 0) {
            return -1;
        }
    }
    return 0;
}

/* Lean twin: a * 2 ^ s on N
 * Covered by: none needed; tested with the exact path (below).
 * From the top limb down, so that no limb is overwritten before it is
 * read. */
static int
big_shl(struct uscale_big *a, unsigned int s)
{
    int q = (int)(s / 32);
    unsigned int r = s % 32;
    uint32_t top;

    if (a->n == 0 || s == 0) {
        return 0;
    }
    if (s / 32 > (unsigned int)(USCALE_BIG_LIMBS - a->n)) {
        return -1;
    }
    top = r != 0 ? a->w[a->n - 1] >> (32 - r) : 0;
    if (top != 0 && a->n + q == USCALE_BIG_LIMBS) {
        return -1;
    }
    if (top != 0) {
        a->w[a->n + q] = top;
    }
    for (int i = a->n - 1; i >= 0; i--) {
        uint32_t low = r != 0 && i > 0 ? a->w[i - 1] >> (32 - r) : 0;

        a->w[i + q] = (uint32_t)(a->w[i] << r) | low;
    }
    for (int i = 0; i < q; i++) {
        a->w[i] = 0;
    }
    a->n += q + (top != 0 ? 1 : 0);
    return 0;
}

/* Lean twin: a + f on N
 * Covered by: none needed; tested with the exact path (below). */
static int
big_add_u32(struct uscale_big *a, uint32_t f)
{
    uint64_t carry = f;

    for (int i = 0; i < a->n && carry != 0; i++) {
        uint64_t t = (uint64_t)a->w[i] + carry;

        a->w[i] = (uint32_t)t;
        carry = t >> 32;
    }
    if (carry != 0) {
        if (a->n == USCALE_BIG_LIMBS) {
            return -1;
        }
        a->w[a->n++] = (uint32_t)carry;
    }
    return 0;
}

/* Lean twin: a * 2^sh on N, limb by limb, for big_divmod's D1
 * Covered by: none needed; tested by tests/big_test.c.
 * dst[0..n-1] gets the low n limbs of src[0..n-1] * 2^sh, sh < 32, and the
 * bits shifted out of the top limb are returned. */
static uint32_t
limbs_shl(uint32_t *dst, const uint32_t *src, int n, unsigned int sh)
{
    uint32_t up = 0;

    for (int i = 0; i < n; i++) {
        uint64_t t = (uint64_t)src[i] << sh;

        dst[i] = (uint32_t)t | up;
        up = (uint32_t)(t >> 32);
    }
    return up;
}

/* Lean twin: num / den and num % den on N, den >= 1
 * Covered by: none needed; tested with the exact path (below), and against
 *   a bit-by-bit reference by tests/big_test.c, which includes cases that
 *   take the add-back step D6.
 *
 * Knuth's Algorithm D (TAOCP vol. 2, 4.3.1) on 32-bit limbs (D-30). It
 * finds one quotient limb per step, so the cost is about (m + 1) * n limb
 * products, where the bit-by-bit loop it replaces cost one compare and
 * subtract of n limbs per bit of num. With m = num->n - n:
 * - D1: u and v are num and den shifted left by sh < 32, so that v's top
 *   limb has its top bit set; u[m + n] holds the bits shifted out of num.
 * - D3: for j = m down to 0, qhat = (u[j+n] * 2^32 + u[j+n-1]) / v[n-1],
 *   lowered while it is 2^32 or more, or while qhat * v[n-2] > rhat * 2^32
 *   + u[j+n-2]. Knuth shows it is then the quotient limb or one more. For
 *   n = 1, v[n-2] and u[j+n-2] are taken as 0: qhat is then exact, since
 *   u[j+1] < v[0].
 * - D4: u[j..j+n] -= qhat * v, with unsigned borrows. Every product limb
 *   plus carry is at most (2^32 - 1)^2 + 2^32 - 1 < 2^64.
 * - D6: if that went below zero, qhat was one too large: add v back once;
 *   the carry out of the top limb cancels the borrow.
 * - D8: the remainder is u[0..n-1] shifted right by sh.
 * m < 0 is num < den: q = 0 and r = num. q has m + 1 <= 81 limbs, and u
 * the m + n + 1 <= 82 of its array. Returns 0, or -1 for den = 0, which the
 * callers never pass (exact_den >= 1); the check also tells the compiler
 * that n >= 1, so that it sees r written.
 *
 * It is cold (D-36): div_round_even calls it only when the denominator is
 * not 1, and then a smaller out-of-line copy costs nothing measurable; it
 * saves 557 bytes of object code. */
static int USCALE_COLD
big_divmod(const struct uscale_big *num, const struct uscale_big *den,
           struct uscale_big *q, struct uscale_big *r)
{
    uint32_t u[USCALE_BIG_LIMBS + 1], v[USCALE_BIG_LIMBS];
    int n = den->n, m = num->n - den->n;
    unsigned int sh;
    uint64_t v2;
    uint32_t down;

    assert(n > 0 && den->w[n - 1] != 0);
    if (n <= 0) {
        return -1;
    }
    if (m < 0) {
        q->n = 0;
        *r = *num;
        return 0;
    }
    /* D1 */
    sh = (unsigned int)(32 - bit_length64(den->w[n - 1]));
    limbs_shl(v, den->w, n, sh);
    u[m + n] = limbs_shl(u, num->w, m + n, sh);
    v2 = n > 1 ? v[n - 2] : 0;
    for (int j = m; j >= 0; j--) {
        /* D3 */
        uint64_t top = (uint64_t)u[j + n] << 32 | u[j + n - 1];
        uint64_t qhat = top / v[n - 1], rhat = top % v[n - 1];
        uint64_t u2 = n > 1 ? u[j + n - 2] : 0;
        uint64_t carry = 0, borrow = 0, sub;

        while (qhat > UINT32_MAX || qhat * v2 > (rhat << 32 | u2)) {
            qhat--;
            rhat += v[n - 1];
            if (rhat > UINT32_MAX) {
                break;
            }
        }
        /* D4 */
        for (int i = 0; i < n; i++) {
            uint64_t p = qhat * v[i] + carry;
            uint64_t ui = u[i + j];

            carry = p >> 32;
            sub = (p & UINT32_MAX) + borrow;
            u[i + j] = (uint32_t)(ui - sub);
            borrow = ui < sub ? 1 : 0;
        }
        sub = carry + borrow;
        borrow = u[j + n] < sub ? 1 : 0;
        u[j + n] = (uint32_t)(u[j + n] - sub);
        /* D6 */
        if (borrow) {
            qhat--;
            carry = 0;
            for (int i = 0; i < n; i++) {
                uint64_t t = (uint64_t)u[i + j] + v[i] + carry;

                u[i + j] = (uint32_t)t;
                carry = t >> 32;
            }
            u[j + n] = (uint32_t)(u[j + n] + carry);
        }
        q->w[j] = (uint32_t)qhat;
    }
    q->n = m + 1;
    big_normalize(q);
    /* D8, from the top limb down: ((uint64_t)u[i] << 32) >> sh is the bits
       limb i passes to limb i - 1, and 0 for sh = 0. */
    down = 0;
    for (int i = n - 1; i >= 0; i--) {
        r->w[i] = u[i] >> sh | down;
        down = (uint32_t)(((uint64_t)u[i] << 32) >> sh);
    }
    r->n = n;
    big_normalize(r);
    return 0;
}

/* Lean twin: a / d and a % d on N, d >= 1, as Nat.digits uses them
 * Covered by: none needed; tested with the exact path (below).
 * rem < d, so rem * 2^32 + w < d * 2^32 and each quotient limb is below
 * 2^32. */
static uint32_t
big_divmod_u32(struct uscale_big *a, uint32_t d)
{
    uint64_t rem = 0;

    assert(d != 0);
    for (int i = a->n - 1; i >= 0; i--) {
        uint64_t cur = rem << 32 | a->w[i];

        a->w[i] = (uint32_t)(cur / d);
        rem = cur % d;
    }
    big_normalize(a);
    return (uint32_t)rem;
}

/* Chunks of 9 decimal digits: each division by 10^9 > 2^29 removes more
 * than 29 bits. */
#define USCALE_BIG_CHUNKS (USCALE_BIG_LIMBS * 32 / 29 + 1)

/* Lean twin: Uscale.digitString (lean/Uscale/Spec.lean) on a big natural
 * Covered by: none needed, a definition of the specification.
 *
 * Writes the decimal digits of a, NUL-terminated, into buf ("" for 0), by
 * repeated division by 10^9: the first chunk without leading zeros, the
 * others padded to 9 digits. Returns their number, or -1 if they and the
 * NUL do not fit in bufsize bytes. */
static int
big_digit_string(const struct uscale_big *a, char *buf, size_t bufsize)
{
    struct uscale_big t = *a;
    uint32_t chunk[USCALE_BIG_CHUNKS];
    char top[21];
    int nc = 0, len;

    while (t.n > 0) {
        assert(nc < USCALE_BIG_CHUNKS);
        chunk[nc++] = big_divmod_u32(&t, 1000000000);
    }
    if (nc == 0) {
        if (bufsize < 1) {
            return -1;
        }
        buf[0] = '\0';
        return 0;
    }
    len = digit_string(chunk[nc - 1], top);
    if ((size_t)len + 9 * (size_t)(nc - 1) + 1 > bufsize) {
        return -1;
    }
    memcpy(buf, top, (size_t)len);
    for (int c = nc - 2; c >= 0; c--) {
        uint32_t v = chunk[c];

        for (int i = 8; i >= 0; i--) {
            buf[len + i] = (char)('0' + v % 10);
            v /= 10;
        }
        len += 9;
    }
    buf[len] = '\0';
    return len;
}


/* ---- 11. The exact path (lean/Uscale/Exact.lean) ---------------------- */

/* Lean twin: Uscale.div_round_even (lean/Uscale/Exact.lean)
 * Covered by: Uscale.div_round_even_eq, roundHalfEven (num / den).
 *
 * d = num / den rounded half to even: the quotient, plus one when twice the
 * remainder is over den, or equal to den with an odd quotient.
 *
 * Differs in form: for den = 1 the twin's value is num
 * (Uscale.div_round_even_one: quotient num, remainder 0), so the C copies
 * num and skips the long division. The exact path meets den = 1 when
 * k <= min(0, q) for x = mant * 2^q (Uscale.exact_den_eq_one): every normal
 * x >= 2^(52 + k) at k <= 0, so x >= 2^48 at k = -4 (".4f"). */
static int
div_round_even(struct uscale_big *d, const struct uscale_big *num,
               const struct uscale_big *den)
{
    struct uscale_big r;
    int c;

    if (den->n == 1 && den->w[0] == 1) {
        *d = *num;
        return 0;
    }
    if (big_divmod(num, den, d, &r) < 0 || big_shl(&r, 1) < 0) {
        return -1;
    }
    c = big_cmp(&r, den);           /* 2 * (num % den) against den */
    if (c < 0) {
        return 0;
    }
    if (c > 0) {
        return big_add_u32(d, 1);
    }
    if (d->n == 0 || (d->w[0] & 1) == 0) {
        return 0;
    }
    return big_add_u32(d, 1);
}

/* Lean twin: Uscale.exact_num (lean/Uscale/Exact.lean),
 *   m * 2^(q - k).toNat * 5^(-k).toNat
 * Covered by: Uscale.exact_num_div_den (num / den = m * 2^q / 10^k);
 *   Uscale.exact_num_lt and Uscale.exact_calls_fit, below 2^2560. */
static int
exact_num(struct uscale_big *num, uint64_t m, int q, int k)
{
    big_set_u64(num, m);
    if (big_shl(num, to_nat(q - k)) < 0) {
        return -1;
    }
    return big_mul_pow(num, 5, to_nat(-k));
}

/* Lean twin: Uscale.exact_den (lean/Uscale/Exact.lean),
 *   2^(k - q).toNat * 5^k.toNat
 * Covered by: Uscale.exact_num_div_den; Uscale.exact_den_lt and
 *   Uscale.exact_calls_fit, below 2^2560. */
static int
exact_den(struct uscale_big *den, int q, int k)
{
    big_set_u64(den, 1);
    if (big_shl(den, to_nat(k - q)) < 0) {
        return -1;
    }
    return big_mul_pow(den, 5, to_nat(k));
}

/* Lean twin: Uscale.exact_round (lean/Uscale/Exact.lean),
 *   div_round_even (exact_num m q k) (exact_den q k)
 * Covered by: Uscale.exact_round_eq, roundAt (m * 2^q) k.
 * The callers pass k in [-1074, 309], so q - k and k - q fit an int. */
static int
exact_round(struct uscale_big *d, uint64_t m, int q, int k)
{
    struct uscale_big num, den;

    if (exact_num(&num, m, q, k) < 0 || exact_den(&den, q, k) < 0) {
        return -1;
    }
    return div_round_even(d, &num, &den);
}

/* Lean twin: Uscale.exact_place (lean/Uscale/Exact.lean), max k (min 0 q)
 * Covered by: Uscale.exact_round_place (the clamp keeps the value).
 *
 * k is int64_t because mode 2's j + 1 - ndigits can be below INT_MIN. The
 * callers have k <= 309: mode 2's k <= 290 (n >= 19, j <= 308), mode 3's
 * k = -p with p >= -309. The result is in [-1074, 309]. */
static int
exact_place(int q, int64_t k)
{
    int64_t low = q < 0 ? q : 0;

    assert(k <= 309);
    return (int)(k > low ? k : low);
}

/* Lean twin: Uscale.strip_zeros (lean/Uscale/Exact.lean), on the digit
 *   string: as Exact.lean says, the C strips the '0' characters at the end
 *   of digitString d, which is digitString of the stripped d
 * Covered by: Uscale.strip_zeros_spec.
 *
 * buf holds the n digits of d, with no leading zero. Returns the new n and
 * sets *kout to k plus the zeros removed. d > 0 is n > 0, and d % 10 = 0
 * is a last digit '0'. */
static int
strip_zeros(char *buf, int n, int k, int *kout)
{
    while (n > 0 && buf[n - 1] == '0') {
        n--;
        k++;
    }
    buf[n] = '\0';
    *kout = k;
    return n;
}

/* Lean twin: Uscale.exact_path (lean/Uscale/Exact.lean), then the
 *   digitString of Uscale.dtoa_digits:
 *   exact_path a k = strip_zeros (exact_round (mant a) (expo a) kp) kp,
 *   kp = exact_place (expo a) k
 * Covered by: Uscale.exact_path_correct; Uscale.exact_calls_fit (mode 2) and
 *   Uscale.mode3_fast_exact_fits (mode 3) for the 2560-bit bound.
 *
 * Writes the digits of d into buf (bufsize bytes, USCALE_FIXED_BUFSIZE is
 * enough) and sets *kout to its k; returns ndigits d, or -1 if a big
 * integer or the buffer would overflow, which the bounds rule out. */
static int
exact_path(uint64_t a, int64_t k, char *buf, size_t bufsize, int *kout)
{
    struct uscale_big d;
    int kp = exact_place(expo(a), k);
    int n;

    if (exact_round(&d, mant(a), expo(a), kp) < 0) {
        return -1;
    }
    n = big_digit_string(&d, buf, bufsize);
    if (n < 0) {
        return -1;
    }
    return strip_zeros(buf, n, kp, kout);
}

/* Lean twin: Uscale.pow10_le (lean/Uscale/Exact.lean),
 *   10^c.toNat * 2^(-q).toNat <= m * 2^q.toNat * 10^(-c).toNat
 * Covered by: Uscale.pow10_le_iff, 10^c <= m * 2^q.
 *
 * Returns 1 or 0, or -1 if a side would exceed the big integer capacity;
 * the callers' c in [-323, 309] and q in [-1074, 971] keep both sides below
 * 2^2101.
 *
 * Differs in form: one of c.toNat and (-c).toNat is 0, so the C multiplies
 * only the other side by 10^|c|; the products are the twin's (D-30). One
 * call of big_mul_pow, rather than two, is inlined, and it comes before the
 * shifts, so that its chunks multiply the smaller number. */
static int
pow10_le(uint64_t m, int q, int c)
{
    struct uscale_big lhs, rhs;

    big_set_u64(&lhs, 1);
    big_set_u64(&rhs, m);
    if (big_mul_pow(c >= 0 ? &lhs : &rhs, 10, to_nat(c >= 0 ? c : -c)) < 0
        || big_shl(&lhs, to_nat(-q)) < 0 || big_shl(&rhs, to_nat(q)) < 0)
    {
        return -1;
    }
    return big_cmp(&lhs, &rhs) <= 0;
}

/* Lean twin: Uscale.decimal_exponent (lean/Uscale/Exact.lean): Cox's
 *   estimate log10_pow2 t, t = expo b + Nat.log 2 (mant b), which is j or
 *   j - 1, then one comparison with 10^(estimate + 1)
 * Covered by: Uscale.decimal_exponent_eq, j = Int.log 10 |x| for every
 *   positive finite pattern.
 *
 * Nat.log 2 n is bit_length64(n) - 1 for n >= 1, and mant b >= 1 for a
 * nonzero pattern. Sets *j; returns 0, or -1 if pow10_le failed. */
static int
decimal_exponent(uint64_t b, int *j)
{
    int t = expo(b) + (bit_length64(mant(b)) - 1);
    int le = pow10_le(mant(b), expo(b), log10_pow2(t) + 1);

    if (le < 0) {
        return -1;
    }
    *j = le ? log10_pow2(t) + 1 : log10_pow2(t);
    return 0;
}


/* ---- 12. The router for modes 2 and 3 (lean/Uscale/Router23.lean) ----- */

/* Lean twin: Uscale.clampNdigits (lean/Uscale/Spec.lean),
 *   max (-(2^31 - 1 - 1024)) (min (2^31 - 1 - 1024) nd)
 * Covered by: none needed, a definition of the specification; it is
 *   dtoa.c's clamp, INT_MAX - 1024 with a 32-bit int (checked above). */
static int
clamp_ndigits(int nd)
{
    if (nd > INT_MAX - 1024) {
        return INT_MAX - 1024;
    }
    if (nd < -(INT_MAX - 1024)) {
        return -(INT_MAX - 1024);
    }
    return nd;
}

/* Lean twin: the finite nonzero case of Uscale.dtoa_mode2
 *   (lean/Uscale/Router23.lean) with fixed = fixed_width, which is
 *   Uscale.dtoa a 2 nd (lean/Uscale/Twins.lean)
 * Covered by: Uscale.dtoa_mode2_correct (lean/Uscale/TwinsProof.lean), from
 *   Uscale.dtoa_mode2_correct_of and Uscale.fixed_correct.
 *
 * n = max(1, nd) significant digits: fixed_path for n <= 18, else the exact
 * path at k = j + 1 - n, computed in int64_t since n can be INT_MAX. */
static int
dtoa_mode2(uint64_t a, int nd, char *buf, size_t bufsize, int *decpt)
{
    int n = nd > 1 ? nd : 1;
    int j, k, len;

    if (n <= 18) {
        return dtoa_digits(fixed_path(a, n), buf, decpt);
    }
    if (decimal_exponent(a, &j) < 0) {
        return -1;
    }
    len = exact_path(a, (int64_t)j + 1 - n, buf, bufsize, &k);
    if (len < 0) {
        return -1;
    }
    *decpt = k + len;
    return len;
}

/* Lean twin: the finite nonzero case of Uscale.dtoa_mode3_fast
 *   (lean/Uscale/Mode3Fast.lean), which is Uscale.dtoa a 3 nd
 *   (lean/Uscale/Twins.lean)
 * Covered by: Uscale.dtoa_mode3_correct (lean/Uscale/TwinsProof.lean), which
 *   is Uscale.dtoa_mode3_fast_correct; Uscale.mode3_fast_exact_fits for the
 *   exact path's 2560-bit bound.
 *
 * The place is k = -p, p = nd after the clamp. No decimal exponent: with
 * (m, e) = unpack64 a, so x = m * 2^e, lp = log2_pow10 p and the shift
 * s = -(e + lp + 3),
 *   p < -309            x < 2^1024 < 10^309 rounds to 0: "" and decpt k;
 *   p <= 341, s > 63    x * 10^p < 1/4 rounds to 0: "" and decpt k;
 *   p <= 341, s >= 1    shiftOk e p: one uscale call, d = round(<x * 10^p>)
 *                       is x rounded at 10^k; d = 0 is "" and decpt k, else
 *                       the digits of d, trailing zeros stripped;
 *   otherwise           s <= 0 or p > 341: the exact path at k, nonzero.
 * 341 is the table's top (above it s <= -2 for every e), and at p = -309,
 * s = 1024 - e >= 64, so the uscale call meets the table's bottom, -308.
 * |p| <= 2^31 - 1025, so k fits an int. s is computed only for
 * -309 <= p <= 341, where lp is in [-1027, 1132] and e in [-1137, 960].
 * u < 2^63 since s >= 1, so d has at most 19 digits and fits buf; the
 * digits are stripped as the exact path strips them (strip_zeros). */
static int
dtoa_mode3(uint64_t a, int nd, char *buf, size_t bufsize, int *decpt)
{
    int p = clamp_ndigits(nd);
    int k = -p;
    int kk, len;

    if (p < -309) {
        buf[0] = '\0';
        *decpt = k;
        return 0;
    }
    if (p <= 341) {
        uint64_t m;
        int e, lp, s;

        unpack64(a, &m, &e);
        lp = log2_pow10(p);
        s = -(e + lp + 3);
        if (s > 63) {
            buf[0] = '\0';
            *decpt = k;
            return 0;
        }
        if (s >= 1) {
            uint64_t d = u_round(uscale(m, prescale(e, p, lp)));

            if (d == 0) {
                buf[0] = '\0';
                *decpt = k;
                return 0;
            }
            len = strip_zeros(buf, digit_string(d, buf), k, &kk);
            *decpt = kk + len;
            return len;
        }
    }
    len = exact_path(a, k, buf, bufsize, &kk);
    if (len < 0) {
        return -1;
    }
    *decpt = kk + len;
    return len;
}

/* Lean twin: the finite nonzero cases of Uscale.dtoa b 2 nd and
 *   Uscale.dtoa b 3 nd (lean/Uscale/Twins.lean), less the sign, which the
 *   router sets; a = b % 2^63 is the |x| the router passes
 * Covered by: Uscale.dtoa_mode2_correct and Uscale.dtoa_mode3_correct
 *   (lean/Uscale/TwinsProof.lean), which prove Uscale.DtoaMode2Correct and
 *   Uscale.DtoaMode3Correct (lean/Uscale/Spec.lean).
 *
 * See uscale.h. x is read only for its bits. */
int
uscale_dtoa_fixed(double x, int mode, int ndigits, char *buf,
                  size_t bufsize, int *decpt)
{
    uint64_t a;
    int n;

    memcpy(&a, &x, sizeof a);
    /* Positive, finite and nonzero: the router has returned the special
       values and cleared the sign bit already. */
    assert(a != 0 && a < UINT64_C(0x7ff0000000000000));
    if (bufsize < USCALE_FIXED_BUFSIZE || (mode != 2 && mode != 3)) {
        return -1;
    }
    n = mode == 2 ? dtoa_mode2(a, ndigits, buf, bufsize, decpt)
                  : dtoa_mode3(a, ndigits, buf, bufsize, decpt);
    /* The bounds of Uscale.exact_calls_fit and Uscale.mode3_fast_exact_fits:
       the core always handles x. */
    assert(n >= 0);
    return n;
}


/* ---- 13. Parsing (lean/Uscale/Parse.lean) ---------------------------- */

/* Lean twin: Uscale.parse_digits (lean/Uscale/Parse.lean), Cox's optimized
 *   Parse, which declines where the C returns -1
 * Covered by: Uscale.parse_digits_correct: when it returns 0, *bits is a
 *   positive finite double, the one nearest d * 10^p, ties to even
 *   (Uscale.rnd64, lean/Uscale/Spec.lean).
 *
 * e is chosen so that z = d * 2^e * 10^p is in [2^52, 2^54), or capped at
 * 1074 for a subnormal; uscale gives <z> exactly (Uscale.uscale_correct_parse,
 * for a 64-bit x and 8 <= s <= 63). If <z> rounds to 2^53 or more, one bit
 * more is shifted out, then <z> is rounded to the 53-bit significand.
 *
 * It declines, so that dtoa.c's own code runs, when p is outside the table,
 * when the shift would exceed 63 (results far below the subnormals), and
 * when the result is 0 or infinity: dtoa.c returns those with its own
 * errno and sign handling. It also declines if the significand rounds to
 * 2^53 after the shift, which the proof does not need to rule out. */
int
uscale_strtod_digits(uint64_t d, int p, uint64_t *bits)
{
    int b, lp, e, sh;
    uint64_t u, m;
    struct uscale_scaler c;

    if (d == 0 || p < USCALE_POW10_MIN || p > USCALE_POW10_MAX) {
        return -1;
    }
    b = bit_length64(d);
    lp = log2_pow10(p);
    e = 53 - b - lp;
    if (e > 1074) {
        e = 1074;
    }
    c = prescale(e - (64 - b), p, lp);
    if (c.s > 63) {
        return -1;
    }
    u = uscale(d << (64 - b), c);
    /* <z> >= 2^55 - 2, the least unrounded number that rounds to 2^53 */
    sh = u >= (UINT64_C(1) << 55) - 2;
    u = u >> sh | (u & 1);
    e -= sh;
    m = u_round(u);
    if (m == 0 || m >> 53 != 0) {
        return -1;
    }
    if (m >> 52 == 0) {
        *bits = m;
        return 0;
    }
    if (1075 - e >= 2047) {
        return -1;
    }
    *bits = (m & ((UINT64_C(1) << 52) - 1)) | (uint64_t)(1075 - e) << 52;
    return 0;
}

/* Lean twin: Uscale.parse_trunc (lean/Uscale/Parse.lean)
 * Covered by: Uscale.parse_trunc_correct: when it returns 0, *bits is a
 *   positive finite double, the one nearest each y with
 *   d * 10^p <= y <= (d + 1) * 10^p, ties to even (Uscale.rnd64).
 *
 * For an input of more than 19 significant digits, cut to its first 19, d:
 * its value lies between d * 10^p and (d + 1) * 10^p. When both ends round
 * to the same double, every value between them does too (Uscale.rnd64_convex).
 * Otherwise, or when either end declines, it declines. */
int
uscale_strtod_trunc(uint64_t d, int p, uint64_t *bits)
{
    uint64_t lo, hi;

    if (d == UINT64_MAX || uscale_strtod_digits(d, p, &lo) != 0
        || uscale_strtod_digits(d + 1, p, &hi) != 0 || lo != hi)
    {
        return -1;
    }
    *bits = lo;
    return 0;
}
