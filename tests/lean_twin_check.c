/* tests/lean_twin_check.c: c/uscale.c against its Lean twins
 * (docs/TESTING.md, "Lean versus C"; docs/ARCHITECTURE.md, "The link
 * between Lean and C", mechanism 3).
 *
 * This checks the translation, separately from the comparison with dtoa.c:
 * each C function and its Lean twin get the same inputs and must give the
 * same outputs.
 *
 *   lean_twin_check --gen [--count N] [--seed S] > c.txt
 *       writes the cases, one per line, as "INPUT | C-ANSWER"
 *   lake env lean --run ../tools/LeanTwinDump.lean c.txt > lean.txt
 *       (from lean/) answers each INPUT from the twins, "INPUT | ANSWER"
 *   lean_twin_check --compare c.txt lean.txt
 *       compares the answers line by line, and counts by kind
 *
 * make -C harness twins runs the three steps. The Lean side runs in the
 * Lean interpreter in its own process, reading the twins' compiled
 * definitions from lean/.lake/build: linking compiled Lean into this
 * program would need Mathlib's native code too, since the twins import it.
 *
 * The kinds of case, by the letter that starts the line:
 *   K b          unpack64 b                        -> m e
 *   L x          log10_pow2 x, log2_pow10 x, skewed x
 *   P e p        prescale e p (log2_pow10 p)       -> hi lo s
 *   U x hi lo s  uscale x <hi, lo, s>, any words, 1 <= s <= 63
 *   N u d        u_floor u, u_round u, u_ceil u, u_nudge u 1, u_nudge u -1,
 *                u_nudge u 0, u_div u 10, u_div u d
 *   T x p        trim_zeros x p (the word twin)    -> d k
 *   S b          short_digits b                    -> d k
 *   F b n        fixed_width b n                   -> d k
 *   J b          decimal_exponent b                -> j
 *   R m q k      exact_round m q k                 -> the integer
 *   E b k        exact_path b k                    -> "digits" k
 *   D b mode nd  dtoa b mode nd, the router twin   -> "digits" decpt sign
 *                (a second D set puts mode 3 at the edges of the four
 *                cases of Uscale.dtoa_mode3_fast)
 *   G d          digit_string d                    -> "digits" n
 *   Z n d        trim_step n (d, 0), the word twin  -> d k
 *   Q d p        uscale_strtod_digits d p, parsing  -> r bits (r = -1,
 *                bits 0 where it declines; Uscale.parse_digits)
 *   W d p        uscale_strtod_trunc d p, parsing a cut input -> r bits, as
 *                for Q (Uscale.parse_trunc)
 * Bit patterns are 0x followed by 16 hex digits; every other number is
 * decimal. For D the C side is the router as tools/dtoa_router.patch and
 * tools/dtoa_router_modes23.patch make it, on finite nonzero b of either
 * sign: the sign is bit 63, the digits and decpt come from the core on |x|.
 *
 * Test code, not the implementation: no Lean twin of its own. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "inputs.h"
#include "uscale.c"

/* ---- Generating the inputs ---- */

/* Each call advances the generator, so at most one call per expression:
 * C leaves the order of two calls in one expression unspecified, and the
 * cases would then depend on the compiler and its flags. Where two calls
 * once shared an expression, they now run in the order GCC -O2 on x86_64
 * gave them, the left operand first, so the cases are the same as before. */
static uint64_t
rnd(uint64_t *r)
{
    return rng_next(r);
}

/* A positive finite nonzero pattern, from a mix of input classes. */
static uint64_t
pick_positive(uint64_t *r)
{
    uint64_t b;

    switch (rnd(r) % 8) {
    case 0:                                     /* subnormal */
        b = rnd(r) & ((UINT64_C(1) << 52) - 1);
        break;
    case 1:                                     /* power of two, +-1 ulp */
        b = (uint64_t)rng_range(r, 0, 2046) << 52;
        b += (uint64_t)rng_range(r, 0, 2);
        b -= b >= 2 ? 1 : 0;
        break;
    case 2:                                     /* a small integer */
        b = double_to_bits((double)(rnd(r) % 100000000));
        break;
    case 3: {                                   /* near a power of ten */
        char buf[32];

        snprintf(buf, sizeof buf, "1e%d", rng_range(r, -323, 308));
        b = double_to_bits(strtod(buf, NULL)) + (uint64_t)rng_range(r, 0, 4);
        b -= 2;
        break;
    }
    default:                                    /* uniform */
        b = rnd(r) & 0x7fffffffffffffffu;
        break;
    }
    if (b == 0 || b >= UINT64_C(0x7ff0000000000000)) {
        b = UINT64_C(0x3ff0000000000000);       /* 1.0 */
    }
    return b;
}

static int
pick_ndigits(uint64_t *r, int mode, uint64_t b)
{
    int j;

    if (rnd(r) % 64 == 0) {
        static const int extreme[] = {
            INT_MIN, -(INT_MAX - 1024) - 1, -(INT_MAX - 1024), -1100, -400,
            -330, 1100, 5000, INT_MAX - 1025, INT_MAX - 1024, INT_MAX,
        };
        return extreme[rnd(r) % (sizeof extreme / sizeof extreme[0])];
    }
    if (mode == 2) {
        return rnd(r) % 4 ? rng_range(r, -2, 20) : rng_range(r, 19, 800);
    }
    decimal_exponent(b, &j);
    switch (rnd(r) % 4) {
    case 0:
        return rng_range(r, 0, 20);
    case 1:
        return rng_range(r, -308, 323);
    case 2:
        return -j - 1 + rng_range(r, -3, 22);   /* where the digits are */
    default:
        return rng_range(r, 21, 1100);
    }
}

/* An ndigits p for mode 3 at or next to an edge of the four cases of
 * Uscale.dtoa_mode3_fast, for |x| = m * 2^e: p < -309; s > 63; 1 <= s <= 63;
 * s <= 0 or p > 341, where s = -(e + log2_pow10 p + 3) falls as p grows. */
static int
pick_mode3_edge(uint64_t *r, uint64_t b)
{
    uint64_t m;
    int e, lo = -310, hi = 341;

    unpack64(b, &m, &e);
    /* lo: the last p in [-309, 341] with s > 63, or -310 if none;
       hi: the last p with s >= 1, or -310 if none. lo <= hi. */
    while (lo < 341 && -(e + log2_pow10(lo + 1) + 3) > 63) {
        lo++;
    }
    while (hi >= -309 && -(e + log2_pow10(hi) + 3) < 1) {
        hi--;
    }
    switch (rnd(r) % 10) {
    case 0:
        return -310;
    case 1:
        return -309;
    case 2:
        return 341;
    case 3:
        return 342;
    case 4:
        return lo;
    case 5:
        return lo + 1;
    case 6:
        return hi;
    case 7:
        return hi + 1;
    default:
        return lo < hi ? rng_range(r, lo + 1, hi) : hi + 1;
    }
}

static void
put_digits(const char *s, int n)
{
    printf("\"%.*s\"", n, s);
}

/* One G case: digit_string(d) into a buffer filled with '#' first, so that a
 * write before the digits or past their NUL shows. The digits printed are
 * those from buf up to the NUL, and n is the length the C returned. */
static void
put_digit_string(uint64_t d)
{
    char buf[32];
    int n;

    memset(buf, '#', sizeof buf);
    n = digit_string(d, buf);
    if (n < 0 || n > 20 || buf[n] != '\0') {
        fprintf(stderr, "lean_twin_check: digit_string(%" PRIu64 ") ended "
                "wrong\n", d);
        exit(2);
    }
    for (size_t i = (size_t)n + 1; i < sizeof buf; i++) {
        if (buf[i] != '#') {
            fprintf(stderr, "lean_twin_check: digit_string(%" PRIu64 ") "
                    "wrote past its NUL\n", d);
            exit(2);
        }
    }
    printf("G %" PRIu64 " | ", d);
    put_digits(buf, (int)strlen(buf));
    printf(" %d\n", n);
}

static void
put_parse(uint64_t d, int p)
{
    uint64_t bits = 0;
    int r = uscale_strtod_digits(d, p, &bits);

    printf("Q %" PRIu64 " %d | %d %" PRIu64 "\n", d, p, r, r == 0 ? bits : 0);
}

static void
put_trunc(uint64_t d, int p)
{
    uint64_t bits = 0;
    int r = uscale_strtod_trunc(d, p, &bits);

    printf("W %" PRIu64 " %d | %d %" PRIu64 "\n", d, p, r, r == 0 ? bits : 0);
}

/* uscale_strtod_digits d p as one number, a decline included, for comparing
   two results. */
static uint64_t
parse_key(uint64_t d, int p)
{
    uint64_t bits = 0;

    return uscale_strtod_digits(d, p, &bits) == 0 ? bits : UINT64_MAX;
}

static void
put_trim_step(int n, uint64_t d)
{
    struct uscale_dk xp = {d, 0};

    xp = trim_step(n, xp);
    printf("Z %d %" PRIu64 " | %" PRIu64 " %d\n", n, d, xp.d, xp.k);
}

static void
gen(unsigned long long count, uint64_t seed)
{
    uint64_t r = seed;
    size_t nstruct;
    double *xs = structured_inputs(&nstruct);

    if (xs == NULL) {
        fprintf(stderr, "lean_twin_check: out of memory\n");
        exit(2);
    }

    /* K: unpack64 on any nonzero pattern, infinities and NaNs too. */
    for (unsigned long long i = 0; i < count / 50; i++) {
        uint64_t b = i % 2 ? rnd(&r) : pick_positive(&r);
        uint64_t m;
        int e;

        if (i % 2 == 0) {
            b |= rnd(&r) << 63;
        }

        if ((b & 0x7fffffffffffffffu) == 0) {
            continue;
        }
        unpack64(b, &m, &e);
        printf("K 0x%016" PRIx64 " | %" PRIu64 " %d\n", b, m, e);
    }

    /* L: the logarithms, past the ranges where they are exact. */
    for (int x = -1700; x <= 1700; x++) {
        printf("L %d | %d %d %d\n", x, log10_pow2(x), log2_pow10(x),
               skewed(x));
    }

    /* P: every table entry, at a random e. */
    for (int p = USCALE_POW10_MIN; p <= USCALE_POW10_MAX; p++) {
        int e = rng_range(&r, -1137, 960);
        struct uscale_scaler c = prescale(e, p, log2_pow10(p));

        printf("P %d %d | %" PRIu64 " %" PRIu64 " %d\n", e, p, c.hi, c.lo,
               c.s);
    }

    /* U: the word code on arbitrary words; small s reaches the slow path. */
    for (unsigned long long i = 0; i < count / 10; i++) {
        struct uscale_scaler c;
        uint64_t x = rnd(&r);

        c.hi = rnd(&r);
        c.lo = rnd(&r);
        c.s = i % 2 ? rng_range(&r, 1, 63) : rng_range(&r, 1, 3);
        if (i % 7 == 0) {
            c.lo = i % 14 ? 0 : ~UINT64_C(0);
        }
        printf("U %" PRIu64 " %" PRIu64 " %" PRIu64 " %d | %" PRIu64 "\n",
               x, c.hi, c.lo, c.s, uscale(x, c));
    }

    /* N: the unrounded methods. */
    for (unsigned long long i = 0; i < count / 50; i++) {
        uint64_t u0 = rnd(&r);
        uint64_t u = u0 >> (1 + rnd(&r) % 63);
        uint64_t d = 1 + rnd(&r) % 1000;

        printf("N %" PRIu64 " %" PRIu64 " | %" PRIu64 " %" PRIu64 " %" PRIu64
               " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64
               "\n", u, d, u_floor(u), u_round(u), u_ceil(u), u_nudge(u, 1),
               u_nudge(u, -1), u_nudge(u, 0), u_div(u, 10), u_div(u, d));
    }

    /* T: trimZeros on c * 10^z, z <= 16. */
    for (unsigned long long i = 0; i < count / 50; i++) {
        int z = rng_range(&r, 0, 16);
        uint64_t c = 1 + rnd(&r) % (UINT64_MAX / pow10_u64(z));
        int p = rng_range(&r, -400, 400);
        struct uscale_dk t;

        if (c % 10 == 0) {
            c++;
        }
        t = trim_zeros(c * pow10_u64(z), p);
        printf("T %" PRIu64 " %d | %" PRIu64 " %d\n", c * pow10_u64(z), p,
               t.d, t.k);
    }

    /* S: Short on the structured inputs and on random ones. */
    for (size_t i = 0; i < nstruct; i += 2) {
        uint64_t b = double_to_bits(xs[i]) & 0x7fffffffffffffffu;
        struct uscale_dk t;

        if (b == 0 || b >= UINT64_C(0x7ff0000000000000)) {
            continue;
        }
        t = short_digits(b);
        printf("S 0x%016" PRIx64 " | %" PRIu64 " %d\n", b, t.d, t.k);
    }
    for (unsigned long long i = 0; i < count / 5; i++) {
        uint64_t b = pick_positive(&r);
        struct uscale_dk t = short_digits(b);

        printf("S 0x%016" PRIx64 " | %" PRIu64 " %d\n", b, t.d, t.k);
    }

    /* F: FixedWidth for every n. */
    for (unsigned long long i = 0; i < count / 10; i++) {
        uint64_t b = pick_positive(&r);
        int n = rng_range(&r, 1, 18);
        struct uscale_dk t = fixed_width(b, n);

        printf("F 0x%016" PRIx64 " %d | %" PRIu64 " %d\n", b, n, t.d, t.k);
    }

    /* J: the decimal exponent. */
    for (unsigned long long i = 0; i < count / 25; i++) {
        uint64_t b = pick_positive(&r);
        int j;

        decimal_exponent(b, &j);
        printf("J 0x%016" PRIx64 " | %d\n", b, j);
    }

    /* R: exact_round at the places the router uses, [min(0, q), 309]. */
    for (unsigned long long i = 0; i < count / 50; i++) {
        uint64_t m0 = rnd(&r);
        uint64_t m = m0 >> rng_range(&r, 11, 63);
        int q = rng_range(&r, -1074, 971);
        int k = rng_range(&r, q < 0 ? q : 0, 309);
        struct uscale_big d;
        char buf[USCALE_FIXED_BUFSIZE + 64];
        int n;

        if (exact_round(&d, m, q, k) < 0
            || (n = big_digit_string(&d, buf, sizeof buf)) < 0)
        {
            fprintf(stderr, "lean_twin_check: exact_round failed\n");
            exit(2);
        }
        printf("R %" PRIu64 " %d %d | %s\n", m, q, k, n ? buf : "0");
    }

    /* E: the exact path, k at or below j - 18 as the router has it. */
    for (unsigned long long i = 0; i < count / 50; i++) {
        uint64_t b = pick_positive(&r);
        char buf[USCALE_FIXED_BUFSIZE];
        int j, k, n;
        int64_t kin;

        decimal_exponent(b, &j);
        kin = j - 18 - rng_range(&r, 0, 1200);
        n = exact_path(b, kin, buf, sizeof buf, &k);
        if (n < 0) {
            fprintf(stderr, "lean_twin_check: exact_path failed\n");
            exit(2);
        }
        printf("E 0x%016" PRIx64 " %" PRId64 " | ", b, kin);
        put_digits(buf, n);
        printf(" %d\n", k);
    }

    /* D: the router, modes 0, 2 and 3, either sign. */
    for (unsigned long long i = 0; i < count / 2; i++) {
        uint64_t mag = pick_positive(&r);
        uint64_t b = mag | (rnd(&r) << 63);
        int mode = (int)(i % 3 == 0 ? 0 : i % 3 == 1 ? 2 : 3);
        int nd = mode == 0 ? 0 : pick_ndigits(&r, mode, mag);
        char buf[USCALE_FIXED_BUFSIZE];
        double ax = bits_to_double(mag);
        int decpt, n;

        n = mode == 0 ? uscale_dtoa_short(ax, buf, &decpt)
                      : uscale_dtoa_fixed(ax, mode, nd, buf, sizeof buf,
                                          &decpt);
        if (n < 0) {
            fprintf(stderr, "lean_twin_check: the core failed\n");
            exit(2);
        }
        printf("D 0x%016" PRIx64 " %d %d | ", b, mode, nd);
        put_digits(buf, n);
        printf(" %d %d\n", decpt, (int)(b >> 63));
    }

    /* D: mode 3 at the edges of its four cases. */
    for (unsigned long long i = 0; i < count / 10; i++) {
        uint64_t mag = pick_positive(&r);
        uint64_t b = mag | (rnd(&r) << 63);
        int nd = pick_mode3_edge(&r, mag);
        char buf[USCALE_FIXED_BUFSIZE];
        int decpt, n;

        n = uscale_dtoa_fixed(bits_to_double(mag), 3, nd, buf, sizeof buf,
                              &decpt);
        if (n < 0) {
            fprintf(stderr, "lean_twin_check: the core failed\n");
            exit(2);
        }
        printf("D 0x%016" PRIx64 " 3 %d | ", b, nd);
        put_digits(buf, n);
        printf(" %d %d\n", decpt, (int)(b >> 63));
    }

    /* G: digit_string on every d up to 1000; at 10^k - 1, 10^k and
       10^k + 1, where the length changes; at 2^k - 1 and 2^k, where the
       count's estimate t changes; at the top; and on random d of every bit
       length. These come last, so the cases above are the same as before
       they were added. */
    for (uint64_t d = 0; d <= 1000; d++) {
        put_digit_string(d);
    }
    for (int k = 4; k <= 19; k++) {
        uint64_t pk = pow10_u64(k);

        put_digit_string(pk - 1);
        put_digit_string(pk);
        put_digit_string(pk + 1);
    }
    for (int k = 1; k <= 63; k++) {
        put_digit_string(((uint64_t)1 << k) - 1);
        put_digit_string((uint64_t)1 << k);
    }
    put_digit_string(UINT64_MAX - 1);
    put_digit_string(UINT64_MAX);
    for (unsigned long long i = 0; i < count / 50; i++) {
        /* Two statements: the order of two generator calls in one
           expression is unspecified (docs/TESTING.md). */
        uint64_t x = rnd(&r);
        int sh = rng_range(&r, 0, 63);

        put_digit_string(x >> sh);
    }

    /* Z: trim_step's test (D-37) at its edges, for n = 1, 2, 4 and 8: the
       largest multiple of 10^n below 2^64, whose quotient is the bound, and
       its neighbours; multiples of 5^n that 2^n does not divide, and the
       reverse; powers near the top; then random values, and random
       multiples of 10^n, 5^n and 2^n. Appended after every other kind, so
       their lines stay the same. */
    for (int j = 0; j < 4; j++) {
        static const int ns[4] = {1, 2, 4, 8};
        int n = ns[j];
        uint64_t p10 = pow10_u64(n), p5 = 1, p2 = (uint64_t)1 << n;
        uint64_t top = UINT64_MAX / p10 * p10;
        static const uint64_t fixed[] = {
            0, 1, 2, 5, 9, 10, 11, 99, 100, 101, 9999, 10000, 10001,
            99999999, 100000000, 100000001, 10000000000000000000u,
            9223372036854775808u, 7450580596923828125u, /* 2^63, 5^27 */
            UINT64_MAX - 1, UINT64_MAX,
        };

        for (int i = 0; i < n; i++) {
            p5 *= 5;
        }
        for (size_t i = 0; i < sizeof fixed / sizeof fixed[0]; i++) {
            put_trim_step(n, fixed[i]);
        }
        put_trim_step(n, top);
        put_trim_step(n, top - 1);
        put_trim_step(n, top + 1);
        put_trim_step(n, top - p10);
        put_trim_step(n, p5);
        put_trim_step(n, p2);
        put_trim_step(n, p10);
        put_trim_step(n, p10 - 1);
        put_trim_step(n, p10 + 1);
        put_trim_step(n, UINT64_MAX / p5 * p5);         /* 5^n | d, 2 does not */
        put_trim_step(n, UINT64_MAX / p2 * p2);         /* 2^n | d */
        put_trim_step(n, 3 * p5);
        put_trim_step(n, 3 * p2);
        for (unsigned long long i = 0; i < count / 200; i++) {
            uint64_t a = rnd(&r);
            uint64_t b = rnd(&r);
            uint64_t c = rnd(&r);
            uint64_t e = rnd(&r);

            put_trim_step(n, a);
            put_trim_step(n, b % (UINT64_MAX / p10 + 1) * p10);
            put_trim_step(n, c % (UINT64_MAX / p5 + 1) * p5);
            put_trim_step(n, e % (UINT64_MAX / p2 + 1) * p2);
        }
    }

    /* Q: parsing (D-39). d at the edges of its digit counts and of 2^53
       and 2^64; p at the table's ends, Gay's fast-path limits and where
       results overflow or vanish; each d with each p. Then the core's own
       shortest digits of random doubles, d * 10^p as repr writes them, and
       random d of 1 to 19 digits with random p in [-360, 360]. Appended
       after every other kind, so their lines stay the same. */
    {
        static const uint64_t ds[] = {
            1, 2, 9, 10, 11, 99, 4503599627370496u, 9007199254740991u,
            9007199254740992u, 9007199254740993u, 999999999999999u,
            1000000000000000u, 9999999999999999u, 10000000000000000u,
            17976931348623157u, 22250738585072014u, 49406564584124654u,
            24703282292062327u, 99999999999999999u, 100000000000000000u,
            999999999999999999u, 9223372036854775807u, 9223372036854775808u,
            9999999999999999999u, 10000000000000000000u, UINT64_MAX,
        };
        static const int ps[] = {
            -360, -344, -343, -342, -325, -324, -323, -309, -308, -307,
            -300, -100, -28, -27, -23, -22, -1, 0, 1, 15, 22, 23, 27, 28,
            100, 289, 290, 291, 292, 300, 307, 308, 309, 340, 341, 342,
        };

        for (size_t i = 0; i < sizeof ds / sizeof ds[0]; i++) {
            for (size_t j = 0; j < sizeof ps / sizeof ps[0]; j++) {
                put_parse(ds[i], ps[j]);
            }
        }
        for (unsigned long long i = 0; i < count / 20; i++) {
            uint64_t b = pick_positive(&r);
            uint64_t a = rnd(&r);
            uint64_t c = rnd(&r);
            char digits[USCALE_SHORT_BUFSIZE];
            double x;
            int decpt, n, k, p;
            uint64_t d = 0;

            memcpy(&x, &b, sizeof x);
            n = uscale_dtoa_short(x, digits, &decpt);
            for (k = 0; k < n; k++) {
                d = d * 10 + (uint64_t)(digits[k] - '0');
            }
            put_parse(d, decpt - n);
            k = (int)(a % 19) + 1;
            p = (int)(c % 721) - 360;
            put_parse(a % pow10_u64(k) + (k > 1 ? pow10_u64(k - 1) : 1), p);
        }
    }

    /* W: parsing an input cut to 19 digits (D-43). d at its edges, 2^64 - 1
       (d + 1 does not fit) and 10^19 - 1 (d + 1 has 20 digits) among them,
       with each p of an edge list. Then random 19-digit d with random p,
       and d where parsing d and d + 1 gives different results, found by
       bisection: those must decline, and random d almost never reach them.
       Appended after every other kind. */
    {
        static const uint64_t ds[] = {
            1, 999999999999999999u, 1000000000000000000u, 1000000000000000001u,
            4503599627370495u, 9007199254740992u, 9223372036854775807u,
            9999999999999999998u, 9999999999999999999u, 10000000000000000000u,
            UINT64_MAX - 1, UINT64_MAX,
        };
        static const int ps[] = {
            -360, -343, -326, -325, -309, -308, -307, -300, -19, -18, 0, 1,
            289, 290, 291, 322, 323, 341, 342,
        };

        for (size_t i = 0; i < sizeof ds / sizeof ds[0]; i++) {
            for (size_t j = 0; j < sizeof ps / sizeof ps[0]; j++) {
                put_trunc(ds[i], ps[j]);
            }
        }
        for (unsigned long long i = 0; i < count / 40; i++) {
            uint64_t a = rnd(&r) % 9000000000000000000u + 1000000000000000000u;
            uint64_t b = a + rnd(&r) % (UINT64_C(1) << 24) + 1;
            int p = (int)(rnd(&r) % 701) - 350;

            put_trunc(a, p);
            if (b >= 10000000000000000000u || parse_key(a, p) == parse_key(b, p)) {
                continue;
            }
            /* parse_key(a) != parse_key(b): halve [a, b] down to b = a + 1 */
            while (b - a > 1) {
                uint64_t m = a + (b - a) / 2;

                if (parse_key(m, p) == parse_key(a, p)) {
                    a = m;
                }
                else {
                    b = m;
                }
            }
            put_trunc(a - 1, p);
            put_trunc(a, p);
            put_trunc(b, p);
        }
    }
    free(xs);
}

/* ---- Comparing ---- */

#define LINE_MAX_LEN 4096
#define KINDS "KLPUNTSFJREDGZQW"

static int
compare(const char *cpath, const char *lpath)
{
    FILE *cf = fopen(cpath, "r"), *lf = fopen(lpath, "r");
    char cl[LINE_MAX_LEN], ll[LINE_MAX_LEN];
    unsigned long long total[sizeof KINDS] = {0}, bad[sizeof KINDS] = {0};
    unsigned long long lineno = 0, nbad = 0;
    int shown = 0;

    if (cf == NULL || lf == NULL) {
        fprintf(stderr, "lean_twin_check: cannot open the files\n");
        return 2;
    }
    for (;;) {
        char *a = fgets(cl, sizeof cl, cf);
        char *b = fgets(ll, sizeof ll, lf);
        const char *kind;
        size_t ki;

        if (a == NULL || b == NULL) {
            if (a != NULL || b != NULL) {
                printf("lean_twin_check: the files differ in length at "
                       "line %llu\n", lineno + 1);
                return 1;
            }
            break;
        }
        lineno++;
        kind = strchr(KINDS, cl[0]);
        if (cl[0] == '\0' || kind == NULL) {
            printf("lean_twin_check: line %llu: unknown kind\n", lineno);
            return 2;
        }
        ki = (size_t)(kind - KINDS);
        total[ki]++;
        if (strcmp(cl, ll) != 0) {
            bad[ki]++;
            nbad++;
            if (shown++ < 20) {
                printf("MISMATCH line %llu\n  C     %s  Lean  %s", lineno,
                       cl, ll);
            }
        }
    }
    fclose(cf);
    fclose(lf);
    printf("lean_twin_check: %llu cases\n%-6s %10s %10s\n", lineno, "kind",
           "cases", "mismatches");
    for (size_t i = 0; i < sizeof KINDS - 1; i++) {
        printf("%-6c %10llu %10llu\n", KINDS[i], total[i], bad[i]);
    }
    if (nbad) {
        printf("lean_twin_check: FAIL, %llu mismatches\n", nbad);
        return 1;
    }
    printf("lean_twin_check: OK, the C and the Lean twins agree on every "
           "case\n");
    return 0;
}

int
main(int argc, char **argv)
{
    unsigned long long count = 100000;
    uint64_t seed = 20261127;

    if (argc == 4 && strcmp(argv[1], "--compare") == 0) {
        return compare(argv[2], argv[3]);
    }
    if (argc >= 2 && argc % 2 == 0 && strcmp(argv[1], "--gen") == 0) {
        int ok = 1;

        for (int i = 2; i + 1 < argc; i += 2) {
            if (strcmp(argv[i], "--count") == 0) {
                count = strtoull(argv[i + 1], NULL, 10);
            }
            else if (strcmp(argv[i], "--seed") == 0) {
                seed = strtoull(argv[i + 1], NULL, 10);
            }
            else {
                ok = 0;
            }
        }
        if (ok) {
            gen(count, seed);
            return 0;
        }
    }
    fprintf(stderr,
            "usage: lean_twin_check --gen [--count N] [--seed S]\n"
            "       lean_twin_check --compare C_FILE LEAN_FILE\n");
    return 2;
}
