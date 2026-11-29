/* parsecheck: c/uscale.c's parsing, uscale_strtod_digits and
 * uscale_strtod_trunc, against Gay's _Py_dg_strtod (D-39, D-43).
 *
 * For each decimal d * 10^p it makes, with 1 <= d < 2^64, writes the string
 * "<d>e<p>", parses it with _Py_dg_strtod from the pinned CPython build, and
 * calls uscale_strtod_digits(d, p, &bits), as tools/dtoa_strtod.patch does.
 * A decimal of more than 19 digits is a string: Gay parses all of it, and
 * the core gets what the router gives it, uscale_strtod_trunc of the first
 * 19 digits once trailing zeros are stripped. When the core answers, its
 * bits must equal Gay's. When it declines, the decline is put in a bin:
 *   table     p outside [USCALE_POW10_MIN, USCALE_POW10_MAX]
 *   0/inf     Gay's result is 0 or infinity, which the core leaves to
 *             dtoa.c; or, for a cut input, one end of its interval is
 *   straddle  a cut input whose ends parse to different doubles
 *   other     any other decline. The contract allows it (uscale.h), but
 *             none is expected: the core declines these only when the
 *             significand rounds to 2^53 after its shift, which D-39 shows
 *             cannot happen for p in the table. So one means the C has
 *             changed, and it fails the run: an off-by-one in the shift's
 *             threshold, for instance, declines exact ties instead of
 *             answering them wrongly
 *
 * The decimals, for each positive finite double x of the input sets:
 *   short   x's shortest round-trip digits, from _Py_dg_dtoa mode 0
 *   n       x correctly rounded to n = 16, 17, 18 and 19 digits (mode 2),
 *           and the same with the last digit one lower and one higher
 *   mid     the halfway point between x and the next double up, from 25
 *           correctly rounded digits of each, cut to n = 16..19 digits, and
 *           the cut plus one: just below and just above the halfway point,
 *           the inputs where rounding is hardest
 *   near    a random d of 1 to 19 digits, or up to 2^64 - 1, scaled to x's
 *           magnitude within a factor of 10
 *   wide    a random d with a random p in [-360, 360]
 *   long    x correctly rounded to 20, 21, 25, 30 and 36 digits, and the
 *           same with the last digit one lower and one higher
 *   lmid    the halfway point to the next double, from 36 digits of each,
 *           and that plus and minus one in its last digit: a cut to 19
 *           digits brackets the true halfway point, so these must decline
 *   ltail   x's shortest digits followed by 3 to 20 random digits
 * The input sets:
 *   structured  inputs.c's list, positive values only
 *   boundaries  every exponent field 1..2046 with fractions 0, 1, 2,
 *               2^52 - 2, 2^52 - 1; every subnormal 2^s - 1, 2^s, 2^s + 1
 *   random      --count uniformly random finite positive patterns
 *   subnormal   --subnormals uniformly random subnormal patterns
 *
 * Exit status: 0 if every answer matched and no decline is in "other"; 1
 * otherwise; 2 on a usage or oracle error.
 *
 *   build/harness/parsecheck [--count N] [--seed S] [--subnormals N]
 *                            [--no-structured]
 *
 * Harness code, not the implementation: no Lean twin (docs/TESTING.md). */
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "inputs.h"
#include "oracle.h"
#include "uscale.h"
#include "uscale_mul.h"
#include "uscale_pow10.h"

__extension__ typedef unsigned __int128 u128;

enum outcome {
    O_MATCH, O_MISMATCH, O_TABLE, O_ZINF, O_STRADDLE, O_OTHER, NOUT
};
enum kind {
    K_SHORT, K_N, K_MID, K_NEAR, K_WIDE, K_LONG, K_LMID, K_LTAIL, NKIND
};

static const char *const outcome_name[NOUT] = {
    "match", "mismatch", "decl:table", "decl:0/inf", "decl:straddle",
    "decl:other",
};
static const char *const kind_name[NKIND] = {
    "short", "n", "mid", "near", "wide", "long", "lmid", "ltail",
};

static unsigned long long tally[NKIND][NOUT];
static int shown;

#define NELEMS(a) (sizeof(a) / sizeof((a)[0]))

/* Parses d * 10^p both ways and tallies the outcome. Returns 0, or -1 if
   Gay's parser did not read the whole string. */
static int
check(uint64_t d, int p, enum kind k)
{
    char s[64], *end;
    uint64_t ours = 0, gay;
    double g;
    int r;

    if (d == 0) {
        return 0;
    }
    snprintf(s, sizeof s, "%" PRIu64 "e%d", d, p);
    g = oracle_strtod(s, &end);
    if (*end != '\0') {
        fprintf(stderr, "parsecheck: _Py_dg_strtod stopped early in %s\n", s);
        return -1;
    }
    gay = double_to_bits(g);
    r = uscale_strtod_digits(d, p, &ours);
    if (r == 0) {
        if (ours == gay) {
            tally[k][O_MATCH]++;
            return 0;
        }
        tally[k][O_MISMATCH]++;
        if (shown++ < 20) {
            printf("MISMATCH %s: ours 0x%016" PRIx64 ", Gay 0x%016" PRIx64
                   " (%s)\n", s, ours, gay, kind_name[k]);
        }
        return 0;
    }
    if (p < USCALE_POW10_MIN || p > USCALE_POW10_MAX) {
        tally[k][O_TABLE]++;
    }
    else if (g == 0 || isinf(g)) {
        tally[k][O_ZINF]++;
    }
    else {
        tally[k][O_OTHER]++;
        if (shown++ < 20) {
            printf("declined %s: Gay 0x%016" PRIx64 " (%s)\n", s, gay,
                   kind_name[k]);
        }
    }
    return 0;
}

/* Whether d * 10^p, parsed by Gay, is 0 or infinity. */
static int
gay_zinf(uint64_t d, int p)
{
    char s[64];
    double g;

    snprintf(s, sizeof s, "%" PRIu64 "e%d", d, p);
    g = oracle_strtod(s, NULL);
    return g == 0 || isinf(g);
}

/* Parses the decimal sig * 10^p both ways, sig being nd digits with the
   first nonzero, and tallies the outcome. The core gets what the router
   of tools/dtoa_strtod.patch gives it: trailing zeros stripped, then
   uscale_strtod_digits for at most 19 digits, or uscale_strtod_trunc of the
   first 19. Returns 0, or -1 if Gay's parser did not read the whole string. */
static int
check_str(const char *sig, int nd, int p, enum kind k)
{
    char s[ORACLE_MAX_DIGITS + 32], *end;
    uint64_t d = 0, ours = 0, gay, lo, hi;
    double g;
    int n = nd, q, r;

    snprintf(s, sizeof s, "%.*se%d", nd, sig, p);
    g = oracle_strtod(s, &end);
    if (*end != '\0') {
        fprintf(stderr, "parsecheck: _Py_dg_strtod stopped early in %s\n", s);
        return -1;
    }
    gay = double_to_bits(g);
    while (n > 0 && sig[n - 1] == '0') {
        n--;
    }
    if (n == 0) {
        return 0;
    }
    q = p + (nd - n);
    for (int i = 0; i < n && i < 19; i++) {
        d = d * 10 + (uint64_t)(sig[i] - '0');
    }
    if (n <= 19) {
        r = uscale_strtod_digits(d, q, &ours);
    }
    else {
        q += n - 19;
        r = uscale_strtod_trunc(d, q, &ours);
    }
    if (r == 0) {
        if (ours == gay) {
            tally[k][O_MATCH]++;
            return 0;
        }
        tally[k][O_MISMATCH]++;
        if (shown++ < 20) {
            printf("MISMATCH %.60s: ours 0x%016" PRIx64 ", Gay 0x%016" PRIx64
                   " (%s)\n", s, ours, gay, kind_name[k]);
        }
        return 0;
    }
    if (q < USCALE_POW10_MIN || q > USCALE_POW10_MAX) {
        tally[k][O_TABLE]++;
        return 0;
    }
    if (g == 0 || isinf(g)) {
        tally[k][O_ZINF]++;
        return 0;
    }
    if (n > 19) {
        int rl = uscale_strtod_digits(d, q, &lo);
        int rh = uscale_strtod_digits(d + 1, q, &hi);

        if (rl == 0 && rh == 0 && lo != hi) {
            tally[k][O_STRADDLE]++;
            return 0;
        }
        if ((rl != 0 && gay_zinf(d, q)) || (rh != 0 && gay_zinf(d + 1, q))) {
            tally[k][O_ZINF]++;
            return 0;
        }
    }
    tally[k][O_OTHER]++;
    if (shown++ < 20) {
        printf("declined %.60s: Gay 0x%016" PRIx64 " (%s)\n", s, gay,
               kind_name[k]);
    }
    return 0;
}

/* v in decimal into buf, without a terminator; returns the digit count. */
static int
u128_digits(u128 v, char *buf)
{
    char t[40];
    int n = 0;

    do {
        t[n++] = (char)('0' + (int)(v % 10));
        v /= 10;
    } while (v != 0);
    for (int i = 0; i < n; i++) {
        buf[i] = t[n - 1 - i];
    }
    return n;
}

/* The decimal v * 10^p, v < 10^38, through check_str. */
static int
check_u128(u128 v, int p, enum kind k)
{
    char buf[40];

    if (v == 0) {
        return 0;
    }
    return check_str(buf, u128_digits(v, buf), p, k);
}

#define TRY(call) do { if ((call) != 0) return -1; } while (0)

static uint64_t
digits_value(const char *digits, int n)
{
    uint64_t d = 0;

    for (int i = 0; i < n; i++) {
        d = d * 10 + (uint64_t)(digits[i] - '0');
    }
    return d;
}

static uint64_t
pow10_64(int n)
{
    uint64_t t = 1;

    while (n-- > 0) {
        t *= 10;
    }
    return t;
}

/* x correctly rounded to n <= 36 digits, as the integer a with
   x ~= a * 10^*ex. Returns -1 on an oracle error. */
static int
digits_n(double x, int n, u128 *a, int *ex)
{
    struct dtoa_out o;
    u128 v = 0;

    if (oracle_dtoa(x, 2, n, &o) != 0) {
        return -1;
    }
    for (int i = 0; i < n; i++) {
        v = v * 10 + (u128)(i < o.len ? o.digits[i] - '0' : 0);
    }
    *a = v;
    *ex = o.decpt - n;
    return 0;
}

static int
digits25(double x, u128 *a, int *ex)
{
    return digits_n(x, 25, a, ex);
}

/* More than 19 digits (D-43): the long, lmid and ltail kinds. */
static int
check_long(double x, uint64_t *rng)
{
    static const int ns[] = {20, 21, 25, 30, 36};
    double y = nextafter(x, INFINITY);
    struct dtoa_out o;
    char buf[64];
    u128 a, b;
    int ea, eb, len;

    for (size_t i = 0; i < NELEMS(ns); i++) {
        TRY(digits_n(x, ns[i], &a, &ea));
        TRY(check_u128(a, ea, K_LONG));
        TRY(check_u128(a - 1, ea, K_LONG));
        TRY(check_u128(a + 1, ea, K_LONG));
    }
    if (!isinf(y)) {
        TRY(digits_n(x, 36, &a, &ea));
        TRY(digits_n(y, 36, &b, &eb));
        if (eb > ea) {
            b *= 10;
        }
        /* (a + b) / 2 at 10^ea is (a + b) * 5 at 10^(ea - 1), below
           5.5 * 10^37 */
        TRY(check_u128((a + b) * 5, ea - 1, K_LMID));
        TRY(check_u128((a + b) * 5 - 1, ea - 1, K_LMID));
        TRY(check_u128((a + b) * 5 + 1, ea - 1, K_LMID));
    }
    if (oracle_dtoa(x, 0, 0, &o) != 0) {
        return -1;
    }
    len = o.len;
    memcpy(buf, o.digits, (size_t)len);
    for (int i = rng_range(rng, 3, 20); i > 0; i--) {
        buf[len++] = (char)('0' + (int)(rng_next(rng) % 10));
    }
    return check_str(buf, len, o.decpt - len, K_LTAIL);
}

/* The halfway point between x and the next double up, cut to n = 16..19
   significant digits, and the cut plus one. */
static int
check_mid(double x)
{
    double y = nextafter(x, INFINITY);
    u128 a, b, m, t;
    int ea, eb, k;

    if (isinf(y)) {
        return 0;
    }
    TRY(digits25(x, &a, &ea));
    TRY(digits25(y, &b, &eb));
    /* eb is ea or ea + 1; (a + b) / 2 at 10^ea is (a + b) * 5 at 10^(ea-1). */
    if (eb > ea) {
        b *= 10;
    }
    m = (a + b) * 5;
    for (k = 0, t = m; t != 0; t /= 10) {
        k++;
    }
    for (int n = 16; n <= 19; n++) {
        u128 q = m;
        int p = ea - 1;

        for (int i = 0; i < k - n; i++) {
            q /= 10;
            p++;
        }
        TRY(check((uint64_t)q, p, K_MID));
        TRY(check((uint64_t)q + 1, p, K_MID));
    }
    return 0;
}

static int
check_double(uint64_t bits, uint64_t *rng)
{
    double x = bits_to_double(bits);
    struct dtoa_out o;

    if (!isfinite(x) || x <= 0) {
        return 0;
    }
    if (oracle_dtoa(x, 0, 0, &o) != 0) {
        return -1;
    }
    TRY(check(digits_value(o.digits, o.len), o.decpt - o.len, K_SHORT));
    for (int n = 16; n <= 19; n++) {
        uint64_t d;
        int p;

        if (oracle_dtoa(x, 2, n, &o) != 0) {
            return -1;
        }
        /* mode 2 strips trailing zeros: put them back, for n digits */
        d = digits_value(o.digits, o.len) * pow10_64(n - o.len);
        p = o.decpt - n;
        TRY(check(d, p, K_N));
        TRY(check(d - 1, p, K_N));
        TRY(check(d + 1, p, K_N));
    }
    TRY(check_mid(x));
    {
        uint64_t r = rng_next(rng);
        int nd = rng_range(rng, 1, 20);
        uint64_t d = nd == 20 ? r | UINT64_C(1) << 63
                              : r % pow10_64(nd) + (nd > 1 ? pow10_64(nd - 1) : 1);
        int dd = 0;

        for (uint64_t t = d; t != 0; t /= 10) {
            dd++;
        }
        if (oracle_dtoa(x, 0, 0, &o) != 0) {
            return -1;
        }
        TRY(check(d, o.decpt - dd + rng_range(rng, -1, 1), K_NEAR));
        TRY(check(rng_next(rng) % pow10_64(19) + 1, rng_range(rng, -360, 360),
                  K_WIDE));
    }
    return check_long(x, rng);
}

static int
run_boundaries(uint64_t *rng)
{
    static const uint64_t fracs[] = {0, 1, 2, (UINT64_C(1) << 52) - 2,
                                     (UINT64_C(1) << 52) - 1};

    for (uint64_t e = 1; e <= 2046; e++) {
        for (size_t i = 0; i < NELEMS(fracs); i++) {
            TRY(check_double(e << 52 | fracs[i], rng));
        }
    }
    for (int s = 0; s <= 52; s++) {
        uint64_t p = UINT64_C(1) << s;

        TRY(check_double(p - 1, rng));
        TRY(check_double(p, rng));
        TRY(check_double(p + 1, rng));
    }
    return 0;
}

static void
usage(void)
{
    fprintf(stderr, "usage: parsecheck [--count N] [--seed S] "
                    "[--subnormals N] [--no-structured]\n");
    exit(2);
}

static double
now(void)
{
    struct timespec ts;

    timespec_get(&ts, TIME_UTC);
    return (double)ts.tv_sec + ts.tv_nsec * 1e-9;
}

int
main(int argc, char **argv)
{
    unsigned long long count = 100000, nsub = 10000;
    uint64_t seed = 20261128, rng, drng;
    int structured = 1;
    double t0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--no-structured") == 0) {
            structured = 0;
            continue;
        }
        if (i + 1 >= argc) {
            usage();
        }
        if (strcmp(argv[i], "--count") == 0) {
            count = strtoull(argv[++i], NULL, 10);
        }
        else if (strcmp(argv[i], "--seed") == 0) {
            seed = strtoull(argv[++i], NULL, 10);
        }
        else if (strcmp(argv[i], "--subnormals") == 0) {
            nsub = strtoull(argv[++i], NULL, 10);
        }
        else {
            usage();
        }
    }
    if (oracle_init() != 0) {
        return 2;
    }
    drng = seed ^ 0x7061727365636b21u;      /* the decimals' stream */
    t0 = now();
    if (structured) {
        size_t n;
        double *xs = structured_inputs(&n);

        if (xs == NULL) {
            fprintf(stderr, "parsecheck: out of memory\n");
            return 2;
        }
        for (size_t k = 0; k < n; k++) {
            if (check_double(double_to_bits(xs[k]), &drng) != 0) {
                return 2;
            }
        }
        free(xs);
        if (run_boundaries(&drng) != 0) {
            return 2;
        }
    }
    rng = seed;
    for (unsigned long long k = 0; k < count; k++) {
        uint64_t b = rng_next(&rng) & ~(UINT64_C(1) << 63);

        if (check_double(b, &drng) != 0) {
            return 2;
        }
    }
    for (unsigned long long k = 0; k < nsub; k++) {
        uint64_t b = rng_next(&rng) & ((UINT64_C(1) << 52) - 1);

        if (check_double(b, &drng) != 0) {
            return 2;
        }
    }

    printf("parsecheck: uscale_strtod_digits and uscale_strtod_trunc vs "
           "_Py_dg_strtod (CPython %s), "
           "multiply: %s\n"
           "parsecheck: seed %" PRIu64 ", %s, %llu random + %llu subnormal "
           "doubles, %.1f s\n",
           CPYTHON_COMMIT, USCALE_MUL_IMPL, seed,
           structured ? "structured and boundaries" : "no structured",
           count, nsub, now() - t0);
    printf("%-6s", "kind");
    for (int o = 0; o < NOUT; o++) {
        printf(" %12s", outcome_name[o]);
    }
    printf("\n");
    unsigned long long bad = 0, answered = 0, total = 0, other = 0;
    for (int k = 0; k < NKIND; k++) {
        printf("%-6s", kind_name[k]);
        for (int o = 0; o < NOUT; o++) {
            printf(" %12llu", tally[k][o]);
            total += tally[k][o];
        }
        printf("\n");
        bad += tally[k][O_MISMATCH];
        answered += tally[k][O_MATCH] + tally[k][O_MISMATCH];
        other += tally[k][O_OTHER];
    }
    oracle_fini();
    if (bad || other) {
        printf("parsecheck: FAIL, %llu mismatches in %llu answers, %llu "
               "other declines\n", bad, answered, other);
        return 1;
    }
    printf("parsecheck: OK, all %llu answers matched, of %llu decimals, "
           "and no other declines\n", answered, total);
    return 0;
}
