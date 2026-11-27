/* diffcheck: c/uscale.c against Gay's _Py_dg_dtoa, mode 0 (docs/TESTING.md).
 *
 * For every finite nonzero input x, calls uscale_dtoa_short(|x|) and
 * _Py_dg_dtoa(|x|, 0, 0) from the pinned CPython build, and compares the
 * digit strings and decpt byte for byte. The router sets the sign itself,
 * so it is not compared here. Zeros, infinities and NaNs are counted and
 * skipped: the router returns them before it calls uscale.
 *
 * Inputs: the structured list from inputs.c, then --count uniformly random
 * 64-bit patterns from --seed.
 *
 * Counters, each input in exactly one:
 *   match       same digits and decpt
 *   mismatch    different digits or decpt, or a malformed result (length,
 *               leading or trailing zero, a write past USCALE_SHORT_BUFSIZE)
 *   unhandled   the core returned a negative value (the stub always does)
 *   skipped     zero, infinity or NaN
 *
 * Exit status: 0 if every case matched; 1 on any mismatch; 3 if nothing
 * mismatched but some cases were unhandled; 2 on a usage or oracle error.
 *
 *   build/harness/diffcheck [--count N] [--seed S]
 *   build/harness/diffcheck --probe X [X ...]    X in hex (0x...) or decimal
 *
 * Harness code, not the implementation: no Lean twin (docs/TESTING.md). */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "inputs.h"
#include "oracle.h"
#include "uscale.h"

#define MAX_SHOWN 20
#define CANARY 0x5a
#define SLACK 16            /* bytes after the buffer, to catch overruns */

enum outcome { O_MATCH, O_MISMATCH, O_UNHANDLED, O_SKIPPED, NOUT };
static const char *const outcome_name[NOUT] = {
    "match",
    "mismatch",
    "unhandled (core returned -1)",
    "skipped (0, inf, nan)",
};

struct tally {
    unsigned long long n[NOUT];
    int shown;
};

struct ours {
    int ret;                        /* uscale_dtoa_short's return value */
    int decpt;
    char buf[USCALE_SHORT_BUFSIZE + SLACK];
};

static int
is_finite_nonzero(uint64_t mag)
{
    return mag != 0 && mag < 0x7ff0000000000000u;
}

static void
run_ours(double ax, struct ours *o)
{
    memset(o->buf, CANARY, sizeof o->buf);
    o->decpt = -99999;
    o->ret = uscale_dtoa_short(ax, o->buf, &o->decpt);
}

/* NULL if the result is well formed, else what is wrong with it. */
static const char *
malformed(const struct ours *o)
{
    for (size_t i = USCALE_SHORT_BUFSIZE; i < sizeof o->buf; i++) {
        if ((unsigned char)o->buf[i] != CANARY) {
            return "wrote past USCALE_SHORT_BUFSIZE";
        }
    }
    if (o->ret < 1 || o->ret > USCALE_SHORT_BUFSIZE - 1) {
        return "return value out of 1..17";
    }
    if (o->buf[o->ret] != '\0' || (int)strlen(o->buf) != o->ret) {
        return "return value is not strlen(buf)";
    }
    for (int i = 0; i < o->ret; i++) {
        if (o->buf[i] < '0' || o->buf[i] > '9') {
            return "non-digit";
        }
    }
    if (o->buf[0] == '0') {
        return "leading zero";
    }
    if (o->buf[o->ret - 1] == '0') {
        return "trailing zero";
    }
    return NULL;
}

static void
show(const char *what, uint64_t mag, const struct dtoa_out *want,
     const struct ours *got)
{
    printf("MISMATCH (%s) x = %.17g (0x%016" PRIx64 ")\n"
           "  _Py_dg_dtoa        \"%s\" decpt %d\n",
           what, bits_to_double(mag), mag, want->digits, want->decpt);
    /* Bounded, since the string may lack its NUL. Untouched slack is Z. */
    printf("  uscale_dtoa_short  \"%.*s\" decpt %d, returned %d\n",
           (int)sizeof got->buf, got->buf, got->decpt, got->ret);
}

static int
check(double x, struct tally *t)
{
    uint64_t mag = double_to_bits(x) & 0x7fffffffffffffffu;
    double ax = bits_to_double(mag);
    struct dtoa_out want;
    struct ours got;
    const char *bad;

    if (!is_finite_nonzero(mag)) {
        t->n[O_SKIPPED]++;
        return 0;
    }
    if (oracle_dtoa(ax, 0, 0, &want) != 0) {
        fprintf(stderr, "diffcheck: _Py_dg_dtoa failed for 0x%016" PRIx64 "\n",
                mag);
        return -1;
    }
    run_ours(ax, &got);
    if (got.ret < 0) {
        t->n[O_UNHANDLED]++;
        return 0;
    }
    bad = malformed(&got);
    if (bad == NULL && (got.decpt != want.decpt
                        || strcmp(got.buf, want.digits) != 0))
    {
        bad = "digits or decpt";
    }
    if (bad == NULL) {
        t->n[O_MATCH]++;
        return 0;
    }
    t->n[O_MISMATCH]++;
    if (t->shown++ < MAX_SHOWN) {
        show(bad, mag, &want, &got);
    }
    return 0;
}

static double
parse_value(const char *arg)
{
    if (arg[0] == '0' && (arg[1] == 'x' || arg[1] == 'X')) {
        return bits_to_double(strtoull(arg, NULL, 16));
    }
    return strtod(arg, NULL);
}

/* Both results for each X, raw. */
static int
probe(int argc, char **argv)
{
    for (int i = 2; i < argc; i++) {
        double x = parse_value(argv[i]);
        uint64_t mag = double_to_bits(x) & 0x7fffffffffffffffu;
        struct dtoa_out want;
        struct ours got;

        printf("x = %.17g (0x%016" PRIx64 "), |x| = 0x%016" PRIx64 "\n",
               x, double_to_bits(x), mag);
        if (!is_finite_nonzero(mag)) {
            printf("  skipped: zero, infinity or NaN\n");
            continue;
        }
        if (oracle_dtoa(bits_to_double(mag), 0, 0, &want) != 0) {
            fprintf(stderr, "diffcheck: _Py_dg_dtoa failed\n");
            return 2;
        }
        run_ours(bits_to_double(mag), &got);
        printf("  _Py_dg_dtoa        \"%s\" decpt %d\n",
               want.digits, want.decpt);
        if (got.ret < 0) {
            printf("  uscale_dtoa_short  returned %d (unhandled)\n", got.ret);
        }
        else {
            const char *bad = malformed(&got);
            printf("  uscale_dtoa_short  \"%.*s\" decpt %d, returned %d%s%s\n",
                   (int)sizeof got.buf, got.buf, got.decpt, got.ret,
                   bad ? ", malformed: " : "", bad ? bad : "");
        }
    }
    return 0;
}

static void
usage(void)
{
    fprintf(stderr,
            "usage: diffcheck [--count N] [--seed S]\n"
            "       diffcheck --probe X [X ...]  (X: hex 0x... or decimal)\n");
    exit(2);
}

int
main(int argc, char **argv)
{
    unsigned long long count = 1000000;
    uint64_t seed = 20261127, rng;
    struct tally ts = {{0}, 0}, tr = {{0}, 0};
    int status;

    if (argc > 1 && strcmp(argv[1], "--probe") == 0) {
        if (argc == 2) {
            usage();
        }
        if (oracle_init() != 0) {
            return 2;
        }
        status = probe(argc, argv);
        oracle_fini();
        return status;
    }
    for (int i = 1; i < argc; i += 2) {
        if (i + 1 >= argc) {
            usage();
        }
        if (strcmp(argv[i], "--count") == 0) {
            count = strtoull(argv[i + 1], NULL, 10);
        }
        else if (strcmp(argv[i], "--seed") == 0) {
            seed = strtoull(argv[i + 1], NULL, 10);
        }
        else {
            usage();
        }
    }
    if (oracle_init() != 0) {
        return 2;
    }

    clock_t t0 = clock();
    size_t nstruct;
    double *xs = structured_inputs(&nstruct);
    if (xs == NULL) {
        fprintf(stderr, "diffcheck: out of memory\n");
        return 2;
    }
    for (size_t k = 0; k < nstruct; k++) {
        if (check(xs[k], &ts) != 0) {
            return 2;
        }
    }
    free(xs);
    rng = seed;
    for (unsigned long long k = 0; k < count; k++) {
        if (check(bits_to_double(rng_next(&rng)), &tr) != 0) {
            return 2;
        }
    }

    printf("diffcheck: mode 0, uscale_dtoa_short vs _Py_dg_dtoa (CPython %s), "
           "seed %" PRIu64 ", %zu structured + %llu random inputs, %.1f s\n",
           CPYTHON_COMMIT, seed, nstruct, count,
           (double)(clock() - t0) / CLOCKS_PER_SEC);
    printf("%-30s %12s %12s %12s\n",
           "outcome", "structured", "random", "total");
    for (int o = 0; o < NOUT; o++) {
        printf("%-30s %12llu %12llu %12llu\n", outcome_name[o],
               ts.n[o], tr.n[o], ts.n[o] + tr.n[o]);
    }
    oracle_fini();

    unsigned long long bad = ts.n[O_MISMATCH] + tr.n[O_MISMATCH];
    unsigned long long unhandled = ts.n[O_UNHANDLED] + tr.n[O_UNHANDLED];
    if (bad) {
        printf("diffcheck: FAIL, %llu mismatches\n", bad);
        return 1;
    }
    if (unhandled) {
        printf("diffcheck: INCOMPLETE, no mismatches, but the core did not "
               "handle %llu cases\n", unhandled);
        return 3;
    }
    printf("diffcheck: OK, every case matched\n");
    return 0;
}
