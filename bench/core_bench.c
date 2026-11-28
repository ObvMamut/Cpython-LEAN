/* bench/core_bench.c: the digit generation alone, in ns per call
 * (docs/TESTING.md#benchmarks).
 *
 * bench_format.py times whole Python operations, where the digit code is a
 * part of the cost and a change of a few percent in it is lost in the noise.
 * This driver times the calls themselves on the same four input classes:
 * random bit patterns, financial values, scientific values and integer
 * valued floats, 10,000 of each. Each figure is the minimum over the rounds
 * of one pass over a class, divided by the number of calls.
 *
 * Built two ways by harness/Makefile:
 *   core_bench, core_bench_portable   c/uscale.c directly:
 *       uscale_dtoa_short, and uscale_dtoa_fixed in modes 2 and 3
 *   core_bench_dtoa[_patched]         _Py_dg_dtoa and _Py_dg_freedtoa from
 *       a CPython build (-DCORE_BENCH_DTOA): the baseline's, or the one
 *       tools/cpython_uscale.sh builds
 * The rows are "<class> / <op>" with op short (mode 0), .17g (mode 2, 17
 * digits), .4f (mode 3, 4), round 2 (mode 3, 2, the dtoa call inside
 * round(x, 2)) and .25g (mode 2, 25 digits: past FixedWidth's 18, so the
 * decimal exponent and the exact path). --json writes them in bench_format.py's format, so
 * bench/compare.py compares two runs. --row "<class> / <op>" runs that row
 * alone, for an instruction count under valgrind (D-30).
 *
 * Harness code, not the implementation: no Lean twin (docs/TESTING.md). */
#ifdef CORE_BENCH_DTOA
#  include "Python.h"             /* first; it sets _POSIX_C_SOURCE */
#  include "pycore_dtoa.h"        /* _Py_dg_dtoa, _Py_dg_freedtoa */
#  include "oracle.h"             /* oracle_init, oracle_fini */
#else
#  define _POSIX_C_SOURCE 199309L /* clock_gettime */
#  include "uscale.h"
#endif

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "inputs.h"

#define N_INPUTS 10000

static const char *const class_names[] = {
    "random bits", "financial", "scientific", "integer",
};
#define N_CLASSES 4

struct op {
    const char *name;
    int mode, ndigits;
};

static const struct op ops[] = {
    {"short", 0, 0}, {".4f", 3, 4}, {".17g", 2, 17}, {"round 2", 3, 2},
    {".25g", 2, 25},
};
#define N_OPS 5

/* The classes, as bench_format.py builds them, with zero left out (the
 * router returns it before the core is called) and the sign cleared. */
static double
make_input(int cls, uint64_t *rng)
{
    for (;;) {
        double x = 0;

        switch (cls) {
        case 0: {
            uint64_t b = rng_next(rng) & ~(UINT64_C(1) << 63);

            if ((b >> 52) == 0x7ff) {
                continue;
            }
            x = bits_to_double(b);
            break;
        }
        case 1:
            x = rng_range(rng, 0, 99999999) / 100.0;
            break;
        case 2: {
            char s[32];
            int digits = rng_range(rng, 1, 6);
            int lo = 1;

            for (int i = 1; i < digits; i++) {
                lo *= 10;
            }
            snprintf(s, sizeof s, "%de%d", rng_range(rng, lo, lo * 10 - 1),
                     rng_range(rng, -30, 30) - digits + 1);
            x = strtod(s, NULL);
            break;
        }
        default:
            x = (double)(rng_next(rng) >> 11);
            break;
        }
        if (x != 0) {
            return x;
        }
    }
}

static double
now_ns(void)
{
    struct timespec t;

    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

/* One pass of op over xs; returns a checksum, so that no call is dropped. */
static unsigned long
run(const struct op *op, const double *xs, int n)
{
    unsigned long sum = 0;

    for (int i = 0; i < n; i++) {
        int decpt = 0, len;
#ifdef CORE_BENCH_DTOA
        int sign;
        char *end;
        char *s = _Py_dg_dtoa(xs[i], op->mode, op->ndigits, &decpt, &sign,
                              &end);

        if (s == NULL) {
            fprintf(stderr, "core_bench: _Py_dg_dtoa returned NULL\n");
            exit(1);
        }
        len = (int)(end - s);
        sum += (unsigned long)(len > 0 ? s[0] : 0);
        _Py_dg_freedtoa(s);
#else
        char buf[USCALE_FIXED_BUFSIZE];

        if (op->mode == 0) {
            len = uscale_dtoa_short(xs[i], buf, &decpt);
        }
        else {
            len = uscale_dtoa_fixed(xs[i], op->mode, op->ndigits, buf,
                                    sizeof buf, &decpt);
        }
        if (len < 0) {
            fprintf(stderr, "core_bench: the core refused a call\n");
            exit(1);
        }
        sum += (unsigned long)(len > 0 ? buf[0] : 0);
#endif
        sum += (unsigned long)len + (unsigned long)decpt;
    }
    return sum;
}

int
main(int argc, char **argv)
{
    uint64_t seed = 20261127;
    int rounds = 15;
    const char *json = NULL, *only = NULL;
    static double xs[N_CLASSES][N_INPUTS];
    double best[N_CLASSES][N_OPS];
    unsigned long check = 0;
    FILE *f;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
            seed = strtoull(argv[++i], NULL, 10);
        }
        else if (strcmp(argv[i], "--rounds") == 0 && i + 1 < argc) {
            rounds = atoi(argv[++i]);
        }
        else if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) {
            json = argv[++i];
        }
        else if (strcmp(argv[i], "--row") == 0 && i + 1 < argc) {
            only = argv[++i];
        }
        else {
            fprintf(stderr, "usage: %s [--seed S] [--rounds R] "
                    "[--json PATH] [--row ROW]\n", argv[0]);
            return 2;
        }
    }
#ifdef CORE_BENCH_DTOA
    if (oracle_init() != 0) {
        fprintf(stderr, "core_bench: could not start the interpreter\n");
        return 1;
    }
#endif
    for (int c = 0; c < N_CLASSES; c++) {
        uint64_t rng = seed;

        for (int i = 0; i < N_INPUTS; i++) {
            xs[c][i] = make_input(c, &rng);
        }
    }
    for (int c = 0; c < N_CLASSES; c++) {
        for (int o = 0; o < N_OPS; o++) {
            best[c][o] = 1e300;
        }
    }
    /* Rounds outermost, so that a slow moment of the machine spreads over
       every row instead of spoiling one. */
    for (int r = 0; r < rounds; r++) {
        for (int c = 0; c < N_CLASSES; c++) {
            for (int o = 0; o < N_OPS; o++) {
                char row[64];
                double t0;

                snprintf(row, sizeof row, "%s / %s", class_names[c],
                         ops[o].name);
                if (only != NULL && strcmp(row, only) != 0) {
                    continue;
                }
                t0 = now_ns();

                check += run(&ops[o], xs[c], N_INPUTS);
                t0 = (now_ns() - t0) / N_INPUTS;
                if (t0 < best[c][o]) {
                    best[c][o] = t0;
                }
            }
        }
    }
#ifdef CORE_BENCH_DTOA
    oracle_fini();
#endif
    for (int c = 0; c < N_CLASSES; c++) {
        for (int o = 0; o < N_OPS; o++) {
            if (best[c][o] < 1e300) {
                printf("%-12s / %-8s %8.1f ns\n", class_names[c],
                       ops[o].name, best[c][o]);
            }
        }
    }
    printf("checksum %lu\n", check);
    if (json != NULL) {
        f = fopen(json, "w");
        if (f == NULL) {
            perror(json);
            return 1;
        }
        const char *sep = "";

        fprintf(f, "{\"seed\": %llu, \"rounds\": %d, \"ns_per_call\": {",
                (unsigned long long)seed, rounds);
        for (int c = 0; c < N_CLASSES; c++) {
            for (int o = 0; o < N_OPS; o++) {
                if (best[c][o] < 1e300) {
                    fprintf(f, "%s\"%s / %s\": %.2f", sep, class_names[c],
                            ops[o].name, best[c][o]);
                    sep = ", ";
                }
            }
        }
        fprintf(f, "}}\n");
        fclose(f);
    }
    return 0;
}
