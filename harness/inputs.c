/* See inputs.h. Harness code, not the implementation: no Lean twin. */
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "inputs.h"

uint64_t
rng_next(uint64_t *state)
{
    uint64_t z = (*state += 0x9e3779b97f4a7c15u);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
    return z ^ (z >> 31);
}

int
rng_range(uint64_t *state, int lo, int hi)
{
    uint64_t span = (uint64_t)((int64_t)hi - lo) + 1;
    return (int)((int64_t)lo + (int64_t)(rng_next(state) % span));
}

double
bits_to_double(uint64_t bits)
{
    double x;
    memcpy(&x, &bits, sizeof x);
    return x;
}

uint64_t
double_to_bits(double x)
{
    uint64_t bits;
    memcpy(&bits, &x, sizeof bits);
    return bits;
}

struct vec {
    double *v;
    size_t n, cap;
    int oom;
};

static void
push(struct vec *a, double x)
{
    if (a->oom) {
        return;
    }
    if (a->n == a->cap) {
        size_t cap = a->cap ? 2 * a->cap : 1024;
        double *v = realloc(a->v, cap * sizeof *v);
        if (v == NULL) {
            a->oom = 1;
            return;
        }
        a->v = v;
        a->cap = cap;
    }
    a->v[a->n++] = x;
}

/* x and its neighbours up to k steps away in each direction. */
static void
push_near(struct vec *a, double x, int k)
{
    double lo = x, hi = x;
    push(a, x);
    for (int i = 0; i < k; i++) {
        lo = nextafter(lo, -INFINITY);
        hi = nextafter(hi, INFINITY);
        push(a, lo);
        push(a, hi);
    }
}

double *
structured_inputs(size_t *n)
{
    struct vec a = {0};
    char buf[64];

    /* Zeros, infinities, NaNs, with and without payloads. */
    push(&a, 0.0);
    push(&a, INFINITY);
    push(&a, bits_to_double(0x7ff8000000000000u));  /* quiet NaN */
    push(&a, bits_to_double(0x7ff8000000000001u));
    push(&a, bits_to_double(0x7ff0000000000001u));  /* signalling NaN */
    push(&a, bits_to_double(0x7fffffffffffffffu));

    /* Every power of two, 2^-1074 to 2^1023, with one neighbour each side. */
    for (int e = -1074; e <= 1023; e++) {
        push_near(&a, ldexp(1.0, e), 1);
    }

    /* Subnormal and normal boundaries, and the ends of the range. */
    push_near(&a, bits_to_double(0x0000000000000001u), 3);  /* 5e-324 */
    push_near(&a, bits_to_double(0x000fffffffffffffu), 3);  /* largest subnormal */
    push_near(&a, DBL_MIN, 3);                               /* 2^-1022 */
    push_near(&a, DBL_MAX, 3);

    /* Powers of ten from the literal, and their neighbours. */
    for (int k = -325; k <= 308; k++) {
        snprintf(buf, sizeof buf, "1e%d", k);
        push_near(&a, strtod(buf, NULL), 2);
    }
    /* Integers near powers of ten, while they are exact. */
    for (int k = 1; k <= 15; k++) {
        double p = pow(10.0, k);
        for (int d = -5; d <= 5; d++) {
            push(&a, p + d);
        }
    }

    /* Edge floats from docs/PROOF.md and other classics. */
    static const char *const edges[] = {
        "0.1", "0.2", "0.3", "0.5", "1.5", "2.5", "0.125", "0.375", "1234.5",
        "5e-324", "2.2250738585072014e-308", "1.7976931348623157e308",
        "1e23", "9.999999999999999e22", "8.41e21", "5e-310", "9007199254740993",
        "123456789012345678", "0.3333333333333333", "2.675", "1.005",
    };
    for (size_t i = 0; i < sizeof edges / sizeof edges[0]; i++) {
        push_near(&a, strtod(edges[i], NULL), 2);
    }

    /* Mode 0 ties: x = 2^b + j * ulp(2^b), for binades below 2^53 where
     * two shortest candidates can be equally close (docs/SPEC.md SPEC_01). */
    for (int b = 30; b <= 52; b++) {
        double p = ldexp(1.0, b), ulp = ldexp(1.0, b - 52);
        for (int j = 1; j <= 32; j++) {
            push(&a, p + j * ulp);
        }
    }

    /* Mode 3 and round ties: k + 1/2 at various scales. */
    for (int j = 0; j < 64; j++) {
        push(&a, j + 0.5);
        push(&a, (j + 0.5) / 8.0);
        push(&a, (2 * j + 1) * 5.0);
    }

    /* Every value again, negated. */
    size_t half = a.n;
    for (size_t i = 0; i < half; i++) {
        push(&a, -a.v[i]);
    }

    if (a.oom) {
        free(a.v);
        return NULL;
    }
    *n = a.n;
    return a.v;
}
