/* tests/big_test.c: c/uscale.c's big_divmod against a bit-by-bit reference
 * (docs/TESTING.md; D-30).
 *
 * big_divmod is Knuth's Algorithm D. The exact path checks it on every
 * call diffcheck makes, but random inputs almost never take its add-back
 * step D6: about 2 in 2^32 quotient limbs do. So this program divides
 * three sets of inputs both ways, with big_divmod and with schoolbook
 * binary long division, the method big_divmod replaced, and compares the
 * quotient and the remainder:
 *   A  a family that takes D6 on purpose (below);
 *   S  structured limbs: 0, 1, 2^31 - 1, 2^31, 2^32 - 1 and random ones,
 *      the patterns where carries and borrows run across limbs;
 *   E  the exact path's own shapes, num = m * 2^a * 5^b and
 *      den = 2^c * 5^d.
 *
 * The family A. With n >= 3 limbs in den, s in [0, 31] and 1 <= t, w with
 * t < 2^(32(n - 2) - s) and w < 2t:
 *   den = 2^(32n - 1 - s) + t,   num = 2^(32n - s) + w.
 * D1 shifts both by s: V = 2^(32n - 1) + t * 2^s, U = 2^(32n) + w * 2^s.
 * At j = 0, D3 sees u[n] = 1, u[n - 1] = 0 and v[n - 1] = 2^31, so
 * qhat = 2 and rhat = 0; v[n - 2] = 0, as t * 2^s is below limb n - 2, so
 * the test of D3 leaves qhat at 2. But U - 2V = (w - 2t) * 2^s < 0: D4
 * borrows, and D6 adds V back for the quotient 1. Removing D6 from a copy
 * of big_divmod makes this program fail on A (checked when D-30 was
 * written). Each A case is also put above further low limbs, so that D6
 * runs at j > 0 and later steps use what it left.
 *
 *   big_test [--count N] [--seed S]       N cases each for S and E
 *
 * Test code, not the implementation: no Lean twin of its own. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "inputs.h"
#include "uscale.c"

/* ---- The reference: binary long division, one bit of num at a time ---- */

static int
ref_bit(const struct uscale_big *a, int i)
{
    return (int)(a->w[i / 32] >> (i % 32) & 1);
}

static void
ref_divmod(const struct uscale_big *num, const struct uscale_big *den,
           struct uscale_big *q, struct uscale_big *r)
{
    int nbits = num->n == 0
        ? 0 : 32 * (num->n - 1) + bit_length64(num->w[num->n - 1]);

    memset(q, 0, sizeof *q);
    memset(r, 0, sizeof *r);
    q->n = num->n;
    for (int i = nbits - 1; i >= 0; i--) {
        /* r = 2r + bit i; r < den before, so 2r + 1 < 2 den fits */
        uint32_t up = (uint32_t)ref_bit(num, i);

        for (int k = 0; k < r->n; k++) {
            uint32_t w = r->w[k];

            r->w[k] = w << 1 | up;
            up = w >> 31;
        }
        if (up != 0) {
            r->w[r->n++] = up;
        }
        if (big_cmp(r, den) >= 0) {
            int64_t borrow = 0;

            for (int k = 0; k < r->n; k++) {
                int64_t t = (int64_t)r->w[k] - borrow
                    - (k < den->n ? (int64_t)den->w[k] : 0);

                borrow = t < 0;
                r->w[k] = (uint32_t)(t + (borrow ? INT64_C(1) << 32 : 0));
            }
            big_normalize(r);
            q->w[i / 32] |= (uint32_t)1 << (i % 32);
        }
    }
    big_normalize(q);
}

/* ---- Inputs ---- */

static int failures;
static long checked[3];

static void
print_big(const char *name, const struct uscale_big *a)
{
    fprintf(stderr, "  %s =", name);
    if (a->n == 0) {
        fprintf(stderr, " 0");
    }
    for (int i = a->n - 1; i >= 0; i--) {
        fprintf(stderr, " %08" PRIx32, a->w[i]);
    }
    fprintf(stderr, "\n");
}

static int
big_eq(const struct uscale_big *a, const struct uscale_big *b)
{
    return big_cmp(a, b) == 0;
}

/* One case, set k: 0 for A, 1 for S, 2 for E. */
static void
check(int k, const struct uscale_big *num, const struct uscale_big *den)
{
    struct uscale_big q, r, rq, rr;

    big_divmod(num, den, &q, &r);
    ref_divmod(num, den, &rq, &rr);
    checked[k]++;
    if (!big_eq(&q, &rq) || !big_eq(&r, &rr)) {
        if (failures++ < 10) {
            fprintf(stderr, "big_test: set %c differs\n", "ASE"[k]);
            print_big("num", num);
            print_big("den", den);
            print_big("q", &q);
            print_big("ref q", &rq);
            print_big("r", &r);
            print_big("ref r", &rr);
        }
    }
}

static void
set_limbs(struct uscale_big *a, const uint32_t *w, int n)
{
    memset(a, 0, sizeof *a);
    memcpy(a->w, w, (size_t)n * sizeof w[0]);
    a->n = n;
    big_normalize(a);
}

/* 2^e + small, into a: small < 2^e and below 2^64. */
static void
two_pow_plus(struct uscale_big *a, int e, uint64_t small)
{
    big_set_u64(a, 1);
    if (big_shl(a, (unsigned int)e) < 0) {
        fprintf(stderr, "big_test: 2^%d does not fit\n", e);
        exit(1);
    }
    a->w[0] |= (uint32_t)small;
    if (a->n > 1) {
        a->w[1] |= (uint32_t)(small >> 32);
    }
}

static void
family_a(void)
{
    static const uint64_t ts[] = {1, 2, 3, 0xffff, 0x7fffffff, 0xffffffff};

    for (int n = 3; n <= 8; n++) {
        for (int s = 0; s < 32; s++) {
            for (size_t ti = 0; ti < sizeof ts / sizeof ts[0]; ti++) {
                uint64_t t = ts[ti];
                struct uscale_big num, den;

                /* t < 2^(32(n - 2) - s): true for n >= 3 when s = 0, and
                   t < 2^32 <= 2^(32(n - 2) - s) needs n >= 4 otherwise */
                if (n == 3 && s > 0 && t >= ((uint64_t)1 << (32 - s))) {
                    continue;
                }
                for (uint64_t w = 1; w < 2 * t && w < 4; w++) {
                    two_pow_plus(&den, 32 * n - 1 - s, t);
                    two_pow_plus(&num, 32 * n - s, w);
                    check(0, &num, &den);
                    /* the same above 1 to 3 more limbs, so that D6 runs at
                       j > 0 and the steps below it continue from its u */
                    for (int extra = 1; extra <= 3; extra++) {
                        struct uscale_big lo = num;

                        if (big_shl(&lo, (unsigned int)(32 * extra)) < 0) {
                            exit(1);
                        }
                        lo.w[0] = 0x9e3779b9u * (uint32_t)extra;
                        check(0, &lo, &den);
                    }
                }
            }
        }
    }
}

static uint32_t
structured_limb(uint64_t *rng)
{
    static const uint32_t special[] = {
        0, 1, 0x7fffffffu, 0x80000000u, 0xffffffffu, 0xfffffffeu,
    };
    uint64_t r = rng_next(rng);

    if (r % 3 == 0) {
        return (uint32_t)(r >> 32);
    }
    return special[(r >> 8) % (sizeof special / sizeof special[0])];
}

static void
set_s(uint64_t *rng)
{
    uint32_t nw[USCALE_BIG_LIMBS], dw[USCALE_BIG_LIMBS];
    int n = rng_range(rng, 1, 10), m = rng_range(rng, -2, 12);
    int len = n + m < 1 ? 1 : n + m;
    struct uscale_big num, den;

    for (int i = 0; i < n; i++) {
        dw[i] = structured_limb(rng);
    }
    if (dw[n - 1] == 0) {
        dw[n - 1] = 1 + (uint32_t)(rng_next(rng) >> 40);
    }
    for (int i = 0; i < len; i++) {
        nw[i] = structured_limb(rng);
    }
    /* often make num's top limbs equal den's, where qhat is most often
       too large */
    if (m >= 0 && rng_next(rng) % 2 == 0) {
        for (int i = 0; i < n; i++) {
            nw[m + i] = dw[i];
        }
        if (rng_next(rng) % 2 == 0) {
            nw[m] -= 1;
        }
    }
    set_limbs(&den, dw, n);
    set_limbs(&num, nw, len);
    if (den.n == 0) {
        big_set_u64(&den, 1);
    }
    check(1, &num, &den);
}

static void
set_e(uint64_t *rng)
{
    struct uscale_big num, den;
    uint64_t m = rng_next(rng) >> rng_range(rng, 11, 63);

    if (m == 0) {
        m = 1;
    }
    big_set_u64(&num, m);
    big_set_u64(&den, 1);
    if (big_shl(&num, (unsigned int)rng_range(rng, 0, 1100)) < 0
        || big_mul_pow(&num, 5, (unsigned int)rng_range(rng, 0, 340)) < 0
        || big_shl(&den, (unsigned int)rng_range(rng, 0, 1100)) < 0
        || big_mul_pow(&den, 5, (unsigned int)rng_range(rng, 0, 340)) < 0)
    {
        fprintf(stderr, "big_test: an E case does not fit\n");
        exit(1);
    }
    check(2, &num, &den);
}

int
main(int argc, char **argv)
{
    long count = 200000;
    uint64_t rng = 20261128;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--count") == 0 && i + 1 < argc) {
            count = strtol(argv[++i], NULL, 10);
        }
        else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
            rng = strtoull(argv[++i], NULL, 10);
        }
        else {
            fprintf(stderr, "usage: %s [--count N] [--seed S]\n", argv[0]);
            return 2;
        }
    }
    family_a();
    for (long i = 0; i < count; i++) {
        set_s(&rng);
        set_e(&rng);
    }
    if (failures != 0) {
        fprintf(stderr, "big_test: FAIL, %d of %ld cases differ\n", failures,
                checked[0] + checked[1] + checked[2]);
        return 1;
    }
    printf("big_test: OK, %ld A, %ld S and %ld E cases agree with the "
           "bit-by-bit reference\n", checked[0], checked[1], checked[2]);
    return 0;
}
