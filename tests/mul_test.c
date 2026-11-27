/* tests/mul_test.c: c/uscale_mul.h against an independent reference product.
 *
 * Checks both uscale_mul64 (the path the toolchain selects, or the portable
 * one under -DUSCALE_PORTABLE_MUL) and uscale_mul64_portable directly, on
 * every pair of edge values and on --count seeded random pairs.
 *
 * The reference is unsigned __int128 where the compiler has it, and otherwise
 * a 16-bit limb schoolbook product, a different algorithm from the 32-bit
 * limb one under test. Where both exist, the 16-bit reference is checked
 * against __int128 too.
 *
 *   make -C harness mul-test
 *   build/harness/mul_test [--count N] [--seed S]
 *
 * Test code, not the implementation: no Lean twin (docs/TESTING.md). */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "inputs.h"         /* rng_next, from harness/inputs.c */
#include "uscale_mul.h"

/* a * b with 16-bit limbs: 16 partial products, each below 2^32, summed into
 * eight 16-bit columns, then carries propagated. */
static void
ref16(uint64_t a, uint64_t b, uint64_t *hi, uint64_t *lo)
{
    uint64_t col[8] = {0};
    uint64_t carry = 0, out[8];

    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            col[i + j] += ((a >> (16 * i)) & 0xffff)
                          * ((b >> (16 * j)) & 0xffff);
        }
    }
    for (int i = 0; i < 8; i++) {
        uint64_t t = col[i] + carry;
        out[i] = t & 0xffff;
        carry = t >> 16;
    }
    *lo = out[0] | out[1] << 16 | out[2] << 32 | out[3] << 48;
    *hi = out[4] | out[5] << 16 | out[6] << 32 | out[7] << 48;
}

static void
reference(uint64_t a, uint64_t b, uint64_t *hi, uint64_t *lo)
{
#ifdef __SIZEOF_INT128__
    __extension__ typedef unsigned __int128 u128;
    u128 p = (u128)a * b;
    *lo = (uint64_t)p;
    *hi = (uint64_t)(p >> 64);
#else
    ref16(a, b, hi, lo);
#endif
}

enum { C_MUL64, C_PORTABLE, C_REF16, NCHECK };
static const char *const check_name[NCHECK] = {
    "uscale_mul64", "uscale_mul64_portable", "ref16 vs __int128",
};
static unsigned long long cases[NCHECK], bad[NCHECK];
static int shown;

static void
report(int c, uint64_t a, uint64_t b, uint64_t hi, uint64_t lo,
       uint64_t rhi, uint64_t rlo)
{
    bad[c]++;
    if (shown++ < 10) {
        printf("MISMATCH %s: a=0x%016" PRIx64 " b=0x%016" PRIx64
               " got %016" PRIx64 ":%016" PRIx64
               " want %016" PRIx64 ":%016" PRIx64 "\n",
               check_name[c], a, b, hi, lo, rhi, rlo);
    }
}

static void
check(uint64_t a, uint64_t b)
{
    uint64_t rhi, rlo, hi, lo;

    reference(a, b, &rhi, &rlo);

    hi = uscale_mul64(a, b, &lo);
    cases[C_MUL64]++;
    if (hi != rhi || lo != rlo) {
        report(C_MUL64, a, b, hi, lo, rhi, rlo);
    }
    hi = uscale_mul64_portable(a, b, &lo);
    cases[C_PORTABLE]++;
    if (hi != rhi || lo != rlo) {
        report(C_PORTABLE, a, b, hi, lo, rhi, rlo);
    }
#ifdef __SIZEOF_INT128__
    ref16(a, b, &hi, &lo);
    cases[C_REF16]++;
    if (hi != rhi || lo != rlo) {
        report(C_REF16, a, b, hi, lo, rhi, rlo);
    }
#endif
}

/* A random operand: uniform, or shaped to stress the carries between limbs. */
static uint64_t
operand(uint64_t *rng)
{
    uint64_t r = rng_next(rng), x = rng_next(rng);

    switch (r & 7) {
    case 0:     /* a random bit length */
        return x >> ((r >> 3) & 63);
    case 1:     /* low limb saturated */
        return x | 0xffffffffu;
    case 2:     /* high limb saturated */
        return x | 0xffffffff00000000u;
    case 3:     /* few zero bits */
        return x | rng_next(rng) | rng_next(rng);
    case 4:     /* a 64-bit table-like value: top bit set */
        return x | 0x8000000000000000u;
    default:    /* uniform */
        return x;
    }
}

static void
usage(void)
{
    fprintf(stderr, "usage: mul_test [--count N] [--seed S]\n");
    exit(2);
}

int
main(int argc, char **argv)
{
    unsigned long long count = 100000000;
    uint64_t seed = 20261127, rng;
    static const uint64_t edges[] = {
        0, 1, 2, 3, 5, 10,
        0x7fffffffu, 0x80000000u, 0x80000001u,
        0xfffffffeu, 0xffffffffu,                /* 2^32 - 2, 2^32 - 1 */
        0x100000000u, 0x100000001u,              /* 2^32, 2^32 + 1 */
        0x1ffffffffu, 0xffff0000ffff0000u, 0x0000ffff0000ffffu,
        0xffffffff00000000u, 0xffffffff00000001u, 0x00000000ffffffffu,
        0x8000000080000000u, 0x7fffffffffffffffu,
        0x8000000000000000u, 0x8000000000000001u,
        0xfffffffffffffffeu, 0xffffffffffffffffu,
        0x8ac7230489e80000u,                     /* 10^19 */
        0x0de0b6b3a7640000u,                     /* 10^18 */
        0x002386f26fc10000u,                     /* 10^16 */
        0x001fffffffffffffu, 0x0020000000000000u, /* 2^53 - 1, 2^53 */
        0x9e3779b97f4a7c15u, 0xaaaaaaaaaaaaaaaau, 0x5555555555555555u,
    };
    size_t nedge = sizeof edges / sizeof edges[0];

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

    clock_t t0 = clock();
    for (size_t i = 0; i < nedge; i++) {
        for (size_t j = 0; j < nedge; j++) {
            check(edges[i], edges[j]);
        }
    }
    unsigned long long edge_pairs = cases[C_MUL64];
    rng = seed;
    for (unsigned long long k = 0; k < count; k++) {
        uint64_t a = operand(&rng);
        check(a, operand(&rng));
    }

    unsigned long long total_bad = 0;
    printf("mul_test: uscale_mul64 = %s; reference = %s\n", USCALE_MUL_IMPL,
#ifdef __SIZEOF_INT128__
           "unsigned __int128"
#else
           "16-bit limbs"
#endif
           );
    printf("mul_test: seed %" PRIu64 ", %llu edge pairs + %llu random pairs, "
           "%.1f s\n", seed, edge_pairs, count,
           (double)(clock() - t0) / CLOCKS_PER_SEC);
    printf("%-22s %12s %10s\n", "check", "cases", "mismatches");
    for (int c = 0; c < NCHECK; c++) {
        if (cases[c] == 0) {
            continue;
        }
        printf("%-22s %12llu %10llu\n", check_name[c], cases[c], bad[c]);
        total_bad += bad[c];
    }
    return total_bad ? 1 : 0;
}
