/* c/uscale_mul.h: the 64 x 64 -> 128-bit multiply behind one interface
 * (docs/ARCHITECTURE.md, "The 64 x 128 multiply").
 *
 *   uint64_t hi = uscale_mul64(a, b, &lo);    a * b = hi * 2^64 + lo
 *
 * The primitive is chosen at compile time:
 *
 *   GCC and Clang with __int128 (64-bit)   unsigned __int128
 *   MSVC x64                               _umul128
 *   MSVC ARM64                             __umulh, and a * b for the low word
 *   anything else (armv7, wasm32, ...)     uscale_mul64_portable, 32-bit limbs
 *
 * Define USCALE_PORTABLE_MUL to force the portable path on any toolchain, so
 * that it can be tested on machines that would never run it.
 * USCALE_MUL_IMPL names the selected path, for test output.
 *
 * tests/mul_test.c checks every path compiled here against an independent
 * reference product. */
#ifndef USCALE_MUL_H
#define USCALE_MUL_H

#include <stdint.h>

#if defined(USCALE_PORTABLE_MUL)
#  define USCALE_MUL_IMPL "portable (forced by USCALE_PORTABLE_MUL)"
#elif defined(__SIZEOF_INT128__)
#  define USCALE_MUL_INT128 1
#  define USCALE_MUL_IMPL "unsigned __int128"
#elif defined(_MSC_VER) && defined(_M_X64)
#  include <intrin.h>
#  pragma intrinsic(_umul128)
#  define USCALE_MUL_UMUL128 1
#  define USCALE_MUL_IMPL "_umul128"
#elif defined(_MSC_VER) && defined(_M_ARM64)
#  include <intrin.h>
#  pragma intrinsic(__umulh)
#  define USCALE_MUL_UMULH 1
#  define USCALE_MUL_IMPL "__umulh"
#else
#  define USCALE_MUL_IMPL "portable"
#endif

/* Lean twin: Uscale.uscale_mul64 (lean/Uscale/Fast.lean),
 *   (a * b / 2^64, a * b % 2^64) on N, the same function by another route
 * Covered by: none needed, the twin is the exact product itself; Uscale.uscale
 *   uses it, and Uscale.uscale_word covers that. For this C, CBMC proves for
 *   every a and b that nothing below wraps and that the result is the two
 *   words of the sum below (tools/cbmc_check.sh), and Uscale.mul64_split
 *   (lean/Uscale/MulSplit.lean) that the sum is a * b. tests/mul_test.c
 *   checks it against an independent product.
 *
 * Four 32 x 32 -> 64 partial products:
 *   a * b = p11 * 2^64 + (p01 + p10) * 2^32 + p00.
 * mid adds the three terms that land in bits 32..95; each is below 2^32, so
 * mid < 3 * 2^32 and cannot overflow. */
static inline uint64_t
uscale_mul64_portable(uint64_t a, uint64_t b, uint64_t *lo)
{
    uint64_t a0 = a & 0xffffffffu, a1 = a >> 32;
    uint64_t b0 = b & 0xffffffffu, b1 = b >> 32;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
    uint64_t mid = (p00 >> 32) + (p01 & 0xffffffffu) + (p10 & 0xffffffffu);

    *lo = (mid << 32) | (p00 & 0xffffffffu);
    return p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
}

/* Lean twin: Uscale.uscale_mul64 (lean/Uscale/Fast.lean),
 *   (a * b / 2^64, a * b % 2^64) on N
 * Covered by: none needed, the twin is the exact product itself; Uscale.uscale
 *   uses it, and Uscale.uscale_word covers that. tests/mul_test.c checks this
 *   C against an independent product.
 *
 * Returns the high 64 bits of a * b and stores the low 64 bits in *lo. */
static inline uint64_t
uscale_mul64(uint64_t a, uint64_t b, uint64_t *lo)
{
#if defined(USCALE_MUL_INT128)
    /* __extension__ keeps -pedantic quiet: __int128 is not ISO C. */
    __extension__ typedef unsigned __int128 uscale_u128;
    uscale_u128 p = (uscale_u128)a * b;

    *lo = (uint64_t)p;
    return (uint64_t)(p >> 64);
#elif defined(USCALE_MUL_UMUL128)
    uint64_t hi;

    *lo = _umul128(a, b, &hi);
    return hi;
#elif defined(USCALE_MUL_UMULH)
    *lo = a * b;
    return __umulh(a, b);
#else
    return uscale_mul64_portable(a, b, lo);
#endif
}

#endif /* USCALE_MUL_H */
