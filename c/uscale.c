/* c/uscale.c: mode 0 of _Py_dg_dtoa, the shortest round-trip digits, from
 * Russ Cox's uscale algorithm (docs/ARCHITECTURE.md, "The three paths").
 *
 * Written from the Lean definitions, not from Go's or the Ruby PR's code
 * (D-04). Each function names its Lean twin and the theorem that covers it.
 * The Lean proves the algorithm; nothing proves that this C implements it
 * (README.md). The ties are a shared generated table (uscale_pow10.h), the
 * same structure step by step, and differential testing (docs/TESTING.md).
 *
 * C rules (docs/ARCHITECTURE.md#rules-for-the-c): C11, PEP 7, no heap, no
 * global mutable state, and no floating point after the bits of x are read. */
#include <assert.h>
#include <stdint.h>
#include <string.h>

#include "uscale.h"
#include "uscale_mul.h"
#include "uscale_pow10.h"

/* binary64 is 64 bits wide. A C89 form of the check, since MSVC compiles
   CPython without /std:c11, and _Static_assert needs it. */
typedef char uscale_double_is_64_bits[sizeof(double) == 8 ? 1 : -1];

/* Lean twin: Uscale.short_digits (lean/Uscale/Short.lean) (pending)
 * Covered by: Uscale.short_correct (pending), which proves
 *   Uscale.ShortCorrect (lean/Uscale/Spec.lean)
 *
 * bits is the pattern of a positive, finite, nonzero double v. Sets *d and *k
 * so that d * 10^k satisfies Uscale.IsShortest v d k: it reads back as v, no
 * decimal with fewer digits does, it is the closest of those with as many
 * digits, with the even d on a tie, and d has no trailing zero. So d has
 * 1 to 17 digits. Returns 0, or -1 if it did not handle the input. */
static int
short_digits(uint64_t bits, uint64_t *d, int *k)
{
    /* TODO(M3): body written from lean/Uscale/Short.lean */
    (void)bits;
    (void)d;
    (void)k;
    return -1;
}

/* Lean twin: Uscale.digitString (lean/Uscale/Spec.lean)
 * Covered by: none needed, digitString is a definition of the specification;
 *   Uscale.Encodes and Uscale.Mode0Spec use it. Tested against _Py_dg_dtoa by
 *   harness/diffcheck.c.
 *
 * digitString d = (Nat.digits 10 d).reverse.map (48 + .): the decimal digits
 * of d, least significant first, then reversed, in ASCII. d = 0 gives "", as
 * in Lean. Writes them NUL-terminated into buf, which has room for
 * ndigits d + 1 bytes, and returns how many there are (Uscale.ndigits d). */
static int
digit_string(uint64_t d, char *buf)
{
    char digits[20];            /* 2^64 - 1 has 20 decimal digits */
    int n = 0;

    while (d != 0) {
        digits[n++] = (char)('0' + d % 10);
        d /= 10;
    }
    for (int i = 0; i < n; i++) {
        buf[i] = digits[n - 1 - i];
    }
    buf[n] = '\0';
    return n;
}

/* Lean twin: Uscale.uscale_dtoa_short (lean/Uscale/Short.lean) (pending):
 *   the finite nonzero case of Uscale.Mode0Spec,
 *   out = <digitString d, k + ndigits d> with (d, k) = short_digits b
 * Covered by: Uscale.dtoa_mode0_correct (pending), which proves
 *   Uscale.DtoaMode0Correct (lean/Uscale/Spec.lean)
 *
 * See uscale.h. x is read only for its bits. With d * 10^k the shortest
 * decimal and n the number of digits of d,
 *   x ~= d * 10^k = 0.d1...dn * 10^(k + n), so decpt = k + n. */
int
uscale_dtoa_short(double x, char *buf, int *decpt)
{
    uint64_t bits, d;
    int k, n;

    memcpy(&bits, &x, sizeof bits);
    /* Positive, finite and nonzero: the router has returned the special
       values and cleared the sign bit already. */
    assert(bits != 0 && bits < 0x7ff0000000000000u);
    if (short_digits(bits, &d, &k) < 0) {
        return -1;
    }
    /* 1 to 17 digits, no trailing zero: IsShortest, so the buffer fits. */
    assert(d != 0 && d % 10 != 0 && d < 100000000000000000u);
    n = digit_string(d, buf);
    *decpt = k + n;
    return n;
}
