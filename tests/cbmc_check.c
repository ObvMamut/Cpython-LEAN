/* tests/cbmc_check.c: CBMC checks of c/uscale.c's leaf functions, for every
 * input (D-38). Run by tools/cbmc_check.sh, which documents the flags.
 *
 * Each check_NAME draws its inputs as nondet values, which CBMC explores in
 * full, so a check that holds is a proof about the C for all inputs, as
 * CBMC reads C. Each states, in C, what a Lean statement says of the C
 * function's twin, or the definition the twin is:
 *
 *   mul             uscale_mul64_portable (c/uscale_mul.h): no addition or
 *                   multiplication wraps, and (hi, lo) are the words of
 *                   p11 2^64 + p01 2^32 + p10 2^32 + p00. With
 *                   Uscale.mul64_split (lean/Uscale/MulSplit.lean), that
 *                   sum is a * b: the twin, Uscale.uscale_mul64.
 *   fields          exp_field, frac_field, mant, expo: Uscale.expField,
 *                   fracField, mant and expo (lean/Uscale/Spec.lean),
 *                   written here as Spec.lean writes them, with / and %.
 *   unpack64        Uscale.unpack64_correct: for 0 < mant b,
 *                   2^63 <= m < 2^64 and m 2^e = mant b 2^(expo b).
 *   bit_length64    Nat.size: m < 2^n, and 2^(n-1) <= m when n > 0.
 *   floor_div_pow2  Uscale.ediv_two_pow_eq_floor: q = floor(x / 2^k), for
 *                   every int x and 0 <= k <= 30.
 *   digit_string    memory safety, and the shape of the output: at most 20
 *                   characters, all digits, NUL-terminated. Not the value:
 *                   that check ran past 30 minutes, and the value is
 *                   Uscale.digit_string_eq's, on the twin.
 *   control         false on purpose; tools/cbmc_check.sh requires it to
 *                   fail, which shows the assertions are live.
 *
 * Tried and left out, each past 30 minutes (D-38): the whole product of
 * uscale_mul64_portable against a 128-bit multiply in one check (multiplier
 * equivalence, hard for SAT), trim_step against divisibility by 10^n, and
 * digit_string's value.
 *
 * Test code: no Lean twin. */
#include "uscale.c"

uint64_t nondet_u64(void);
int nondet_int(void);

__extension__ typedef unsigned __int128 cbmc_u128;

static uint64_t
spec_exp_field(uint64_t b)          /* b / 2^52 % 2^11 */
{
    return b / ((uint64_t)1 << 52) % 2048;
}

static uint64_t
spec_frac_field(uint64_t b)         /* b % 2^52 */
{
    return b % ((uint64_t)1 << 52);
}

static uint64_t
spec_mant(uint64_t b)
{
    return spec_exp_field(b) == 0 ? spec_frac_field(b)
                                  : ((uint64_t)1 << 52) + spec_frac_field(b);
}

static int
spec_expo(uint64_t b)
{
    return spec_exp_field(b) == 0 ? -1074 : (int)spec_exp_field(b) - 1075;
}

void
check_mul(void)
{
    uint64_t a = nondet_u64(), b = nondet_u64(), lo;
    uint64_t hi = uscale_mul64_portable(a, b, &lo);
    uint64_t a0 = a & 0xffffffffu, a1 = a >> 32;
    uint64_t b0 = b & 0xffffffffu, b1 = b >> 32;
    cbmc_u128 sum = ((cbmc_u128)(a1 * b1) << 64)
                    + ((cbmc_u128)(a0 * b1) << 32)
                    + ((cbmc_u128)(a1 * b0) << 32)
                    + (cbmc_u128)(a0 * b0);

    assert(hi == (uint64_t)(sum >> 64));
    assert(lo == (uint64_t)(sum & UINT64_MAX));
}

void
check_fields(void)
{
    uint64_t b = nondet_u64();

    assert((uint64_t)exp_field(b) == spec_exp_field(b));
    assert(frac_field(b) == spec_frac_field(b));
    assert(mant(b) == spec_mant(b));
    assert(expo(b) == spec_expo(b));
}

void
check_unpack64(void)
{
    uint64_t b = nondet_u64(), m, mt = spec_mant(b);
    int e, sh;

    __CPROVER_assume(mt != 0);
    unpack64(b, &m, &e);
    /* m 2^e = mt 2^(expo b) with m < 2^64, written without rationals:
       e <= expo b, and m = mt 2^(expo b - e) exactly. */
    sh = spec_expo(b) - e;
    assert(0 <= sh && sh <= 63);
    assert((mt << sh) >> sh == mt);
    assert(m == mt << sh);
    assert(m >> 63 == 1);
}

void
check_bit_length64(void)
{
    uint64_t m = nondet_u64();
    int n = bit_length64(m);

    assert(0 <= n && n <= 64);
    assert(n == 64 || m >> n == 0);
    assert(n == 0 || m >> (n - 1) == 1);
}

void
check_floor_div_pow2(void)
{
    int x = nondet_int(), k = nondet_int(), q;
    int64_t d;

    __CPROVER_assume(0 <= k && k <= 30);
    q = floor_div_pow2(x, k);
    d = (int64_t)1 << k;
    assert((int64_t)q * d <= x);
    assert(x < (int64_t)q * d + d);
}

void
check_digit_string(void)
{
    uint64_t d = nondet_u64();
    char buf[21];
    int n = digit_string(d, buf), i;

    assert(0 <= n && n <= 20);
    assert(buf[n] == '\0');
    for (i = 0; i < n; i++) {
        assert('0' <= buf[i] && buf[i] <= '9');
    }
}

void
check_control(void)
{
    uint64_t m = nondet_u64();

    assert(bit_length64(m) <= 63);      /* false at m >= 2^63 */
}
