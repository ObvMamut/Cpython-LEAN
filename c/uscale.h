/* c/uscale.h: the interface _Py_dg_dtoa's router calls (docs/ARCHITECTURE.md).
 *
 * Plain C11, with no Python headers, so that the harness and the tests can
 * build c/uscale.c on its own. In CPython the files sit in Python/ and only
 * Python/dtoa.c calls them, inside its #if _PY_SHORT_FLOAT_REPR == 1 block
 * (docs/SPEC.md, "The _PY_SHORT_FLOAT_REPR gate"). */
#ifndef USCALE_H
#define USCALE_H

#include <stddef.h>
#include <stdint.h>

/* The 17 significant digits that are enough for any binary64, and a NUL.
 * Proven for the router twin: Uscale.dtoa_mode0_digits_length, at most 17
 * digits in mode 0 (lean/Uscale/Bounds.lean). */
#define USCALE_SHORT_BUFSIZE 18

/* Modes 2 and 3 return at most 767 digits, and a NUL. 767 is the longest
 * exact decimal expansion of a binary64: x = m * 2^q has at most 309 digits
 * when q >= 0 (x < 2^1024 < 10^309), and when q < 0 the digits are those of
 * the integer m * 5^-q <= (2^53 - 1) * 5^1074 < 10^767 followed by zeros.
 * Rounding at a coarser place never adds a digit beyond that, since the
 * result is at most the same integer rounded, and trailing zeros are
 * stripped. 0x000fffffffffffff, the largest subnormal, has all 767.
 * Proven for the router twin, for every C int ndigits:
 * Uscale.dtoa_mode2_digits_length and Uscale.dtoa_mode3_digits_length, at
 * most 767 digits, and Uscale.dtoa_decpt_lt, |decpt| < 2^31 in modes 0, 2
 * and 3, so *decpt fits an int (lean/Uscale/Bounds.lean). */
#define USCALE_FIXED_BUFSIZE 768

/* libpython may export only names that start with Py or _Py: CPython's CI
 * runs Tools/build/smelly.py ("make smelly") over the static library. */
#define uscale_dtoa_short _Py_uscale_dtoa_short
#define uscale_dtoa_fixed _Py_uscale_dtoa_fixed
#define uscale_strtod_digits _Py_uscale_strtod_digits
#define uscale_strtod_trunc _Py_uscale_strtod_trunc

/* Mode 0. Writes the shortest round-trip decimal digits of the positive,
 * finite, nonzero double x into buf (at least USCALE_SHORT_BUFSIZE bytes),
 * NUL-terminated, without trailing zeros; sets *decpt so that
 * x ~= 0.d1d2...dn * 10^decpt; returns n, from 1 to 17.
 *
 * Of the shortest decimals that round trip, it is the closest to x, and the
 * one with the even last digit if two are equally close (docs/SPEC.md,
 * SPEC_01). It never fails for such an x. */
int uscale_dtoa_short(double x, char *buf, int *decpt);

/* Modes 2 and 3, for the positive, finite, nonzero double x:
 *   mode 2  max(1, ndigits) significant digits (SPEC_02);
 *   mode 3  rounded at 10^-ndigits, ndigits clamped to +-(INT_MAX - 1024)
 *           as dtoa.c does (SPEC_03, SPEC_04);
 * both correctly rounded, ties to even. Writes the digits into buf (at
 * least USCALE_FIXED_BUFSIZE bytes, bufsize says how many), NUL-terminated,
 * without trailing zeros; sets *decpt so that x ~= 0.d1d2...dn * 10^decpt;
 * returns n, from 0 to 767. n = 0 is mode 3's empty result, x rounding to
 * zero, with *decpt = -ndigits after the clamp, as dtoa.c returns it.
 *
 * A negative return means the core did not handle the call: another mode,
 * or bufsize below USCALE_FIXED_BUFSIZE. buf and *decpt are then
 * unspecified. For modes 2 and 3 with a large enough buffer it never fails:
 * the only other failure, a big integer above its capacity, is ruled out by
 * Uscale.exact_calls_fit (lean/Uscale/Router23.lean) in mode 2 and
 * Uscale.mode3_fast_exact_fits (lean/Uscale/Mode3Fast.lean) in mode 3. */
int uscale_dtoa_fixed(double x, int mode, int ndigits, char *buf,
                      size_t bufsize, int *decpt);

/* Parsing, for _Py_dg_strtod: d * 10^p for 1 <= d < 2^64. Returns 0 and
 * sets *bits to the binary64 pattern of the double nearest d * 10^p, ties
 * to even, positive and finite; or returns -1 and leaves *bits alone, for
 * the caller's own code to handle: p outside the table, results that round
 * to 0 or to infinity, and results far below the subnormals. */
int uscale_strtod_digits(uint64_t d, int p, uint64_t *bits);

/* Parsing an input of more than 19 significant digits, cut to its first 19,
 * d: its value lies between d * 10^p and (d + 1) * 10^p. Returns 0 and sets
 * *bits when both round to the same double, which is then the double nearest
 * the input; or returns -1 and leaves *bits alone. */
int uscale_strtod_trunc(uint64_t d, int p, uint64_t *bits);

#endif /* USCALE_H */
