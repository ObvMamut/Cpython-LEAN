/* c/uscale.h: the interface _Py_dg_dtoa's router calls (docs/ARCHITECTURE.md).
 *
 * Plain C11, with no Python headers, so that the harness and the tests can
 * build c/uscale.c on its own. In CPython the files sit in Python/ and only
 * Python/dtoa.c calls them, inside its #if _PY_SHORT_FLOAT_REPR == 1 block
 * (docs/SPEC.md, "The _PY_SHORT_FLOAT_REPR gate"). */
#ifndef USCALE_H
#define USCALE_H

/* The 17 significant digits that are enough for any binary64, and a NUL. */
#define USCALE_SHORT_BUFSIZE 18

/* libpython may export only names that start with Py or _Py: CPython's CI
 * runs Tools/build/smelly.py ("make smelly") over the static library. */
#define uscale_dtoa_short _Py_uscale_dtoa_short

/* Writes the shortest round-trip decimal digits of the positive, finite,
 * nonzero double x into buf (at least USCALE_SHORT_BUFSIZE bytes),
 * NUL-terminated, without trailing zeros; sets *decpt so that
 * x ~= 0.d1d2...dn * 10^decpt; returns n, from 1 to 17.
 *
 * Of the shortest decimals that round trip, it is the closest to x, and the
 * one with the even last digit if two are equally close (docs/SPEC.md,
 * SPEC_01). A negative return means the core did not handle x; buf and
 * *decpt are then unspecified. The finished core never returns one. */
int uscale_dtoa_short(double x, char *buf, int *decpt);

#endif /* USCALE_H */
