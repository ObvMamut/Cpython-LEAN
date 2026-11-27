/* The oracle: Gay's _Py_dg_dtoa and _Py_dg_strtod from the pinned CPython
 * build, called the way Python/pystrtod.c and Objects/floatobject.c call them.
 *
 * Harness code, not the implementation, so no Lean twin
 * (docs/TESTING.md#harness). */
#ifndef USCALE_HARNESS_ORACLE_H
#define USCALE_HARNESS_ORACLE_H

/* No binary64 has more than 767 significant decimal digits, and digits
 * before the point are at most 309, so 1100 covers every (mode, ndigits). */
#define ORACLE_MAX_DIGITS 1100

struct dtoa_out {
    int sign;                           /* 1 if the sign bit is set */
    int decpt;                          /* 9999 for Infinity and NaN */
    int len;                            /* strlen(digits) */
    char digits[ORACLE_MAX_DIGITS + 1]; /* NUL terminated, as returned */
};

/* Start an interpreter from build/cpython, so that _PyDtoa_Init has set up
 * the per-interpreter Bigint pools. Returns 0 on success. */
int oracle_init(void);
void oracle_fini(void);

/* _Py_dg_dtoa(x, mode, ndigits), copied into *out and freed with
 * _Py_dg_freedtoa. Returns 0, or -1 if dtoa returned NULL (out of memory)
 * or the result does not fit. */
int oracle_dtoa(double x, int mode, int ndigits, struct dtoa_out *out);

/* _Py_dg_strtod(s, end), with errno cleared first as double_round does. */
double oracle_strtod(const char *s, char **end);

#endif
