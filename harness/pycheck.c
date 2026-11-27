/* pycheck: the M0 check (docs/TESTING.md#harness).
 *
 * For each input x, call _Py_dg_dtoa directly, the way the callers do, and
 * compare the result with Python's own output for the same x, obtained in
 * this process through the C API:
 *
 *   repr(x)            mode 0
 *   format(x, '.{p}e') mode 2, ndigits p + 1
 *   format(x, '.{p}g') mode 2, ndigits max(p, 1)
 *   format(x, '.{p}f') mode 3, ndigits p
 *   round(x, n)        mode 3, then _Py_dg_strtod, as double_round does
 *
 * Python's strings are parsed back into (sign, digits, decpt) with leading
 * and trailing zeros stripped. That cannot see the trailing zeros dtoa strips
 * or decpt for an empty mode 3 result; --probe shows those raw.
 *
 * Harness code, not the implementation: no Lean twin. */
#include "Python.h"

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "inputs.h"
#include "oracle.h"

enum surface { S_REPR, S_E, S_G, S_F, S_ROUND, S_SHAPE, NSURF };
static const char *const surface_name[NSURF] = {
    "repr", "e", "g", "f", "round", "shape",
};
static unsigned long long cases[NSURF], mismatches[NSURF];

#define MAX_SHOWN 20
static int shown;

/* Large precisions sampled beyond 0..20, up to the longest expansions. */
static const int big_e[] = {21, 25, 30, 40, 60, 100, 200, 400, 767, 770};
static const int big_f[] = {21, 25, 30, 40, 60, 100, 200, 330, 400, 760,
                            1074, 1075, 1100};
#define NELEMS(a) (sizeof(a) / sizeof((a)[0]))

/* A decimal value in normal form: no leading or trailing zeros. */
#define NORM_MAX 2048
struct norm {
    int kind;       /* 0 finite, 1 infinity, 2 NaN */
    int sign;
    int decpt;      /* value = 0.digits * 10^decpt; 0 when len == 0 */
    int len;        /* 0 means the value is zero */
    char digits[NORM_MAX];
};

static void
fatal(const char *what, double x)
{
    fprintf(stderr, "pycheck: %s failed for x = %.17g (0x%016" PRIx64 ")\n",
            what, x, double_to_bits(x));
    if (PyErr_Occurred()) {
        PyErr_Print();
    }
    exit(2);
}

static void
norm_digits(struct norm *n, const char *d, size_t len, long decpt)
{
    size_t i = 0;
    while (i < len && d[i] == '0') {
        i++;
        decpt--;
    }
    while (len > i && d[len - 1] == '0') {
        len--;
    }
    n->kind = 0;
    n->len = (int)(len - i);
    memcpy(n->digits, d + i, (size_t)n->len);
    n->digits[n->len] = '\0';
    n->decpt = n->len ? (int)decpt : 0;
}

static void
norm_oracle(struct norm *n, const struct dtoa_out *o)
{
    n->sign = o->sign;
    if (o->decpt == 9999) {
        n->kind = strcmp(o->digits, "Infinity") == 0 ? 1
                  : strcmp(o->digits, "NaN") == 0 ? 2 : -1;
        n->len = n->decpt = 0;
        n->digits[0] = '\0';
        return;
    }
    norm_digits(n, o->digits, (size_t)o->len, o->decpt);
}

/* Parse Python's text: [-]digits[.digits][e[+-]digits], inf or nan. */
static int
norm_python(struct norm *n, const char *s)
{
    char d[NORM_MAX];
    size_t len = 0;
    long intlen = 0, exp = 0;
    int seen_point = 0;

    n->sign = 0;
    if (*s == '-' || *s == '+') {
        n->sign = *s == '-';
        s++;
    }
    if (strcmp(s, "inf") == 0 || strcmp(s, "nan") == 0) {
        n->kind = s[0] == 'i' ? 1 : 2;
        n->len = n->decpt = 0;
        n->digits[0] = '\0';
        return 0;
    }
    for (; *s; s++) {
        if (*s >= '0' && *s <= '9') {
            if (len == sizeof d) {
                return -1;
            }
            d[len++] = *s;
            intlen += !seen_point;
        }
        else if (*s == '.' && !seen_point) {
            seen_point = 1;
        }
        else if (*s == 'e' || *s == 'E') {
            char *end;
            errno = 0;
            exp = strtol(s + 1, &end, 10);
            if (end == s + 1 || *end != '\0' || errno) {
                return -1;
            }
            break;
        }
        else {
            return -1;
        }
    }
    if (len == 0) {
        return -1;
    }
    norm_digits(n, d, len, intlen + exp);
    return 0;
}

static int
norm_equal(const struct norm *a, const struct norm *b)
{
    if (a->kind != b->kind || a->kind < 0) {
        return 0;
    }
    if (a->kind == 2) {
        return 1;   /* Python ignores the sign of a NaN */
    }
    if (a->sign != b->sign) {
        return 0;
    }
    return a->kind == 1
           || (a->len == b->len && a->decpt == b->decpt
               && memcmp(a->digits, b->digits, (size_t)a->len) == 0);
}

static void
report(enum surface s, double x, const char *spec, const char *python,
       const struct dtoa_out *o)
{
    mismatches[s]++;
    if (shown++ < MAX_SHOWN) {
        printf("MISMATCH %-5s x=%.17g bits=0x%016" PRIx64 " %s python=\"%s\" "
               "dtoa=(\"%s\", decpt=%d, sign=%d)\n",
               surface_name[s], x, double_to_bits(x), spec, python,
               o->digits, o->decpt, o->sign);
    }
}

/* dtoa never returns leading zeros, nor trailing zeros except "0". */
static void
check_shape(double x, const char *spec, const struct dtoa_out *o)
{
    cases[S_SHAPE]++;
    if (o->decpt != 9999 && o->len > 0
        && (o->digits[0] == '0' || o->digits[o->len - 1] == '0')
        && strcmp(o->digits, "0") != 0)
    {
        report(S_SHAPE, x, spec, "-", o);
    }
}

static void
check_text(enum surface s, double x, PyObject *f, int p)
{
    static const char code[] = {'r', 'e', 'g', 'f'};
    struct dtoa_out o;
    struct norm a, b;
    char spec[32];
    PyObject *r;
    int mode, ndigits;

    switch (s) {
    case S_REPR: mode = 0; ndigits = 0; break;
    case S_E:    mode = 2; ndigits = p + 1; break;
    case S_G:    mode = 2; ndigits = p == 0 ? 1 : p; break;
    default:     mode = 3; ndigits = p; break;
    }
    cases[s]++;
    if (s == S_REPR) {
        snprintf(spec, sizeof spec, "repr");
        r = PyObject_Repr(f);
    }
    else {
        PyObject *fmt;
        snprintf(spec, sizeof spec, ".%d%c", p, code[s]);
        fmt = PyUnicode_FromString(spec);
        if (fmt == NULL) {
            fatal("PyUnicode_FromString", x);
        }
        r = PyObject_Format(f, fmt);
        Py_DECREF(fmt);
    }
    if (r == NULL) {
        fatal(spec, x);
    }
    const char *text = PyUnicode_AsUTF8(r);
    if (text == NULL) {
        fatal("PyUnicode_AsUTF8", x);
    }
    if (oracle_dtoa(x, mode, ndigits, &o) != 0) {
        fatal("oracle_dtoa", x);
    }
    check_shape(x, spec, &o);
    norm_oracle(&a, &o);
    if (norm_python(&b, text) != 0 || !norm_equal(&a, &b)) {
        report(s, x, spec, text, &o);
    }
    Py_DECREF(r);
}

/* round(x, n) against mode 3 plus the reparse in double_round. */
static void
check_round(double x, PyObject *f, int n)
{
    struct dtoa_out o;
    char spec[32], buf[ORACLE_MAX_DIGITS + 32], text[64];
    double py = 0.0, ours;
    int py_overflow = 0, our_overflow;
    PyObject *r;

    cases[S_ROUND]++;
    snprintf(spec, sizeof spec, "round(x, %d)", n);
    r = PyObject_CallMethod(f, "__round__", "i", n);
    if (r == NULL) {
        if (!PyErr_ExceptionMatches(PyExc_OverflowError)) {
            fatal(spec, x);
        }
        PyErr_Clear();
        py_overflow = 1;
    }
    else {
        py = PyFloat_AsDouble(r);
        Py_DECREF(r);
    }

    if (oracle_dtoa(x, 3, n, &o) != 0) {
        fatal("oracle_dtoa", x);
    }
    check_shape(x, spec, &o);
    snprintf(buf, sizeof buf, "%s0%se%d", o.sign ? "-" : "", o.digits,
             o.decpt - o.len);
    ours = oracle_strtod(buf, NULL);
    if (errno == ENOMEM) {
        fatal("oracle_strtod", x);
    }
    our_overflow = errno == ERANGE && fabs(ours) >= 1.0;

    if (py_overflow != our_overflow
        || (!py_overflow && double_to_bits(py) != double_to_bits(ours)))
    {
        if (py_overflow) {
            snprintf(text, sizeof text, "OverflowError");
        }
        else {
            snprintf(text, sizeof text, "%.17g", py);
        }
        report(S_ROUND, x, spec, text, &o);
    }
}

/* floor(log10 |x|), within one, for choosing interesting precisions. */
static int
approx_log10(double x)
{
    int e2;
    if (x == 0.0 || !isfinite(x)) {
        return 0;
    }
    frexp(x, &e2);
    return (int)floor((e2 - 1) * 0.30102999566398120);
}

static int
clamp(int v, int lo, int hi)
{
    return v < lo ? lo : v > hi ? hi : v;
}

static void
check_all(double x, uint64_t *rng, int sweep)
{
    PyObject *f = PyFloat_FromDouble(x);
    int j = approx_log10(x);

    if (f == NULL) {
        fatal("PyFloat_FromDouble", x);
    }
    check_text(S_REPR, x, f, 0);
    if (sweep) {
        for (int p = 0; p <= 20; p++) {
            check_text(S_E, x, f, p);
            check_text(S_G, x, f, p);
            check_text(S_F, x, f, p);
        }
        for (size_t i = 0; i < NELEMS(big_e); i++) {
            check_text(S_E, x, f, big_e[i]);
            check_text(S_G, x, f, big_e[i]);
        }
        for (size_t i = 0; i < NELEMS(big_f); i++) {
            check_text(S_F, x, f, big_f[i]);
        }
        if (isfinite(x)) {
            for (int n = -308; n <= 323; n++) {
                check_round(x, f, n);
            }
        }
    }
    else {
        int r = (int)(rng_next(rng) & 15);
        int p;

        /* e and g: mostly 0..20, sometimes long. */
        p = r ? rng_range(rng, 0, 20) : rng_range(rng, 21, 770);
        check_text(S_E, x, f, p);
        check_text(S_G, x, f, rng_range(rng, 0, 20));

        /* f: uniform 0..20, or where the digits are, or long. */
        if (r == 0) {
            p = rng_range(rng, 21, 1100);
        }
        else if (r & 1) {
            p = rng_range(rng, 0, 20);
        }
        else {
            p = clamp(-j - 1 + rng_range(rng, 0, 20), 0, 1100);
        }
        check_text(S_F, x, f, p);

        /* round: uniform over the range, or where the digits are. */
        if (isfinite(x)) {
            int n = (r & 2) ? rng_range(rng, -308, 323)
                            : clamp(-j - 2 + rng_range(rng, 0, 20), -308, 323);
            check_round(x, f, n);
        }
    }
    Py_DECREF(f);
}

static int
probe(const char *arg, int mode, int ndigits)
{
    struct dtoa_out o;
    double x = strncmp(arg, "0x", 2) == 0
               ? bits_to_double(strtoull(arg, NULL, 16)) : strtod(arg, NULL);

    if (oracle_dtoa(x, mode, ndigits, &o) != 0) {
        fprintf(stderr, "pycheck: oracle_dtoa failed\n");
        return 2;
    }
    printf("x=%.17g bits=0x%016" PRIx64 " mode=%d ndigits=%d -> "
           "digits=\"%s\" decpt=%d sign=%d\n",
           x, double_to_bits(x), mode, ndigits, o.digits, o.decpt, o.sign);
    return 0;
}

/* Parse a C int in base 10 from *p, advancing *p. Returns 0 on success. */
static int
parse_int(char **p, int *out)
{
    char *end;
    long v;

    errno = 0;
    v = strtol(*p, &end, 10);
    if (end == *p || errno || v < INT_MIN || v > INT_MAX) {
        return -1;
    }
    *p = end;
    *out = (int)v;
    return 0;
}

/* --batch: read lines "0xBITS MODE NDIGITS" from stdin, and print for each
 * the raw output of _Py_dg_dtoa as one line
 *     0xBITS MODE NDIGITS "DIGITS" DECPT SIGN
 * with BITS as 16 hex digits. tools/spec_check.sh feeds this to
 * tools/SpecCheck.lean. Blank lines and lines starting with '#' are skipped.
 * Modes 3 and 5 with ndigits above ORACLE_MAX_DIGITS are refused: their
 * result may not fit, and dtoa would allocate for them in proportion. */
static int
batch(void)
{
    char line[256];
    unsigned long lineno = 0;

    while (fgets(line, sizeof line, stdin) != NULL) {
        struct dtoa_out o;
        uint64_t bits;
        int mode, ndigits;
        char *p = line, *end;

        lineno++;
        if (strchr(line, '\n') == NULL && !feof(stdin)) {
            fprintf(stderr, "pycheck: line %lu is too long\n", lineno);
            return 2;
        }
        while (*p == ' ' || *p == '\t') {
            p++;
        }
        if (*p == '\n' || *p == '\0' || *p == '#') {
            continue;
        }
        errno = 0;
        end = p;
        bits = strncmp(p, "0x", 2) == 0 && isxdigit((unsigned char)p[2])
               ? strtoull(p + 2, &end, 16) : 0;
        if (end == p || errno
            || (p = end, parse_int(&p, &mode) != 0)
            || parse_int(&p, &ndigits) != 0
            || strspn(p, " \t\r\n") != strlen(p)
            || mode < 0 || mode > 9)
        {
            fprintf(stderr, "pycheck: line %lu: expected 0xBITS MODE NDIGITS\n",
                    lineno);
            return 2;
        }
        if ((mode == 3 || mode == 5) && ndigits > ORACLE_MAX_DIGITS) {
            fprintf(stderr, "pycheck: line %lu: ndigits %d is above %d\n",
                    lineno, ndigits, ORACLE_MAX_DIGITS);
            return 2;
        }
        if (oracle_dtoa(bits_to_double(bits), mode, ndigits, &o) != 0) {
            fprintf(stderr, "pycheck: line %lu: oracle_dtoa failed\n", lineno);
            return 2;
        }
        printf("0x%016" PRIx64 " %d %d \"%s\" %d %d\n",
               bits, mode, ndigits, o.digits, o.decpt, o.sign);
    }
    if (ferror(stdin)) {
        fprintf(stderr, "pycheck: error reading stdin\n");
        return 2;
    }
    return fflush(stdout) == 0 ? 0 : 2;
}

static void
usage(void)
{
    fprintf(stderr,
            "usage: pycheck [--count N] [--seed S]\n"
            "       pycheck --probe X MODE NDIGITS ...  (X: 0xBITS or a decimal)\n"
            "       pycheck --batch < CASES  (lines: 0xBITS MODE NDIGITS)\n");
    exit(2);
}

int
main(int argc, char **argv)
{
    unsigned long long count = 1000000;
    uint64_t seed = 20261127, rng;
    int i = 1, status = 0;

    if (oracle_init() != 0) {
        return 2;
    }
    if (argc > 1 && strcmp(argv[1], "--probe") == 0) {
        if ((argc - 2) % 3 != 0 || argc == 2) {
            usage();
        }
        for (i = 2; i + 2 < argc && status == 0; i += 3) {
            status = probe(argv[i], atoi(argv[i + 1]), atoi(argv[i + 2]));
        }
        oracle_fini();
        return status;
    }
    if (argc > 1 && strcmp(argv[1], "--batch") == 0) {
        if (argc != 2) {
            usage();
        }
        status = batch();
        oracle_fini();
        return status;
    }
    for (; i < argc; i += 2) {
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
    size_t nstruct;
    double *xs = structured_inputs(&nstruct);
    if (xs == NULL) {
        fprintf(stderr, "pycheck: out of memory\n");
        return 2;
    }
    rng = seed;
    for (size_t k = 0; k < nstruct; k++) {
        check_all(xs[k], &rng, 1);
    }
    free(xs);
    for (unsigned long long k = 0; k < count; k++) {
        check_all(bits_to_double(rng_next(&rng)), &rng, 0);
    }

    unsigned long long total_cases = 0, total_bad = 0;
    printf("pycheck: CPython %s, seed %" PRIu64 ", %zu structured + %llu random "
           "inputs, %.1f s\n",
           CPYTHON_COMMIT, seed, nstruct, count,
           (double)(clock() - t0) / CLOCKS_PER_SEC);
    printf("%-6s %12s %10s\n", "check", "cases", "mismatches");
    for (int s = 0; s < NSURF; s++) {
        printf("%-6s %12llu %10llu\n", surface_name[s], cases[s], mismatches[s]);
        total_cases += cases[s];
        total_bad += mismatches[s];
    }
    printf("%-6s %12llu %10llu\n", "total", total_cases, total_bad);
    oracle_fini();
    return total_bad ? 1 : 0;
}
