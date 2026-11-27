/* diffcheck: c/uscale.c against Gay's _Py_dg_dtoa, modes 0, 2 and 3
 * (docs/TESTING.md).
 *
 * For every finite nonzero input x and every (mode, ndigits) it is given,
 * calls _Py_dg_dtoa(x, mode, ndigits) from the pinned CPython build, and the
 * new core on |x| as the router patches do (uscale_dtoa_short for mode 0,
 * uscale_dtoa_fixed for modes 2 and 3), and compares the digit strings and
 * decpt byte for byte, empty mode 3 results included, and dtoa's sign with
 * bit 63 of x, which is what the router returns as the sign. Zeros,
 * infinities and NaNs are counted and skipped: the router returns them
 * before it calls the core.
 *
 * Input sets, each run in every selected mode:
 *   structured  inputs.c's list (every power of two and its neighbours,
 *               powers of ten, edge cases, ties), with a sweep of ndigits:
 *               mode 2 at -5, -1, 0..22 and long ones up to 1100; mode 3
 *               at 0..20, long ones up to 1100, every round() n in
 *               -308..323, and dtoa's clamp at +-(INT_MAX - 1024) for the
 *               first CLAMP_INPUTS values
 *   boundaries  every exponent field 1..2046 with fractions 0, 1, 2,
 *               2^52 - 2, 2^52 - 1; every subnormal 2^s - 1, 2^s, 2^s + 1;
 *               the 2^20 smallest and 2^20 largest subnormal patterns;
 *               the integers 1..2^20 and 2^53 - 2^20..2^53
 *   random      --count uniformly random 64-bit patterns from --seed
 *   subnormal   --subnormals uniformly random subnormal patterns
 *   cases       --cases FILE: lines "0xBITS MODE NDIGITS", '#' starting a
 *               comment, as tools/hard_cases.py writes them; each runs as
 *               given and negated, in the modes selected
 * Every input outside the structured sweep gets, in modes 2 and 3, the
 * random precisions that harness/pycheck.c gives a random input: format
 * 'e' (mode 2, p + 1), 'g' (mode 2, p), 'f' (mode 3, p) and round (mode 3,
 * n), from a second generator, so that the bit patterns do not depend on
 * the modes selected.
 *
 * Outcomes, each call in exactly one:
 *   match       same digits and decpt
 *   mismatch    different digits or decpt, a malformed result (length,
 *               leading or trailing zero, a write past the buffer size), or
 *               a negative return, which the finished core never gives
 *   skipped     zero, infinity or NaN
 *
 * Exit status: 0 if every call matched; 1 on any mismatch; 2 on a usage or
 * oracle error.
 *
 *   build/harness/diffcheck [--mode 0|2|3|all] [--count N] [--seed S]
 *                           [--subnormals N] [--no-structured]
 *                           [--cases FILE]
 *   build/harness/diffcheck --probe X[:MODE:NDIGITS] ...
 *       X in hex (0x...) or decimal; MODE and NDIGITS default to 0 0
 *
 * Harness code, not the implementation: no Lean twin (docs/TESTING.md). */
#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "inputs.h"
#include "oracle.h"
#include "uscale.h"
#include "uscale_mul.h"         /* USCALE_MUL_IMPL, for the report */

#define MAX_SHOWN 20
#define CANARY 0x5a
#define SLACK 16            /* bytes after the buffer, to catch overruns */
#define CLAMP_INPUTS 400

enum outcome { O_MATCH, O_MISMATCH, O_SKIPPED, NOUT };
static const char *const outcome_name[NOUT] = {
    "match", "mismatch", "skipped",
};

enum set { S_STRUCT, S_BOUND, S_RANDOM, S_SUB, S_CASES, NSET };
static const char *const set_name[NSET] = {
    "structured", "boundaries", "random", "subnormal", "cases",
};

enum { M0, M2, M3, NMODE };
static const int mode_of[NMODE] = {0, 2, 3};

static unsigned long long tally[NMODE][NSET][NOUT];
static int shown;
static int want_mode[NMODE];

struct ours {
    int ret;
    int decpt;
    char buf[USCALE_FIXED_BUFSIZE + SLACK];
};

static int
mode_index(int mode)
{
    return mode == 0 ? M0 : mode == 2 ? M2 : M3;
}

static int
is_finite_nonzero(uint64_t mag)
{
    return mag != 0 && mag < 0x7ff0000000000000u;
}

/* The size the core may write: its contract in uscale.h. */
static size_t
bufsize_of(int mode)
{
    return mode == 0 ? USCALE_SHORT_BUFSIZE : USCALE_FIXED_BUFSIZE;
}

static void
run_ours(uint64_t mag, int mode, int ndigits, struct ours *o)
{
    double ax = bits_to_double(mag);

    memset(o->buf, CANARY, sizeof o->buf);
    o->decpt = -99999;
    if (mode == 0) {
        o->ret = uscale_dtoa_short(ax, o->buf, &o->decpt);
    }
    else {
        o->ret = uscale_dtoa_fixed(ax, mode, ndigits, o->buf,
                                   USCALE_FIXED_BUFSIZE, &o->decpt);
    }
}

/* NULL if the result is well formed, else what is wrong with it. */
static const char *
malformed(const struct ours *o, int mode)
{
    size_t size = bufsize_of(mode);

    for (size_t i = size; i < sizeof o->buf; i++) {
        if ((unsigned char)o->buf[i] != CANARY) {
            return "wrote past the buffer size";
        }
    }
    if (o->ret < 0) {
        return "negative return";
    }
    if (o->ret > (int)size - 1 || (o->ret == 0 && mode != 3)) {
        return "return value out of range";
    }
    if (o->buf[o->ret] != '\0' || (int)strlen(o->buf) != o->ret) {
        return "return value is not strlen(buf)";
    }
    for (int i = 0; i < o->ret; i++) {
        if (o->buf[i] < '0' || o->buf[i] > '9') {
            return "non-digit";
        }
    }
    if (o->ret > 0 && o->buf[0] == '0') {
        return "leading zero";
    }
    if (o->ret > 0 && o->buf[o->ret - 1] == '0') {
        return "trailing zero";
    }
    return NULL;
}

/* strlen, bounded by the buffer: a broken result may lack its NUL. */
static int
bounded_len(const struct ours *o)
{
    int n = 0;

    while (n < (int)sizeof o->buf && o->buf[n] != '\0') {
        n++;
    }
    return n;
}

static void
show(const char *what, uint64_t mag, int mode, int ndigits,
     const struct dtoa_out *want, const struct ours *got)
{
    printf("MISMATCH (%s) x = %.17g (0x%016" PRIx64 ") mode %d ndigits %d\n"
           "  _Py_dg_dtoa  \"%s\" decpt %d\n",
           what, bits_to_double(mag), mag, mode, ndigits, want->digits,
           want->decpt);
    /* Bounded, since the string may lack its NUL. */
    printf("  uscale       \"%.*s\" decpt %d, returned %d\n",
           bounded_len(got), got->buf, got->decpt,
           got->ret);
}

/* One call in one mode; tallies it. Returns -1 on an oracle error. */
static int
check(uint64_t bits, int mode, int ndigits, enum set set)
{
    uint64_t mag = bits & 0x7fffffffffffffffu;
    unsigned long long *t = tally[mode_index(mode)][set];
    struct dtoa_out want;
    struct ours got;
    const char *bad;

    if (!is_finite_nonzero(mag)) {
        t[O_SKIPPED]++;
        return 0;
    }
    if (oracle_dtoa(bits_to_double(bits), mode, ndigits, &want) != 0) {
        fprintf(stderr, "diffcheck: _Py_dg_dtoa failed for 0x%016" PRIx64
                " mode %d ndigits %d\n", bits, mode, ndigits);
        return -1;
    }
    run_ours(mag, mode, ndigits, &got);
    bad = malformed(&got, mode);
    if (bad == NULL && (got.decpt != want.decpt
                        || strcmp(got.buf, want.digits) != 0))
    {
        bad = "digits or decpt";
    }
    if (bad == NULL && want.sign != (int)(bits >> 63)) {
        bad = "dtoa's sign is not bit 63";
    }
    if (bad == NULL) {
        t[O_MATCH]++;
        return 0;
    }
    t[O_MISMATCH]++;
    if (shown++ < MAX_SHOWN) {
        show(bad, bits, mode, ndigits, &want, &got);
    }
    return 0;
}

/* floor(log10 |x|), within one, for choosing interesting precisions, as
   harness/pycheck.c does. */
static int
approx_log10(uint64_t mag)
{
    int e2;
    double x = bits_to_double(mag);

    if (!is_finite_nonzero(mag)) {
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

#define TRY(call) do { if ((call) != 0) return -1; } while (0)

/* Every selected mode once, with pycheck's random precisions in modes 2
   and 3, drawn from *nrng. */
static int
check_sampled(uint64_t bits, uint64_t *nrng, enum set set)
{
    uint64_t mag = bits & 0x7fffffffffffffffu;
    int j = approx_log10(mag);
    int r = (int)(rng_next(nrng) & 15);
    int pe = r ? rng_range(nrng, 0, 20) : rng_range(nrng, 21, 770);
    int pg = rng_range(nrng, 0, 20);
    int pf, n;

    if (r == 0) {
        pf = rng_range(nrng, 21, 1100);
    }
    else if (r & 1) {
        pf = rng_range(nrng, 0, 20);
    }
    else {
        pf = clamp(-j - 1 + rng_range(nrng, 0, 20), 0, 1100);
    }
    n = (r & 2) ? rng_range(nrng, -308, 323)
                : clamp(-j - 2 + rng_range(nrng, 0, 20), -308, 323);

    if (want_mode[M0]) {
        TRY(check(bits, 0, 0, set));
    }
    if (want_mode[M2]) {
        TRY(check(bits, 2, pe + 1, set));       /* format 'e' */
        TRY(check(bits, 2, pg, set));           /* format 'g' */
    }
    if (want_mode[M3]) {
        TRY(check(bits, 3, pf, set));           /* format 'f' */
        TRY(check(bits, 3, n, set));            /* round */
    }
    return 0;
}

static const int sweep2[] = {
    -5, -1, 21, 22, 25, 30, 40, 60, 100, 200, 400, 767, 768, 770, 771, 1100,
};
static const int sweep3[] = {
    21, 25, 30, 40, 60, 100, 200, 330, 400, 760, 1074, 1075, 1076, 1100,
};
static const int clamp3[] = {
    INT_MIN, INT_MIN + 1, -(INT_MAX - 1024) - 1, -(INT_MAX - 1024),
    -(INT_MAX - 1025), INT_MAX - 1025, INT_MAX - 1024, INT_MAX - 1023,
    INT_MAX,
};
#define NELEMS(a) (sizeof(a) / sizeof((a)[0]))

/* The structured sweep of ndigits, for one input. */
static int
check_swept(uint64_t bits, size_t index)
{
    if (want_mode[M0]) {
        TRY(check(bits, 0, 0, S_STRUCT));
    }
    if (want_mode[M2]) {
        for (int nd = 0; nd <= 22; nd++) {
            TRY(check(bits, 2, nd, S_STRUCT));
        }
        for (size_t i = 0; i < NELEMS(sweep2); i++) {
            TRY(check(bits, 2, sweep2[i], S_STRUCT));
        }
    }
    if (want_mode[M3]) {
        for (int nd = 0; nd <= 20; nd++) {
            TRY(check(bits, 3, nd, S_STRUCT));
        }
        for (size_t i = 0; i < NELEMS(sweep3); i++) {
            TRY(check(bits, 3, sweep3[i], S_STRUCT));
        }
        for (int nd = -308; nd <= 323; nd++) {
            TRY(check(bits, 3, nd, S_STRUCT));
        }
        if (index < CLAMP_INPUTS) {
            for (size_t i = 0; i < NELEMS(clamp3); i++) {
                TRY(check(bits, 3, clamp3[i], S_STRUCT));
            }
        }
    }
    return 0;
}

static int
run_boundaries(uint64_t *nrng)
{
    const uint64_t frac = (UINT64_C(1) << 52) - 1;
    static const uint64_t fracs[] = {0, 1, 2, (UINT64_C(1) << 52) - 2,
                                     (UINT64_C(1) << 52) - 1};

    for (uint64_t e = 1; e <= 2046; e++) {
        for (size_t i = 0; i < NELEMS(fracs); i++) {
            TRY(check_sampled(e << 52 | fracs[i], nrng, S_BOUND));
        }
    }
    for (int s = 0; s <= 52; s++) {
        uint64_t p = UINT64_C(1) << s;

        TRY(check_sampled(p - 1, nrng, S_BOUND));
        TRY(check_sampled(p, nrng, S_BOUND));
        TRY(check_sampled(p + 1, nrng, S_BOUND));
    }
    for (uint64_t b = 1; b <= UINT64_C(1) << 20; b++) {
        TRY(check_sampled(b, nrng, S_BOUND));
        TRY(check_sampled(frac + 1 - b, nrng, S_BOUND));
    }
    for (uint64_t i = 1; i <= UINT64_C(1) << 20; i++) {
        TRY(check_sampled(double_to_bits((double)i), nrng, S_BOUND));
        TRY(check_sampled(double_to_bits((double)((UINT64_C(1) << 53) - i)),
                          nrng, S_BOUND));
    }
    return 0;
}

/* The lines of a cases file, each as given and negated, in the modes
   selected. Returns 0, -1 on an oracle error, or 2 on a bad file. */
static int
run_cases(const char *path, unsigned long long *nlines)
{
    FILE *f = fopen(path, "r");
    char line[4096];
    unsigned long long lineno = 0;

    if (f == NULL) {
        fprintf(stderr, "diffcheck: cannot open %s\n", path);
        return 2;
    }
    *nlines = 0;
    while (fgets(line, sizeof line, f) != NULL) {
        char *p = line, *end;
        uint64_t bits;
        long mode, nd;

        lineno++;
        while (*p == ' ' || *p == '\t') {
            p++;
        }
        if (*p == '#' || *p == '\n' || *p == '\0') {
            continue;
        }
        bits = strtoull(p, &end, 16);
        if (end == p || (*end != ' ' && *end != '\t')) {
            goto bad;
        }
        p = end;
        mode = strtol(p, &end, 10);
        if (end == p || (mode != 0 && mode != 2 && mode != 3)) {
            goto bad;
        }
        p = end;
        nd = strtol(p, &end, 10);
        if (end == p || nd < INT_MIN || nd > INT_MAX) {
            goto bad;
        }
        while (*end == ' ' || *end == '\t') {
            end++;
        }
        if (*end != '#' && *end != '\n' && *end != '\0') {
            goto bad;
        }
        (*nlines)++;
        if (!want_mode[mode_index((int)mode)]) {
            continue;
        }
        if (check(bits, (int)mode, (int)nd, S_CASES) != 0
            || check(bits ^ UINT64_C(0x8000000000000000), (int)mode, (int)nd,
                     S_CASES) != 0)
        {
            fclose(f);
            return -1;
        }
    }
    fclose(f);
    return 0;

bad:
    fprintf(stderr, "diffcheck: %s:%llu: expected 0xBITS MODE NDIGITS\n",
            path, lineno);
    fclose(f);
    return 2;
}

static uint64_t
parse_bits(const char *arg, char **end)
{
    if (arg[0] == '0' && (arg[1] == 'x' || arg[1] == 'X')) {
        return strtoull(arg, end, 16);
    }
    return double_to_bits(strtod(arg, end));
}

/* Both results for each X[:MODE:NDIGITS], raw. */
static int
probe(int argc, char **argv)
{
    for (int i = 2; i < argc; i++) {
        char *end;
        uint64_t bits = parse_bits(argv[i], &end);
        uint64_t mag = bits & 0x7fffffffffffffffu;
        int mode = 0, ndigits = 0;
        struct dtoa_out want;
        struct ours got;

        if (*end == ':') {
            mode = (int)strtol(end + 1, &end, 10);
            if (*end == ':') {
                ndigits = (int)strtol(end + 1, &end, 10);
            }
        }
        if (mode != 0 && mode != 2 && mode != 3) {
            fprintf(stderr, "diffcheck: mode must be 0, 2 or 3\n");
            return 2;
        }
        printf("x = %.17g (0x%016" PRIx64 "), |x| = 0x%016" PRIx64
               ", mode %d, ndigits %d\n",
               bits_to_double(bits), bits, mag, mode, ndigits);
        if (!is_finite_nonzero(mag)) {
            printf("  skipped: zero, infinity or NaN\n");
            continue;
        }
        if (oracle_dtoa(bits_to_double(mag), mode, ndigits, &want) != 0) {
            fprintf(stderr, "diffcheck: _Py_dg_dtoa failed\n");
            return 2;
        }
        run_ours(mag, mode, ndigits, &got);
        printf("  _Py_dg_dtoa  \"%s\" decpt %d\n", want.digits, want.decpt);
        {
            const char *bad = malformed(&got, mode);

            printf("  uscale       \"%.*s\" decpt %d, returned %d%s%s\n",
                   bounded_len(&got), got.buf,
                   got.decpt, got.ret, bad ? ", malformed: " : "",
                   bad ? bad : "");
        }
    }
    return 0;
}

static void
usage(void)
{
    fprintf(stderr,
            "usage: diffcheck [--mode 0|2|3|all] [--count N] [--seed S]\n"
            "                 [--subnormals N] [--no-structured]"
            " [--cases FILE]\n"
            "       diffcheck --probe X[:MODE:NDIGITS] ...  "
            "(X: hex 0x... or decimal)\n");
    exit(2);
}

static double
now(void)
{
    struct timespec ts;

    timespec_get(&ts, TIME_UTC);
    return (double)ts.tv_sec + ts.tv_nsec * 1e-9;
}

int
main(int argc, char **argv)
{
    unsigned long long count = 1000000, nsub = 0;
    uint64_t seed = 20261127, rng, nrng;
    int structured = 1;
    const char *mode_arg = "all", *cases = NULL;
    unsigned long long ncases = 0;
    double t0, t[5];
    int status;

    if (argc > 1 && strcmp(argv[1], "--probe") == 0) {
        if (argc == 2) {
            usage();
        }
        if (oracle_init() != 0) {
            return 2;
        }
        status = probe(argc, argv);
        oracle_fini();
        return status;
    }
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--no-structured") == 0) {
            structured = 0;
            continue;
        }
        if (i + 1 >= argc) {
            usage();
        }
        if (strcmp(argv[i], "--count") == 0) {
            count = strtoull(argv[++i], NULL, 10);
        }
        else if (strcmp(argv[i], "--seed") == 0) {
            seed = strtoull(argv[++i], NULL, 10);
        }
        else if (strcmp(argv[i], "--subnormals") == 0) {
            nsub = strtoull(argv[++i], NULL, 10);
        }
        else if (strcmp(argv[i], "--mode") == 0) {
            mode_arg = argv[++i];
        }
        else if (strcmp(argv[i], "--cases") == 0) {
            cases = argv[++i];
        }
        else {
            usage();
        }
    }
    if (strcmp(mode_arg, "all") == 0) {
        want_mode[M0] = want_mode[M2] = want_mode[M3] = 1;
    }
    else if (strcmp(mode_arg, "0") == 0) {
        want_mode[M0] = 1;
    }
    else if (strcmp(mode_arg, "2") == 0) {
        want_mode[M2] = 1;
    }
    else if (strcmp(mode_arg, "3") == 0) {
        want_mode[M3] = 1;
    }
    else {
        usage();
    }
    if (oracle_init() != 0) {
        return 2;
    }

    nrng = seed ^ 0x6e64696769747321u;      /* the ndigits stream */
    t0 = now();
    if (structured) {
        size_t nstruct;
        double *xs = structured_inputs(&nstruct);

        if (xs == NULL) {
            fprintf(stderr, "diffcheck: out of memory\n");
            return 2;
        }
        for (size_t k = 0; k < nstruct; k++) {
            if (check_swept(double_to_bits(xs[k]), k) != 0) {
                return 2;
            }
        }
        free(xs);
        t[0] = now();
        if (run_boundaries(&nrng) != 0) {
            return 2;
        }
    }
    else {
        t[0] = now();
    }
    t[1] = now();
    rng = seed;
    for (unsigned long long k = 0; k < count; k++) {
        if (check_sampled(rng_next(&rng), &nrng, S_RANDOM) != 0) {
            return 2;
        }
    }
    t[2] = now();
    for (unsigned long long k = 0; k < nsub; k++) {
        uint64_t b = rng_next(&rng) & ((UINT64_C(1) << 52) - 1);

        if (check_sampled(b, &nrng, S_SUB) != 0) {
            return 2;
        }
    }
    t[3] = now();
    if (cases != NULL) {
        int st = run_cases(cases, &ncases);

        if (st != 0) {
            return 2;
        }
    }
    t[4] = now();

    printf("diffcheck: c/uscale.c vs _Py_dg_dtoa (CPython %s), multiply: %s\n"
           "diffcheck: modes %s, seed %" PRIu64 ", %s, %llu random + %llu "
           "subnormal inputs\n",
           CPYTHON_COMMIT, USCALE_MUL_IMPL, mode_arg, seed,
           structured ? "structured and boundaries" : "no structured",
           count, nsub);
    if (cases != NULL) {
        printf("diffcheck: cases %s, %llu lines, each as given and "
               "negated\n", cases, ncases);
    }
    printf("diffcheck: time structured %.1f s, boundaries %.1f s, "
           "random %.1f s, subnormal %.1f s, cases %.1f s\n",
           t[0] - t0, t[1] - t[0], t[2] - t[1], t[3] - t[2], t[4] - t[3]);
    printf("%-5s %-11s %14s %14s %14s\n",
           "mode", "set", outcome_name[0], outcome_name[1], outcome_name[2]);
    unsigned long long bad = 0, total = 0;
    for (int m = 0; m < NMODE; m++) {
        if (!want_mode[m]) {
            continue;
        }
        for (int s = 0; s < NSET; s++) {
            unsigned long long *c = tally[m][s];

            if (c[O_MATCH] + c[O_MISMATCH] + c[O_SKIPPED] == 0) {
                continue;
            }
            printf("%-5d %-11s %14llu %14llu %14llu\n", mode_of[m],
                   set_name[s], c[O_MATCH], c[O_MISMATCH], c[O_SKIPPED]);
            bad += c[O_MISMATCH];
            total += c[O_MATCH] + c[O_MISMATCH];
        }
    }
    oracle_fini();

    if (bad) {
        printf("diffcheck: FAIL, %llu mismatches in %llu calls\n", bad, total);
        return 1;
    }
    printf("diffcheck: OK, all %llu calls matched\n", total);
    return 0;
}
