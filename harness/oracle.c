/* See oracle.h. Harness code, not the implementation: no Lean twin. */
#include "Python.h"
#include "pycore_dtoa.h"          /* _Py_dg_dtoa, _Py_dg_strtod */
#include "pycore_pymath.h"        /* _Py_SET_53BIT_PRECISION_*, _PY_SHORT_FLOAT_REPR */

#include <errno.h>
#include <stdio.h>
#include <string.h>

#include "oracle.h"

#if _PY_SHORT_FLOAT_REPR != 1
#  error "the baseline build does not use Python/dtoa.c"
#endif

int
oracle_init(void)
{
    PyConfig config;
    PyStatus status;

    PyConfig_InitIsolatedConfig(&config);
    config.site_import = 0;
    /* Point getpath at the build tree, so it finds Lib/ next to it. */
    status = PyConfig_SetBytesString(&config, &config.executable,
                                     CPYTHON_BUILD_DIR "/python");
    if (PyStatus_Exception(status)) {
        goto fail;
    }
    status = Py_InitializeFromConfig(&config);
    if (PyStatus_Exception(status)) {
        goto fail;
    }
    PyConfig_Clear(&config);
    return 0;

fail:
    PyConfig_Clear(&config);
    fprintf(stderr, "oracle_init: %s\n",
            status.err_msg ? status.err_msg : "unknown error");
    return -1;
}

void
oracle_fini(void)
{
    Py_Finalize();
}

int
oracle_dtoa(double x, int mode, int ndigits, struct dtoa_out *out)
{
    int decpt, sign;
    char *s, *end;
    size_t len;
    _Py_SET_53BIT_PRECISION_HEADER;

    _Py_SET_53BIT_PRECISION_START;
    s = _Py_dg_dtoa(x, mode, ndigits, &decpt, &sign, &end);
    _Py_SET_53BIT_PRECISION_END;
    if (s == NULL) {
        return -1;
    }
    len = (size_t)(end - s);
    if (len > ORACLE_MAX_DIGITS || strlen(s) != len) {
        _Py_dg_freedtoa(s);
        return -1;
    }
    memcpy(out->digits, s, len + 1);
    out->len = (int)len;
    out->decpt = decpt;
    out->sign = sign;
    _Py_dg_freedtoa(s);
    return 0;
}

double
oracle_strtod(const char *s, char **end)
{
    double r;
    _Py_SET_53BIT_PRECISION_HEADER;

    errno = 0;
    _Py_SET_53BIT_PRECISION_START;
    r = _Py_dg_strtod(s, end);
    _Py_SET_53BIT_PRECISION_END;
    return r;
}
