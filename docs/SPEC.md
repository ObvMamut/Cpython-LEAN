# CPython contract

This file says what the replacement must preserve. It comes from the plan of 26 Nov 2026, which was checked against CPython main that day.
- Anything marked *unverified* is confirmed in M0, by reading every caller.
- Anything still unverified after M0 is a bug in this file.

**Baseline:** CPython main, commit *to fill in M0*.

## Interface

`Include/internal/pycore_dtoa.h` declares the following (fetched 27 Nov 2026):

```c
extern double _Py_dg_strtod(const char *str, char **ptr);
extern char* _Py_dg_dtoa(double d, int mode, int ndigits,
                         int *decpt, int *sign, char **rve);
extern void _Py_dg_freedtoa(char *s);
extern PyStatus _PyDtoa_Init(PyInterpreterState *interp);
extern void _PyDtoa_Fini(PyInterpreterState *interp);
```

- The plan names three functions. The header also declares `_PyDtoa_Init` and `_PyDtoa_Fini`, which set up and tear down the per-interpreter `_dtoa_state`. They stay as long as `_Py_dg_strtod` needs its pools (SPEC_07).
- No `_PY_SHORT_FLOAT_REPR` guard surrounds the declarations. The only conditional in the header is the `_dtoa_state_INIT` macro.
- The plan says only `Python/pystrtod.c` and `Objects/floatobject.c` call these functions. *Unverified*: M0 greps the whole tree.
- All formatting (decimal point, exponent, inf, padding) happens in `pystrtod.c`. The replacement produces only a digit string, the decimal point position `decpt`, and the sign.

## Contract

| ID | Entry point and mode | Caller | Python surface | Must preserve | Verified |
|---|---|---|---|---|---|
| SPEC_01 | `_Py_dg_dtoa` mode 0 | `format_float_short`, code `'r'` | `repr(x)`, `str(x)`, complex repr | Shortest round trip digits, no trailing zeros, decpt, the sign of -0.0, the Infinity and NaN strings | no |
| SPEC_02 | `_Py_dg_dtoa` mode 2 | codes `'e'` (precision + 1) and `'g'` (precision 0 read as 1) | `f"{x:.3e}"`, `%g` | Exactly ndigits significant digits, correctly rounded, ties to even, trailing zeros stripped | no |
| SPEC_03 | `_Py_dg_dtoa` mode 3 | code `'f'` | `f"{x:.2f}"`, `%f` | Digits up to ndigits after the point; the result may be empty; ndigits clamped as in gh-158446 | no |
| SPEC_04 | `_Py_dg_dtoa` mode 3 | `double_round` in `Objects/floatobject.c` | `round(x, n)`, n from about −308 to 323 | Same as SPEC_03, including negative ndigits; the result is reparsed by `_Py_dg_strtod` | no |
| SPEC_05 | `_Py_dg_freedtoa` | every caller | memory | The caller frees the returned buffer; a NULL return means only out of memory | no |
| SPEC_06 | `_Py_dg_strtod` | `_PyOS_ascii_strtod`, `double_round` | `float(s)`, float literals, `round` | Stays Gay's code in this project (stretch goal) | no |
| SPEC_07 | `struct _dtoa_state` | `pycore_interp_structs.h` | per-interpreter big integer pools | Stays while `_Py_dg_strtod` still needs it | no |

Two facts drive the architecture:
1. Mode 3 must handle requests like `f"{0.1:.60f}"`. These need the exact binary expansion, far beyond uscale's 18-digit limit.
2. `round(x, n)` calls mode 3 and then the parser. So a bug in mode 3 changes numeric results, not just printing.

## Details per entry

### SPEC_01: mode 0

- **Tie rule: open.** How does dtoa.c break a tie between two equally close shortest candidates? Read the code and test it. Then the owner encodes exactly that rule in `Spec.lean`.
- **-0.0:** sign = 1, and the digits are those of zero. *Unverified.*
- **Infinity and NaN:** Gay's code sets `*decpt = 9999` for both (seen in dtoa.c on 27 Nov 2026). The exact strings are *unverified*.

### SPEC_02: mode 2

- `'e'` passes precision + 1 as ndigits. `'g'` reads precision 0 as 1.
- dtoa strips trailing zeros. `pystrtod.c` pads them back where the format asks for them.

### SPEC_03 and SPEC_04: mode 3

- The result may be empty, when x rounds to zero at ndigits places. In that case, record what decpt is. *Unverified.*
- ndigits may be negative, as in `round(1234.5, -2)`.
- The limits on `round` come from `Objects/floatobject.c` (fetched 27 Nov 2026):

  ```c
  #define NDIGITS_MAX ((int)((DBL_MANT_DIG-DBL_MIN_EXP) * 0.30103))  /* 323 */
  #define NDIGITS_MIN (-(int)((DBL_MAX_EXP + 1) * 0.30103))          /* -308 */
  ```

  `double_round` calls `_Py_dg_dtoa(x, 3, ndigits, &decpt, &sign, &buf_end)` under `#if _PY_SHORT_FLOAT_REPR == 1`.
- The clamp on ndigits from gh-158446: *unverified*, to read in M0.

### SPEC_05: freeing

- `_Py_dg_freedtoa` recovers a Bigint header stored just before the string: `Bigint *b = (Bigint *)((int *)s - 1)`.
- `_Py_dg_dtoa` allocates its result with `rv_alloc`.
- So the new code must allocate its result through `rv_alloc` too, or freeing breaks.
- This comes from a summary of dtoa.c made on 27 Nov 2026. Confirm it against the source in M0.

### SPEC_06 and SPEC_07

Unchanged in this project.

## M0 to-do

- [ ] Pin the baseline commit above.
- [ ] Read every caller. Grep the whole tree for any other caller of the five functions.
- [ ] Check how `_PY_SHORT_FLOAT_REPR` gates dtoa.c and its callers. The replacement must be built and used under exactly the same conditions.
- [ ] Confirm the allocation and freeing rule (SPEC_05).
- [ ] Answer the mode 0 tie rule question (SPEC_01).
- [ ] Read gh-158446 and write the clamp down here.
- [ ] Confirm the zero, Infinity and NaN outputs, and their decpt.
- [ ] Count the lines in dtoa.c. The plan says 2,855, and [TESTING.md](TESTING.md#benchmarks) uses that figure.
- [ ] Check the licence of the Ruby PR (<https://github.com/ruby/ruby/pull/18373>; the issue page does not state one).
- [ ] Replace every *unverified* above with a file and line reference.
