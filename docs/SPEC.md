# CPython contract

This file says what the replacement must preserve. It started from the plan of 26 Nov 2026. M0 checked it against the baseline below by reading every caller, so every claim now carries a file and line reference.
- File and line references are at the baseline commit.
- A claim without a reference is a bug in this file.

**Baseline:** CPython main, commit `cb9d78f2b75bf2185c139c8fbd3d3c0bc03f693e` (27 Nov 2026, 3.16.0a2+), decided in [D-12](DECISIONS.md#d-12--2026-11-27--cpython-baseline).
- `harness/Makefile` pins the same commit (`CPYTHON_COMMIT`). Keep the two equal.
- `Python/dtoa.c` last changed on 30 Sep 2026, in gh-158446.

## Interface

`Include/internal/pycore_dtoa.h` declares the following (lines 27–34):

```c
extern double _Py_dg_strtod(const char *str, char **ptr);
extern char* _Py_dg_dtoa(double d, int mode, int ndigits,
                         int *decpt, int *sign, char **rve);
extern void _Py_dg_freedtoa(char *s);
extern PyStatus _PyDtoa_Init(PyInterpreterState *interp);
extern void _PyDtoa_Fini(PyInterpreterState *interp);
```

- `_PyDtoa_Init` and `_PyDtoa_Fini` (dtoa.c:2819, 2845) set up and tear down the per-interpreter `_dtoa_state`. They stay as long as `_Py_dg_strtod` needs its pools (SPEC_07).
- No `_PY_SHORT_FLOAT_REPR` guard surrounds the declarations. The only conditional in the header is the `_dtoa_state_INIT` macro (line 14).
- All formatting (decimal point, exponent, inf, padding) happens in `pystrtod.c`. The replacement produces only a digit string, the decimal point position `decpt`, and the sign.

### Callers

M0 grepped the whole tree. These are the only callers of the five functions:

| File | Line | Call |
|---|---|---|
| `Python/pystrtod.c` | 104 | `_Py_dg_strtod`, in `_PyOS_ascii_strtod` |
| `Python/pystrtod.c` | 1002, 1231 | `_Py_dg_dtoa` and `_Py_dg_freedtoa`, in `format_float_short` |
| `Objects/floatobject.c` | 923, 948, 965 | `_Py_dg_dtoa` (mode 3), `_Py_dg_strtod` and `_Py_dg_freedtoa`, in `double_round` |
| `Python/pylifecycle.c` | 980, 2152 | `_PyDtoa_Init` and `_PyDtoa_Fini` |

Python reaches `format_float_short` through `PyOS_double_to_string`. Its callers outside `pystrtod.c` are:
- float repr (`Objects/floatobject.c:351`);
- complex repr (`Objects/complexobject.c:613–630`);
- `format()` and f-strings (`Objects/unicode_formatter.c:1449, 1637, 1641`);
- `%` formatting (`Objects/unicode_format.c:152`, `Objects/bytesobject.c:517`);
- marshal, which uses `'g'` with precision 17, so mode 2 with ndigits 17 (`Python/marshal.c:400`);
- pickle protocol 0, which uses `'r'` (`Modules/_pickle.c:2547`);
- two `'r'` calls in `Modules/mathmodule.c` (lines 962 and 990).

### Build files

The new C file has to be listed wherever `dtoa.c` is:
- `Makefile.pre.in`: line 546, in the object list.
- `Makefile.pre.in`: line 3311, a special rule that compiles `dtoa.o` with `$(CFLAGS_ALIASING)` (bpo-30104). `configure.ac:2643–2650` sets that to `-fno-strict-aliasing` for GCC when the compiler is *not* clang, although the comment at `Makefile.pre.in:3307–3309` says clang. The baseline build (GCC 14) gets the flag.
- `PCbuild/pythoncore.vcxproj:701` and its `.filters`.
- `PCbuild/_freeze_module.vcxproj:215` and its `.filters`.

### The `_PY_SHORT_FLOAT_REPR` gate

- **Definition.** `Include/internal/pycore_pymath.h:172–198` sets it to 0 in two cases:
  - doubles are neither little nor big endian IEEE 754;
  - x87 double rounding is detected and the precision cannot be set.

  Otherwise it is 1.
- **dtoa.c.** The whole of dtoa.c compiles only under `#if _PY_SHORT_FLOAT_REPR == 1` (dtoa.c:133–2816). `_PyDtoa_Init` and `_PyDtoa_Fini` sit outside that block but test it internally (lines 2821 and 2847).
- **The callers** switch on the same macro:
  - `pystrtod.c`: lines 90, 413, 933 and 1309;
  - `floatobject.c`: lines 907, 969 and 1019;
  - `sys.float_repr_style` (`Python/sysmodule.c:4128`) reports `'short'` or `'legacy'`.
- **The state struct.** `struct _dtoa_state` shrinks to a dummy under the same condition (`Include/internal/pycore_interp_structs.h:471`).
- **The rule.** The replacement must sit inside the same `#if _PY_SHORT_FLOAT_REPR == 1` as dtoa.c's `_Py_dg_dtoa`. Then it is built and used under exactly the same conditions.

## Contract

| ID | Entry point and mode | Caller | Python surface | Must preserve | Verified |
|---|---|---|---|---|---|
| SPEC_01 | `_Py_dg_dtoa` mode 0 | `format_float_short`, code `'r'` (pystrtod.c:1288) | `repr(x)`, `str(x)`, complex repr, pickle protocol 0 | Shortest round trip digits; the closest of those, ties to the even last digit; no trailing zeros; decpt; the sign of -0.0; the Infinity and NaN strings | M0 |
| SPEC_02 | `_Py_dg_dtoa` mode 2 | codes `'e'` (precision + 1, pystrtod.c:1261–1263) and `'g'` (precision 0 read as 1, pystrtod.c:1280–1284) | `f"{x:.3e}"`, `%g`, marshal | max(1, ndigits) significant digits, correctly rounded, ties to even; then trailing zeros are stripped, so fewer digits may come back | M0 |
| SPEC_03 | `_Py_dg_dtoa` mode 3 | code `'f'` (pystrtod.c:1271–1272) | `f"{x:.2f}"`, `%f` | Digits up to ndigits after the point; the result may be empty; ndigits clamped as in gh-158446 | M0 |
| SPEC_04 | `_Py_dg_dtoa` mode 3 | `double_round` (floatobject.c:912) | `round(x, n)`, n from −308 to 323 | Same as SPEC_03, including negative ndigits; the result is reparsed by `_Py_dg_strtod` | M0 |
| SPEC_05 | `_Py_dg_freedtoa` | every caller | memory | The caller frees the returned buffer; a NULL return means only out of memory | M0 |
| SPEC_06 | `_Py_dg_strtod` | `_PyOS_ascii_strtod`, `double_round` | `float(s)`, float literals, `round` | Gay's code, except that PR 4's draft computes the value of inputs of at most 19 significant digits that miss Gay's fast path (M7, D-39) | M0 |
| SPEC_07 | `struct _dtoa_state` | `pycore_interp_structs.h` | per-interpreter big integer pools | Stays while `_Py_dg_strtod` still needs it | M0 |

Two facts drive the architecture:
1. Mode 3 must handle requests like `f"{0.1:.60f}"`. These need the exact binary expansion, far beyond uscale's 18-digit limit.
2. `round(x, n)` calls mode 3 and then the parser. So a bug in mode 3 changes numeric results, not just printing.

"Verified M0" means two things:
- the code was read at the baseline;
- the harness reproduces Python's output on the M0 inputs ([TESTING.md](TESTING.md#harness)).

## Details per entry

The raw outputs quoted below come from `pycheck --probe` at the baseline.

### SPEC_01: mode 0

- **The tie rule (answered in M0).** Mode 0 returns the closest of the shortest decimals that round trip. If two are equally close, it returns the one whose last digit is even.
  - **The digit loop.** At the first digit position where a candidate exists, the loop keeps the two neighbours of x, `dig` (below) and `dig + 1` (above). It compares twice the remainder with the scale (`j1 = cmp(b, S)` after `b <<= 1`) and moves to `dig + 1` when the remainder is over one half, or exactly one half with `dig` odd (dtoa.c:2706–2723).
  - **The round trip interval of x = m × 2^q.** It includes its endpoints if and only if m is even (`!(word1(&u) & 1)`, dtoa.c:2697 and 2707). That matches `_Py_dg_strtod`, which rounds ties to even.
  - **Powers of two.** At a power of two above the smallest normal, the gap below is half the gap above (`spec_case`, dtoa.c:2597–2606).
  - **The equality branch.** In the branch where `dig + 1` lies exactly on the upper end (dtoa.c:2697–2704), `dig` is strictly closer whenever both qualify, so this branch also returns the closest.
  - **Fast paths.** The quick floating point path is skipped in mode 0 (`ilim = -1`, dtoa.c:2360 and 2401). The small integer path (dtoa.c:2501) only sees integers, and these have no ties.
- **Ties are common.** `tools/tie_cases.py` reported the following, with exact arithmetic, at the baseline:

  | Family | Floats | Ties | Tie to even | Tie to odd | Closest, no tie | Answer on the interval's end | Wrong |
  |---|---|---|---|---|---|---|---|
  | targeted | 168,561 | 2,081 | 2,081 | 0 | 166,480 | 0 | 0 |
  | midpoint | 447 | 0 | 0 | 0 | 447 | 447 | 0 |
  | random | 200,000 | 100 | 100 | 0 | 199,900 | 57 | 0 |

  - Ties were seen in 53 binades, q = −77 to −2, so for x roughly between 3e-8 and 2^51.
  - In the random family, 1 bit pattern in 2,000 is a tie.
  - The midpoint family checks the closed interval: all 447 answers lie exactly on an end of the interval, and each is the closest shortest candidate.
- **Concrete floats for `Spec.lean`:**
  - x = 2^50 + 0.25 = 1125899906842624.25. Both `…624.2` and `…624.3` round trip, and they are equally close. repr gives `1125899906842624.2`.
  - x = 2^−25 = 2.98023223876953125e-08, a power of two, where the gap below is half. Both `…312` and `…313` round trip. repr gives `2.9802322387695312e-08`.
  - x = 126435781/8192 = 15434.0552978515625. repr gives `15434.055297851562`.
  - x = the double nearest 1e23, which is 99999999999999991611392. 1e23 lies exactly on the upper end of its interval, and m is even, so the end is included. repr gives `1e+23`.
- **-0.0.** The sign is set for every input, zeros and NaNs included (dtoa.c:2253). Zero returns `"0"` with decpt 1 (dtoa.c:2270–2271). So -0.0 gives `("0", decpt 1, sign 1)`, and Python prints `-0.0`.
- **Infinity and NaN.**
  - dtoa returns `"Infinity"` or `"NaN"`, with `*decpt = 9999` (dtoa.c:2264–2267). The sign follows the sign bit, NaN included.
  - `format_float_short` maps these to `inf` and `nan`, and drops the sign of a NaN (pystrtod.c:1021–1027).
  - Probes: inf gives `("Infinity", 9999, 0)`, -inf gives `("Infinity", 9999, 1)`, a NaN with the sign bit set gives `("NaN", 9999, 1)`.

### SPEC_02: mode 2

- `'e'` passes precision + 1 as ndigits. `'g'` reads precision 0 as 1 (lines in the table above). In modes 2 and 4, dtoa itself also raises ndigits ≤ 0 to 1 (dtoa.c:2372–2373).
- dtoa strips trailing zeros. `pystrtod.c` pads them back where the format asks for them.
- **Ties go to even**, in the final round-off (`j > 0 || (j == 0 && dig & 1)`, dtoa.c:2768–2774) and in the small integer path (dtoa.c:2519).
- Zero gives `("0", decpt 1)` in every mode.

### SPEC_03 and SPEC_04: mode 3

- **An empty result** happens when x rounds to zero at ndigits places. dtoa then returns `""` with decpt = −ndigits after the clamp of modes 3 and 5 to ±(INT_MAX − 1024), so −ndigits unless |ndigits| > INT_MAX − 1024 (`k = -1 - ndigits`, dtoa.c:2649, then `*decpt = k + 1`, dtoa.c:2798). Probes:
  - 1e-10 at 2 places gives `("", -2, 0)`;
  - -1e-10 at 2 places gives `("", -2, 1)`;
  - 5 at −1 places gives `("", 1, 0)`.
- **The boundary between empty and one digit.** When the first digit falls exactly at position ndigits (ilim = 0), the result is `""` if x ≤ 5 × 10^(−ndigits−1), and `"1"` otherwise. So an exact half rounds to zero, the even choice (dtoa.c:2645–2663, and dtoa.c:2504–2508 for small integers).
- **Ties go to even**, as in mode 2. Probes:
  - 0.125 at 2 places gives `"12"`, decpt 0;
  - 0.375 at 2 places gives `"38"`;
  - 15 at −1 places gives `"2"`, decpt 2, which is 20;
  - 1234.5 at −2 places gives `"12"`, decpt 4, which is 1200.
- ndigits may be negative, as in `round(1234.5, -2)`.
- **The clamp from gh-158446.** In modes 3 and 5, `_Py_dg_dtoa` clamps ndigits to ±(INT_MAX − 1024) before computing `ndigits + k + 1` (dtoa.c:2380–2388). `PyOS_double_to_string` rejects any precision beyond `DOUBLE_TO_STRING_PRECISION_MAX`, defined as INT_MAX − 1024, with `ValueError("precision too big")` (pystrtod.c:411, 778 and 1246). In `rv_alloc`, the size doubling now uses `size_t` (dtoa.c:2116).
- **The limits on `round`** come from `Objects/floatobject.c:1064–1065`:

  ```c
  #define NDIGITS_MAX ((int)((DBL_MANT_DIG-DBL_MIN_EXP) * 0.30103))  /* 323 */
  #define NDIGITS_MIN (-(int)((DBL_MAX_EXP + 1) * 0.30103))          /* -308 */
  ```

  - Above `NDIGITS_MAX`, `round` returns x itself. Below `NDIGITS_MIN`, it returns 0.0 with the sign of x.
  - Non-finite x returns itself before dtoa is reached.
  - Otherwise `double_round` calls `_Py_dg_dtoa(x, 3, ndigits, …)` (floatobject.c:923). It formats `"[-]0<digits>e<decpt − len>"` (floatobject.c:942–943) and reparses that with `_Py_dg_strtod` (floatobject.c:948).
  - It raises OverflowError when the reparse sets ERANGE with |result| ≥ 1 (floatobject.c:953–956).

### SPEC_05: freeing

- `rv_alloc` (dtoa.c:2113–2127) takes a Bigint from `Balloc`, stores its size class k in the first `int`, and returns the address just after it.
- `nrv_alloc` (dtoa.c:2131) uses `rv_alloc` for the fixed strings `"Infinity"`, `"NaN"` and `"0"`.
- `_Py_dg_freedtoa` (dtoa.c:2152–2157) recovers the Bigint with `Bigint *b = (Bigint *)((int *)s - 1)`, restores `maxwds` from k, and calls `Bfree`.
- So the new code must allocate its result through `rv_alloc` too, or freeing breaks.
- In a free-threaded build (`Py_GIL_DISABLED`), `Balloc` and `Bfree` use `PyMem_Malloc` and `PyMem_Free` directly, with no pools (dtoa.c:316–435). The header in front of the string is the same either way.
- Every caller treats NULL as out of memory: pystrtod.c:1007–1010 and floatobject.c:925–928.

### SPEC_06 and SPEC_07

SPEC_07 is unchanged in this project. SPEC_06's contract is unchanged too: `_Py_dg_strtod` returns the correctly rounded double, ties to even, sets `*se` to the end of what it read, sets `errno` to ERANGE on overflow, and keeps the sign of zero.

PR 4's draft (M7, D-39) changes how one part of that is computed. After Gay's parsing of the syntax and his floating-point fast path (at most 15 digits times a power of ten up to 10^22), an input with at most 19 significant digits goes to `uscale_strtod_digits`. If that returns a double, `_Py_dg_strtod` returns it, with the sign applied. If it declines (a power of ten outside [−308, 341], or a result that rounds to 0 or to infinity), Gay's big-integer code runs as before. So the syntax, `*se`, `errno`, the signs of zero and every input of 20 or more digits stay Gay's.

## M0 to-do

All done on 27 Nov 2026.

- [x] Pin the baseline commit above.
- [x] Read every caller. Grep the whole tree for any other caller of the five functions. See [Callers](#callers).
- [x] Check how `_PY_SHORT_FLOAT_REPR` gates dtoa.c and its callers. See [the gate](#the-_py_short_float_repr-gate).
- [x] Confirm the allocation and freeing rule (SPEC_05).
- [x] Answer the mode 0 tie rule question (SPEC_01): closest, ties to the even last digit, interval closed iff m is even.
- [x] Read gh-158446 and write the clamp down here (SPEC_03).
- [x] Confirm the zero, Infinity and NaN outputs, and their decpt (SPEC_01, SPEC_02).
- [x] Count the lines in dtoa.c: 2,855 at the baseline, as the plan said.
- [x] Check the licence of the Ruby PR (<https://github.com/ruby/ruby/pull/18373>, still open, head `f4e0139b`).
  - Its `missing/fpfmt.c` and `missing/pow10.h` are a modified port of Go's code.
  - Both carry the Go BSD 3-clause notice ("Copyright (c) 2009 The Go Authors"), which the PR also adds to Ruby's `LEGAL` file.
  - Reading the PR is fine. Copying from it would mean keeping that notice. [D-04](DECISIONS.md#d-04--2026-11-26--write-the-c-from-the-lean-definitions) still applies: write from the Lean definitions instead.
- [x] Replace every *unverified* above with a file and line reference.
