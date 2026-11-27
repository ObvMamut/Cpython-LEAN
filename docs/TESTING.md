# Testing

## The oracle

The oracle is Gay's dtoa.c itself, called directly from C through `_Py_dg_dtoa`.
- The aim is zero differing bytes in every mode, across digits, decpt and sign.
- A difference is our bug, unless we can show dtoa.c is the one that is wrong. Then it becomes a separate bug report against CPython, never a silent change.

## Suites

Sizes and schedules are intentions. Adjust them when reality says so.

| Suite | What it covers | Size | When it runs |
|---|---|---|---|
| Differential, random bits | All three modes; uniformly random 64-bit patterns; ndigits from 0 to 20, and negative for mode 3 | 10⁹ per mode | nightly on the NAS |
| Differential, structured | The structured inputs below | about 10⁷ | every commit |
| Lean versus C | Compiled Lean definitions against the C, on the same inputs | 10⁸ | every commit |
| Fuzzing | A libFuzzer harness comparing new and old, under ASan and UBSan | continuous | a weekly campaign |
| CPython suite | `./python -m test` on the patched interpreter, watching `test_float`, `test_strtod`, `test_format`, `test_fstring` and `test_json` closely | full suite | before every PR push |
| Portability | The forced portable multiply, a 32-bit build, and big endian through QEMU | the full differential | before each PR |

The nightly and weekly runs start in the milestone that needs them (M3), not before.

## Structured inputs

- Every power of two.
- Every subnormal boundary.
- All integers below 2⁵³ near powers of ten.
- The known hard cases from the literature. The list is collected when the structured suite is built.
- For mode 3 and `round`:
  - ndigits from −308 to 323;
  - exact ties, such as 0.125 to 2 places;
  - inputs whose result is empty.

## Harness

- `harness/` holds the C drivers. Each one calls both implementations on the same input and compares digits, decpt and sign byte for byte.
- Claude writes the harness in M0 ([D-10](DECISIONS.md#d-10--2026-11-27--a-lighter-method)).
- How it reaches `_Py_dg_dtoa` is open ([ARCHITECTURE.md](ARCHITECTURE.md#open-design-questions)).
- M0's aim: the harness reproduces Python's own output (`repr`, `format`, `round`) on about 10⁶ inputs in all three modes. This shows that calling `_Py_dg_dtoa` directly sees exactly what Python prints.

## Portability

- **The portable multiply.** Force it on with the macro ([ARCHITECTURE.md](ARCHITECTURE.md#the-64--128-multiply)), and run the full differential suite.
- **A 32-bit build**, for example `-m32` on x86.
- **Big endian**, through QEMU user mode.
- **MSVC (`_umul128`, `__umulh`).** There is no local machine for these paths. CPython's CI covers them at PR time, unless a Windows runner is set up earlier.

## Benchmarks

- Use pyperf microbenchmarks on the same input classes that floatium published: random bits, financial, scientific, and integer valued. That keeps the numbers comparable.
- Time `repr(x)`, `f"{x:.4f}"` and `round(x, 2)`, before and after.
- Run on x86-64, and on ARM if a machine can be borrowed.
- Report code size, in lines of C and in object file bytes, against dtoa.c's 2,855 lines today. The line count is the plan's figure; M0 recounts it.
- Lead the writeup with formatting, since parsing stays unchanged.
