# Draft: PR 4, parse up to 19 digits with uscale

**Claude's draft (M7, [D-39](DECISIONS.md#d-39--2026-11-28--m7-parsing-for-16-to-19-digits-only), [D-40](DECISIONS.md#d-40--2026-11-28--m7-done-parsing-proven-routed-and-measured)). The owner opens the issue and the PR.** Before opening:
- the owner has reviewed every changed line and can explain it without notes, starting with `ParseCorrect` in `lean/Uscale/Spec.lean` ([ROADMAP.md](ROADMAP.md#before-each-pr));
- the patch is regenerated against current CPython main, on top of the earlier PRs as merged, and every check below is rerun there;
- the issue number replaces `gh-NNNNNN` below.

**Order.** The new code needs only what PR 1 adds to `Python/uscale.c` (`uscale`, `prescale`, `log2_pow10`, the rounding of an unrounded number). `tools/dtoa_strtod.patch` applies with `git apply --check` both on PRs 1 + 2 and on PR 3, since `_Py_dg_strtod` is the same in both. This repository builds and tests it on top of PR 3 (`USCALE_MODES=pr4`).

## The patch

Three files, 88 lines in, 1 out:
- **`Python/dtoa.c`** (`tools/dtoa_strtod.patch`, +20 lines, −1). In `_Py_dg_strtod`, after Gay's floating-point fast path and before his big-integer correction: when the input has at most 19 significant digits, they form d < 10^19 < 2^64, and `uscale_strtod_digits(d, e, &bits)` is asked for the double nearest d · 10^e. If it answers, the function returns it through `ret:`, which applies the sign. If it declines, Gay's code runs as before. The include line names the new function.
- **`Python/uscale.c`** (+59 lines): `uscale_strtod_digits`, Cox's `Parse`. It picks a binary exponent so that z = d · 2^exp · 10^e lies in [2^52, 2^54) (1074 for a subnormal), computes the unrounded ⟨z⟩ with one `uscale` call, shifts one more bit out if ⟨z⟩ rounds to 2^53 or more, and rounds the significand, ties to even.
- **`Python/uscale.h`** (+9 lines): its declaration, its `_Py_` name for `make smelly`, and `<stdint.h>`.

**What stays Gay's:** the syntax, `*se`, the fast path (at most 15 digits times 10^k for |k| ≤ 22), inputs of 20 or more significant digits, and every input the new function declines:
- e outside the table's [−308, 341]: in practice, 17-digit strings below about 1e−292, and short strings near the subnormals such as `1e-320`;
- results that round to 0 or to infinity, so `errno` (ERANGE on overflow) and the signs of zero come from Gay's code as before.

## What is proven, and what is not

Proven in Lean, against an exact rational model (PROOF.md):
- `uscale_correct_parse`: the optimized `uscale` returns ⟨x · 2^e · 10^p⟩ exactly for every 64-bit x ≥ 2^63, |p| ≤ 400 and shift 8 to 63. A new kernel check bounds the table entries from above; Cox's Theorem 1 gives only the bound from below.
- `parse_digits_correct : ParseCorrect parse_digits`: the word-level twin of `uscale_strtod_digits`, whenever it answers, returns the pattern of the positive finite double rnd₆₄(d · 10^p), the one nearest, ties to even.

Not proven: that the C implements the twin, and the router in `dtoa.c`. The C is tied to the twin by structure, by `make -C harness twins` (the `Q` cases), and by the differential tests below.

## Measured

On the pinned baseline `cb9d78f2`, GCC 14.2.1, CPython's default flags (`-O3 -DNDEBUG`).

**Instructions per `float(s)`**, from callgrind: `float_vectorcall` and `_Py_dg_strtod` inclusive, 20,000 strings per class, in `build/cpython` (baseline) and `build/cpython-pr4`:

| Strings | `float(s)` before | after | | `_Py_dg_strtod` before | after |
|---|---|---|---|---|---|
| `repr` of random bit patterns | 4,457 | 1,853 | 2.4× fewer | 3,694 | 1,103 |
| `repr` of integers below 2^53 | 1,867 | 1,338 | 1.4× | 1,239 | 720 |
| scientific, 1 to 6 digits × 10^(−30..30) | 780 | 612 | 1.27× | 432 | 266 |
| financial, 2 decimals | 630 | 632 | the same | 284 | 286 |

Financial values stay on Gay's fast path. Scientific values gain where the exponent is beyond the fast path's ±22.

**Wall time**, `bench/bench_format.py`'s `float(repr)` row: `float(s)` on the strings `repr(x)` writes, 10,000 per class. Each interpreter's fastest of 6 rounds, pinned to one core, the order alternating; the speedup is the median of the per-round ratios:

| ns per `float(s)` | baseline | PR 3 | PR 4 | PR 4 against the baseline |
|---|---|---|---|---|
| random bit patterns | 292.7 | 296.6 | 98.5 | **2.99×** |
| financial | 42.6 | 41.4 | 42.2 | the same |
| scientific | 77.6 | 76.2 | 59.2 | 1.29× |
| integer | 90.3 | 87.1 | 65.6 | 1.29× |

`round(x, 2)` parses its own output, so it gains too where the rounded value has more than 15 digits: integers 202.8 → 166.8 ns against PR 3 (1.17×); the other classes within 2%. The printing rows, whose code PR 4 does not touch, read 0.96× to 1.01× of PR 3's: on random bit patterns `repr` runs exactly the same 31,150,543 instructions for 20,000 calls in both builds (callgrind), so those differences are the clock and code layout.

**Size**, `size`'s text column:

| | PR 3 | PR 4 |
|---|---|---|
| `dtoa.o` | 17,063 | 16,839 |
| `uscale.o` | 10,830 | 11,438 |
| both | 27,893 | 28,277 |

`uscale_strtod_digits` is 539 bytes, with `uscale` and the table read inlined. `_Py_dg_strtod` shrinks by 236 bytes, from 10,545 to 10,309: its source only gains the router, so the difference is GCC's inlining.

## Checks run

All on the pinned baseline, Linux x86-64.
- **The C against Gay's parser** (`make -C harness parse`, `harness/parsecheck.c`). For each double of the input sets, the decimals made from it: its shortest digits, its roundings to 16 to 19 digits and their neighbours ±1, the halfway point to the next double cut to 16 to 19 digits and the cut + 1, a random decimal near it and a random decimal anywhere. With 10^7 random and 10^6 subnormal doubles (seed 3000), 223,754,638 answers matched `_Py_dg_strtod`'s bits, with the native and with the portable multiply, and no decline fell outside the two the contract allows. Four bugs planted in copies of the C were each caught.
- **The C against its Lean twin:** `make -C harness twins`, 10,936 `Q` cases among 150,984, all equal; 1,896 of them declines.
- **The CPython suite**, `USCALE_MODES=pr4 tools/cpython_uscale.sh fulltest -j6`: "Result: SUCCESS", 463 test files OK, 52,811 tests run.
- **Parsing at the Python level:** `tests/py_strtod_diff.py` printed the same 500,079 lines under the baseline and PR 4, according to `cmp`. Since M7 it includes halfway points cut to 16 to 19 digits, which take the new path.
- **Other targets:** `tools/cross_check.sh` ran the `Q` cases on i386, armhf, powerpc, aarch64 (gcc and clang), s390x and ppc64, with both multiplies, and every `--gen` run was identical to x86-64's (48 of 48). `tools/sanitize_check.sh` ran them under ASan + UBSan, identical up to `--count 20000000`, and parsecheck under UBSan and under ASan + UBSan: "OK, all 22789480 answers matched" in both.
- **Warnings:** gcc with `-Wall -Wextra -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Werror` is clean on `uscale.c`, with both multiplies. clang 23's `-Weverything` reports nothing in the new section; its one new warning is `-Wreserved-identifier` on the `_Py_` name, as for the two existing ones.

**Not checked:**
- The router in `dtoa.c` with MSVC, a free-threaded build, 32-bit or big-endian targets: CI builds PRs 1 and 2 there, not PR 4. `uscale_strtod_digits` itself is compiled and run by CI's core job with MSVC, through the `Q` cases.
- A PGO+LTO build of PR 4.

## The PR description

**Title:** gh-NNNNNN: Faster float() for inputs of up to 19 significant digits

`_Py_dg_strtod` settles every input that its floating-point fast path cannot handle with big-integer arithmetic. That covers the 16 and 17 digits that `repr()` writes, so `float(repr(x))` and `json.loads` of floats Python wrote take that slow path. This PR adds a step before it: when the input has at most 19 significant digits, `uscale_strtod_digits` in `Python/uscale.c` computes the correctly rounded double with one 64 × 128-bit multiplication, the same `uscale` primitive that formatting has used since gh-NNNNNN (PR 1). It declines results that round to 0 or to infinity, and powers of ten outside its table, and Gay's code handles those as before. Inputs with 20 or more digits are unchanged.

**TODO: rerun on main.** On the pinned baseline, `float(s)` takes 2.4 times fewer instructions on `repr` of random doubles, and parsing matches the unpatched interpreter bit for bit on about 224 million decimals (commands in the linked repository). The algorithm is proven correct in Lean 4 against an exact rational model; that the C implements it is checked by testing, not proven.

**AI disclosure:** the patch and this analysis were prepared by Claude (Anthropic) under rules kept in the project repository. I have reviewed every line of this PR and can explain it.

**NEWS**, under `Core_and_Builtins`:

> :func:`float` and float literals with up to 19 significant digits are parsed faster: the conversion now uses Russ Cox's uscale algorithm instead of David Gay's big-integer correction. The result is unchanged.
