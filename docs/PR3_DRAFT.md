# Draft: PR 3, remove Gay's digit generation from dtoa.c

**Claude's draft. PR 3 waits until the maintainers trust PRs 1 and 2** ([ROADMAP.md](ROADMAP.md#prs)). [PR2_DRAFT.md](PR2_DRAFT.md) puts that at once both have been in a release. **The owner opens the issue and the PR.** Before opening:
- the owner has reviewed every changed line and can explain it without notes ([ROADMAP.md](ROADMAP.md#before-each-pr));
- the patch is regenerated against current CPython main, on top of PRs 1 and 2 as merged, and every check below is rerun there;
- the issue number replaces `gh-NNNNNN` below and in item 10 of dtoa.c's header comment.

## The patch

`tools/dtoa_pr3.patch` applies on top of `tools/dtoa_router.patch` (PR 1) and `tools/dtoa_router_modes23.patch` (PR 2). `USCALE_MODES=pr3 tools/cpython_uscale.sh` applies all three. `tools/pr2.sh test` checks that PRs 1 and 2 as sent give the same tree as `USCALE_MODES=023`, so the patch applies on top of them too. It changes `Python/dtoa.c` only: 28 lines in, 713 out. There are no build file changes.

**Deleted:**
- **The rest of `_Py_dg_dtoa`.** Everything after the router's two calls goes: the log10 estimate, the floating-point fast path, the small-integer path and the Bigint digit loops, with Gay's modes 1 and 4 to 9.
- **The modes 2 and 3 fallback.** A negative return from `uscale_dtoa_fixed` now ends in `assert(0); return NULL;` instead of falling through to Gay's code. It fails only in cases that `Uscale.exact_calls_fit` and `Uscale.mode3_fast_exact_fits` rule out (D-21). Mode 0 has had no fallback since PR 1 (D-26).
- **Two static functions:** `d2b` and `lo0bits`. Only Gay's `_Py_dg_dtoa` called them.
- **Six macros:** `Exp_shift1`, `Exp_11`, `Bletch`, `Quick_max` and `Int_max`, with the comments that derive the last three, and `iInc`, which was defined inside the removed code.

**Kept, and byte-identical to the baseline:**
- `_Py_dg_strtod`, and the 19 static functions it reaches:
  - allocation: `Balloc` and `Bfree`, both versions of each;
  - arithmetic: `multadd`, `s2b`, `hi0bits`, `i2b`, `mult`, `pow5mult` (both versions), `lshift`, `cmp`, `diff`;
  - conversion: `ulp`, `b2d`, `sd2b`, `ratio`;
  - `bigcomp` and its helpers: `dshift`, `quorem`, `sulp`.
- The tables `tens`, `bigtens` and `tinytens`.
- `rv_alloc` and `nrv_alloc`: the router returns through them, so that `_Py_dg_freedtoa` keeps working (SPEC_05).
- `_Py_dg_freedtoa`, `_PyDtoa_Init` and `_PyDtoa_Fini`. The `p5s` cache that Init builds now serves `pow5mult` for the parser only.

Every hunk outside `_Py_dg_dtoa` and the file's header comment is a pure deletion.

**How the kept set was found.** Three independent checks agree:
1. **Compiler warnings.** `gcc -Wunused-function -Wunused-macros -Wunused-const-variable=2` ran in seven configurations: the default, `NDEBUG`, `Py_DEBUG`, `Py_USING_MEMORY_DEBUGGER`, `Py_GIL_DISABLED`, `Py_DEBUG` with `Py_USING_MEMORY_DEBUGGER`, and `Py_GIL_DISABLED` with `NDEBUG`. Removing what it flagged and running it again ended at a fixed point after three rounds: first `d2b` and the five macros, then `lo0bits`, then nothing new. The PR 1+2 file gives no unused-function warning in any of the seven.
2. **The call graph.** `gcc -fcallgraph-info` was run on the PR 1+2 file, in the default, debug and memory-debugger configurations. From `_Py_dg_strtod` it reaches exactly the 19 functions above. From `_PyDtoa_Init`, `_PyDtoa_Fini` and `_Py_dg_freedtoa` it reaches `Balloc`, `Bfree`, `i2b` and `mult` (only `Bfree` under `Py_USING_MEMORY_DEBUGGER`, where Init and Fini are empty). Only `d2b`, `lo0bits`, `rv_alloc` and `nrv_alloc` are reached through `_Py_dg_dtoa` alone. In the PR 3 file, every function is reachable from the five entry points.
3. **A text comparison.** Each function in the PR 3 file was compared with the same function in the baseline dtoa.c. All are identical except `_Py_dg_dtoa`.

**Other modes.** CPython calls `_Py_dg_dtoa` with modes 0, 2 and 3 only:
- `Python/pystrtod.c:1262–1289`, where `PyOS_double_to_string` picks the mode for `format_float_short` (which calls dtoa at line 1002) and rejects any other format code with `PyErr_BadInternalCall`;
- `Objects/floatobject.c:923`, which uses mode 3.

The function is private: it is declared only in `Include/internal/pycore_dtoa.h`, and this build compiles it with `-fvisibility=hidden`. After PR 3, for a finite nonzero double and any other mode, it fails `assert(0)` in a debug build and returns NULL in a release build. Both callers report NULL as MemoryError. Zero, Infinity and NaN still take the quick returns in every mode, with the answer Gay's code gave in every mode. The alternatives:
- **`Py_UNREACHABLE()`:** this is `__builtin_unreachable()` in a release build, so a misuse would be undefined behaviour. Rejected.
- **`Py_FatalError`:** loud in every build, but it kills the process over a bad argument to a private function with two callers. Heavier than needed.
- **A real exception, such as `PyErr_BadInternalCall`:** dtoa sets no Python exceptions, and both callers would overwrite it with MemoryError. It would need changes to the callers. Rejected.
- **Mapping modes the way Gay did:** he read modes outside 0 to 9 as mode 0, and modes 6 to 9 as mode − 4. That gives exact answers for modes 6 and 7 only. Modes 1, 4 and 5 have no exact equivalent in the new core. A partial emulation adds code that nothing calls.
- **Keeping Gay's code for the other modes:** keeps about 550 lines that nothing calls, which is what this PR removes.

The cost of the choice: a future caller that passes another mode gets a misleading MemoryError in a release build. Its debug-build tests abort at the assertion (`dtoa.c:2152` in the patched file), so it would not get far.

**Comments.**
- The header comment gets item 10, and `d2b` leaves item 3's list of functions.
- The comment before `_Py_dg_dtoa` and its list of modes now describe what is left.
- The router's comments no longer say "the code below does".
- Items 8 and 9 stay as history. Item 10 says that their dtoa code went, and that `uscale.c` applies 9's clamp itself. 9's `size_t` change to `rv_alloc` stays.

**Left as they are, on purpose:**
- Two comments in kept code still name removed things: `sd2b`'s "Similar to d2b", and `pow5mult`'s "For double-to-string conversion, the maximum value of k is limited by DBL_MAX_10_EXP". Leaving them keeps the parser's code byte-identical, which makes the review a matter of reading deletions. If reviewers want them fixed, that is two comment edits.
- Eleven macros were already unused at the baseline: `Nbits`, `Emax`, `Emin`, `Tiny0`, `Rounding`, `ULbits`, `kshift`, `Storeinc`, `POSINF_WORD0`, `POSINF_WORD1` and `Exp_msk11`. This change does not make them unused.
- `_Py_SET_53BIT_PRECISION_START` and `_END` around the `_Py_dg_dtoa` calls (`pystrtod.c:1001`, `floatobject.c:922`). The new core uses integers only once it has read the bits, so dtoa no longer needs them; `_Py_dg_strtod` still does. Removing them, and updating the comment in `pycore_pymath.h:62`, is a separate change.

**NEWS:** nothing changes for users, so the `skip news` label may be enough. If an entry is wanted, under `Core_and_Builtins`:

> Remove David Gay's digit generation from :file:`Python/dtoa.c`. Float formatting has used the uscale code in :file:`Python/uscale.c` since :gh:`NNNNNN`. The output is unchanged.

## Measured

On the pinned baseline `cb9d78f2`, with GCC 14.2.1 and CPython's release flags (`-O3 -DNDEBUG`). Line counts come from `wc -l`. Code lines are the non-blank lines left after `gcc -fpreprocessed -dD -E -P` strips the comments. Sizes are `size`'s text column; all three have no data and no bss.

| | Baseline | PR 1 + 2 | PR 3 |
|---|---|---|---|
| `dtoa.c`, lines | 2,855 | 2,884 | 2,199 |
| `dtoa.c`, code lines | 1,978 | 1,997 | 1,438 |
| `dtoa.o`, text bytes | 26,983 | 27,911 | 17,063 |
| `_Py_dg_dtoa`, machine code bytes (`nm -S`) | 9,655 | 10,582 | 766 |
| `_Py_dg_strtod`, machine code bytes | 9,981 | 9,981 | 10,545 |
| `uscale.o`, text bytes | none | 10,830 | 10,830 |
| `dtoa.o` + `uscale.o` | 26,983 | 38,741 | 27,893 |

- PR 3 takes 685 lines (559 code lines) and 10,848 bytes of object code out of `dtoa.o`.
- `_Py_dg_strtod`'s machine code grows by 564 bytes although its source is unchanged. Once `_Py_dg_dtoa` stopped calling them, GCC inlines `quorem` and `diff` into it; neither is a separate symbol in the PR 3 object.
- Overall, the two files together are 910 bytes larger than the baseline's `dtoa.o`. In a PGO+LTO build (`--enable-optimizations --with-lto`), as python.org's are made, the whole interpreter's text is 2,936 bytes smaller than the baseline's; LTO decides across the binary, so that figure is the binary's, not the two files'. The powers of ten table is 1,048 bytes of `uscale.o`: every 16th entry, 5^r, and a 2-bit correction per entry, from which the code rebuilds the other 650 entries it reads. Those 650 in full would be 10,400 bytes. An earlier version stored 801 entries in full, 12,816 bytes, and the two files were then 13,948 bytes larger.

## Checks run

All on the pinned baseline, Linux x86-64, in `build/cpython-pr3`.

- **Build:** `USCALE_DST=$PWD/build/cpython-pr3 USCALE_MODES=pr3 tools/cpython_uscale.sh build` applied the three patches to a clean tree and built it. The dtoa.c the patches produce is byte-identical to the edited one. The build log has no warnings, including the compile of `dtoa.c`. `make smelly` printed "OK: all exported symbols of all libraries are prefixed with 'Py' or '_Py' or are covered by exceptions".
- **Full test suite:** `tools/cpython_uscale.sh fulltest -j8` ended with "Result: SUCCESS": 463 test files OK, 52,811 tests run, 2,888 skipped. 15 test files were skipped and 9 more were denied resources: the same lists, and the same totals, as the full run of PR 1 + 2. It took 3 min 40 s.
- **Formatting output:** `tests/py_format_diff.py --count 300000 --seed 5` printed the same output under the baseline and PR 3, according to `cmp`. That is repr, str, `'e'`, `'f'`, `'g'` and `'%'` at 18 precisions up to 800, and `round` at 19 values of n, for 360,037 floats and their negations: 720,074 lines.
- **Parsing:** `tests/py_strtod_diff.py --count 300000 --seed 5` printed the same output under both, according to `cmp`. It covers 900,079 strings, each with the bits of `float(s)` or the exception's name. The strings:
  - fixed hard cases: `1e-400`, `2.4703282292062328e-324`, `1.7976931348623158e308`, `2.2250738585072011e-308`, and digit strings up to 10,000 long;
  - exact halfway points between neighbouring doubles, written out in full, then nudged just above and just below. `_Py_dg_strtod` truncates a string of more than 40 significant digits and settles the close cases with `bigcomp`, and these are such cases;
  - 300,000 random decimals;
  - 17-digit and 16-digit strings near random doubles.
- **Other modes:** a small embedding program called `_Py_dg_dtoa` with modes −1 to 10 on 1.5, 0.0 and −inf.
  - Release build: modes 0, 2 and 3 gave `"15"`, decpt 1. Every other mode gave NULL for 1.5, and `"0"` and `"Infinity"` for the special values, as before.
  - With `dtoa.c` compiled without `NDEBUG`: the program stopped at "dtoa.c:2152: _Py_dg_dtoa: Assertion `0' failed".

**Not checked:**
- MSVC and the `PCbuild` projects for PR 3 itself: CI builds PRs 1 and 2 with MSVC (x64, x86, ARM64), but not PR 3. PR 3 changes no build file.
- A free-threaded build of PR 3. Only the compile with `-DPy_GIL_DISABLED` above was done, for the unused-code analysis, not a build and test run.
- clang, which is not installed here.
- 32-bit and big-endian platforms. The kept code is unchanged, and the removed code is gone on every platform, but nothing was built there.

## The PR description

**Title:** gh-NNNNNN: Remove the unused digit generation from dtoa.c

Since gh-NNNNNN (PR 1) and gh-NNNNNN (PR 2), `_Py_dg_dtoa` gets its digits from `Python/uscale.c` in modes 0, 2 and 3, the only modes CPython uses. Gay's digit generation stayed behind as a fallback that the new code never takes. This PR removes it: the rest of `_Py_dg_dtoa`, and `d2b`, `lo0bits` and six macros that only it used. `_Py_dg_strtod` and everything it uses are unchanged, byte for byte. So are `rv_alloc`, `nrv_alloc` and `_Py_dg_freedtoa`, through which the result is still allocated and freed.

`_Py_dg_dtoa` is private, and its callers pass only modes 0, 2 and 3. For any other mode and a finite nonzero double it now fails an assertion in a debug build and returns NULL otherwise. Before, it ran Gay's mode.

`dtoa.c` goes from 2,884 to 2,199 lines, and `dtoa.o` from 27,911 to 17,063 bytes of code. The output of float formatting and parsing is unchanged. **TODO: rerun on main.** On the pinned baseline the full test suite passes, and the formatting and parsing of about 1.6 million values match the unpatched interpreter byte for byte (commands in the linked repository).

**AI disclosure:** the patch and this analysis were prepared by Claude (Anthropic) under rules kept in the project repository. I have reviewed every line of this PR and can explain it.
