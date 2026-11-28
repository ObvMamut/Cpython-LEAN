# Draft: PR 1, mode 0 (`repr`) through uscale

**Claude's draft. The owner opens the issue and the PR, and only after the discussion post has a response from a core developer that does not object to the approach** ([ROADMAP.md](ROADMAP.md#prs)). Before opening:
- the owner has reviewed every changed line and can explain it without notes ([ROADMAP.md](ROADMAP.md#before-each-pr));
- the patch is regenerated against current CPython main, not the pinned baseline, and every suite is rerun there;
- the issue number replaces `gh-NNNNNN` below;
- the PSF contributor agreement is signed.

## The patch

`tools/pr1.sh` writes it to `build/pr1/pr1.patch`, generated from `c/` and never edited by hand. `tools/pr1.sh test` also builds it and checks it (below).

- **New:** `Python/uscale.c`, `Python/uscale.h`, `Python/uscale_mul.h`, `Python/uscale_pow10.h`. This is the mode 0 part of `c/uscale.c` only, cut by `tools/pr1_core.py`: the helpers, the logarithms, unpack64, uscale and the table, the unrounded operations, `trim_zeros`, Short and the digit string. That is 20 functions, each byte-identical to the one in `c/uscale.c`, in 271 lines of code; 4.0 KB of object code in CPython's build, 1.0 KB of it the table. The table holds every 16th power of ten in full, and `pow10_entry` rebuilds the others, proven exact for all 650 that the code reads. FixedWidth, the exact path and the mode 2 and 3 router wait for PR 2.
- **Changed:** `Python/dtoa.c` gets 15 lines. After its quick returns for Infinity, NaN and zero, mode 0 allocates its result with `rv_alloc` and has `uscale_dtoa_short` write the digits straight into it (`tools/dtoa_router.patch`, [D-33](DECISIONS.md#d-33--2026-11-28--mode-0-writes-its-digits-in-place)). There is no fallback to Gay's code in mode 0, because `uscale_dtoa_short` has no failure return ([D-26](DECISIONS.md#d-26--2026-11-28--no-mode-0-fallback-in-pr-1)).
- **Build files:** `Makefile.pre.in`, and the `pythoncore` and `_freeze_module` projects with their `.filters` files under `PCbuild`.
- **NEWS:** `Misc/NEWS.d/next/Core_and_Builtins/<date>.gh-issue-NNNNNN.<nonce>.rst`, made with `blurb add`:

  > :func:`repr` and :func:`str` of a :class:`float` are faster: the shortest digits now come from Russ Cox's uscale algorithm instead of David Gay's dtoa.c. The output is unchanged.

## The PR description

**Title:** gh-NNNNNN: Use Cox's uscale for the shortest float repr

`_Py_dg_dtoa` in mode 0, which `repr(float)` and `str(float)` use, now gets its digits from a new file, `Python/uscale.c`. It implements Russ Cox's shortest printer ("Floating-Point Printing and Parsing Can Be Simple And Fast", 2026), which Go ships. The interface, the output and the memory contract (`_Py_dg_freedtoa`) are unchanged. Every other mode, and `_Py_dg_strtod`, still runs Gay's code.

**Why:** `repr` is **TODO: 1.9 to 6.4 times** faster, depending on the input (numbers and command in the discussion thread). The new code is about 270 lines of C plus a generated table of 1.2 KB, with no heap allocation and no floating point after the bits are read.

**Output is identical:** **TODO: rerun on main.** On the pinned baseline, the new code matched `_Py_dg_dtoa` byte for byte on 10^8 random bit patterns, 10^7 random subnormals, every power of two and exponent boundary, and 314,547 doubles chosen as the hardest for each binade, on both the 128-bit multiply and the portable 32-bit path. The full test suite passes.

**Correctness proof:** the algorithm is proven correct in Lean 4 (link at a fixed commit). For every finite double, it returns the shortest decimal that rounds back to it, the closest one, ties to even. Each C function names the Lean definition it translates and the theorem that covers it. The proof covers the algorithm, not the C. The C is tied to it by that line-by-line structure, by a table generated from Lean, and by testing the C against the Lean definitions directly.

**Follow-ups:** PR 2 routes modes 2 and 3 (`'e'`, `'f'`, `'g'`, `round`). PR 3 removes Gay's digit generation once both are trusted.

**AI disclosure:** the C translation and the Lean proofs were written by Claude (Anthropic) under rules kept in the project repository. I have reviewed every line of this PR and can explain it.
