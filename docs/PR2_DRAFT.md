# Draft: PR 2, modes 2 and 3 (`'e'`, `'f'`, `'g'`, `round`) through uscale

**Claude's draft. The owner opens it, after PR 1 has been reviewed and merged** ([ROADMAP.md](ROADMAP.md#prs)). The checklist in [PR1_DRAFT.md](PR1_DRAFT.md) applies again: the owner reviews every changed line and can explain it, the patch is regenerated against current CPython main and every suite rerun there, and the issue number replaces `gh-NNNNNN`.

## The patch

`tools/pr2.sh` writes it to `build/pr2/pr2.patch`, on top of PR 1's `build/pr1/pr1.patch`, generated and never edited by hand. `tools/pr2.sh test` applies both to a fresh checkout of the baseline and checks that the result is exactly the tree that `USCALE_MODES=023 tools/cpython_uscale.sh` builds and tests ([D-24](DECISIONS.md#d-24--2026-11-28--pr-1s-file-is-cut-from-c-by-a-script)).

- **Changed:** `Python/uscale.c` and `Python/uscale.h` become the whole of `c/`: FixedWidth, the exact path on fixed-size integers, and the mode 2 and 3 router, about 490 more lines of code. `Python/dtoa.c` routes modes 2 and 3 to `uscale_dtoa_fixed`, through a 768-byte stack buffer and `nrv_alloc` (`tools/dtoa_router_modes23.patch`). No build files change.
- **NEWS:** `Misc/NEWS.d/next/Core_and_Builtins/<date>.gh-issue-NNNNNN.<nonce>.rst`:

  > Formatting a :class:`float` with ``'e'``, ``'f'``, ``'g'`` or ``'%'``, and :func:`round` with a :class:`float` argument, are faster: the digits now come from Russ Cox's uscale algorithm instead of David Gay's dtoa.c. The output is unchanged.

## The PR description

**Title:** gh-NNNNNN: Use uscale for float formatting with a precision, and for round()

`_Py_dg_dtoa` in modes 2 and 3 now gets its digits from `Python/uscale.c` too. Mode 2 serves `'e'` and `'g'` with a precision (and marshal's `'g'` at 17 digits); mode 3 serves `'f'`, `'%'` and `round(x, n)`. The interface, the output and the memory contract are unchanged.
- **Mode 2, n ≤ 18 digits:** Cox's fixed-width printer, one 64 × 128-bit multiply.
- **Mode 3:** one such multiply at the requested decimal place whenever its shift fits in a word. No decimal exponent is computed.
- **Everything else** (more than 18 significant digits, or a place far from the value): an exact path on 2,560-bit integers on the stack. That is enough for every double and every `ndigits`, so nothing is allocated except the result, which never exceeds 767 digits.

**Why:** `'g'` and `'e'` formatting are **TODO: 1.9 to 3.7 times** faster, and `'f'` and `round` **TODO: 1.2 to 5.8 times**, depending on the input (numbers and command in the discussion thread).

**Output is identical:** **TODO: rerun on main.** On the pinned baseline, the new code matched `_Py_dg_dtoa` byte for byte in both modes on **TODO: 10^9** random bit patterns with random `ndigits`, random subnormals, every power of two and exponent boundary, every `round(x, n)` for n from −308 to 323, `ndigits` at the limits of dtoa.c's clamp, and the hardest doubles for each binade. That held on both the 128-bit multiply and the portable 32-bit path. The full test suite passes.

**Correctness proof:** in Lean 4 (link at a fixed commit). The fixed-width printer returns the correctly rounded n-digit decimal, ties to even (`fixed_correct`). The router meets dtoa.c's contract for modes 2 and 3 for every bit pattern and every C `int` `ndigits` (`dtoa_mode2_correct`, `dtoa_mode3_correct`), with the exact path's integers proven to fit in 2,560 bits (`exact_calls_fit`, `mode3_fast_exact_fits`) and the result in 767 digits. As in PR 1, the proof covers the algorithm, not the C. The C follows the Lean definitions function by function and is tested against them directly.

**Follow-up:** PR 3 deletes Gay's digit generation from dtoa.c, keeping `_Py_dg_strtod`, once PRs 1 and 2 have been in a release.

**AI disclosure:** as in PR 1.
