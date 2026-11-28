# Decisions

This file has one short block per decision. Since [D-15](#d-15--2026-11-27--the-owner-hands-the-project-to-claude), Claude decides and records the decision here, and the owner can revise any entry.

Rule 2 exceptions are recorded here before they happen: an axiom, `native_decide`, or a `sorry` left in something called done.

Each entry has a heading, `D-NN · YYYY-MM-DD · title`, followed by the decision and the reason for it, in a sentence or two.

## Decided

### D-01 · 2026-11-26 · Formatting only; parsing out of scope

`_Py_dg_strtod` stays Gay's code. Gains on short inputs are about 1×, and the contract surface is larger. Parsing is a stretch goal.

- **Measured later** (D-39): about 1× holds for short inputs only. For `repr`'s 17 digits Gay's strtod is 83% of `float(s)`, and uscale parses them 5.3 times faster. M7 replaces Gay's big-integer correction for 16 to 19 digits.

### D-02 · 2026-11-26 · Own binary64 model, not FloatSpec

The model is self-contained, with its own rnd₆₄, because FloatSpec still has open `sorry`s. Agreement with Lean core's `Float.Model` is a stretch goal.

### D-03 · 2026-11-26 · Integers and rationals, never reals

Every quantity is a power of 2 or 10 times an integer, so equality is decidable and no analysis is needed.

### D-04 · 2026-11-26 · Write the C from the Lean definitions

The C is a line by line translation of the Lean definitions, with twins (CLAUDE.md rule 4), so the provenance is ours. Reading Go's code or the Ruby PR is fine once its licence is checked. Copying from them is not the plan.

### D-05 · 2026-11-26 · Staged upstreaming, mode 0 first

The order is PR 1 (mode 0), then PR 2 (modes 2 and 3 with the exact path), then PR 3 (deleting dead code). Ask on discuss.python.org before building modes 2 and 3.

### D-06 · 2026-11-26 · Lean stays out of CPython

CPython will not vendor Lean. The C comments cite theorem names, and each PR links this repository at a fixed commit.

### D-07 · 2026-11-26 · strtod and _dtoa_state stay

The per-interpreter big integer pools, with `_PyDtoa_Init` and `_PyDtoa_Fini`, stay until parsing is replaced too.

### D-08 · 2026-11-26 · 19 weeks, not 3

The schedule runs from 1 December 2026 to mid April 2027. It replaces the three-week plan from October.

### D-09 · 2026-11-27 · Docs architecture

There are nine files, each owning its facts, listed in the map in [CLAUDE.md](../CLAUDE.md#where-things-are). Every fact lives in one place, and the other files link to it.

### D-10 · 2026-11-27 · A lighter method

What changes:
- There are no frozen tests or harness, no formal gates and no pasted-output logs.
- Each milestone has a one-line aim ([ROADMAP.md](ROADMAP.md#milestones)).
- Claude writes the harness in M0.

What stays: the owner alone edits `Spec.lean`, because it is the main guard against proving a weaker statement than intended. *D-15 replaced this.*

Why: the owner wants a method "a tad less professional" than the plan of 26 Nov 2026.

### D-11 · 2026-11-27 · The harness links a pinned CPython build

The harness links the static `libpython3.16.a` from a plain `./configure && make` of the baseline, and starts an interpreter in process (`harness/oracle.c`). It does not compile dtoa.c alone with a shim. The reasons:
- dtoa.c reads its Bigint pools from the interpreter state (`_PyInterpreterState_GET()`, dtoa.c:337–349).
- This way the harness uses CPython's own `dtoa.o` and compiler flags.
- It can compare against Python's own `repr`, `format` and `round` in the same process.
- Static linking sidesteps the header's `extern` (not exported) declarations.

### D-12 · 2026-11-27 · CPython baseline

The baseline is CPython main at `cb9d78f2` (27 Nov 2026, 3.16.0a2+), recorded in [SPEC.md](SPEC.md) and pinned in `harness/Makefile`. When the baseline moves, change both and rerun the harness.

### D-13 · 2026-11-27 · Lean v4.36.0 with Mathlib v4.36.0

Claude drafted this, and D-15 made it a decision.

- `lean/lean-toolchain` pins `leanprover/lean4:v4.36.0`, the latest stable release on 27 Nov 2026.
- `lean/lakefile.toml` requires Mathlib at its matching tag, `v4.36.0`. `lake exe cache get` downloads prebuilt Mathlib, so nothing of Mathlib is compiled locally.
- Why Mathlib:
  - it has ℚ floors and ceilings, `Int.log` and `Int.clog`, and the tactics `field_simp`, `linarith` and `positivity`;
  - its theorems depend only on the three allowed axioms.
- The cost is the download and the time to load it.
- Move the toolchain and Mathlib together, on purpose, never just one of them.
- To undo it, revise this entry before M2 starts.
- **M2 was built on it before D-15** (27 Nov 2026, overnight). Undoing it now means porting `lean/Uscale/`. A version bump is likely cheap. Dropping Mathlib would mean redoing most proofs, which lean on its floor, ceiling and `Int.clog` lemmas and on `linarith`, `nlinarith`, `positivity` and `field_simp`.

### D-14 · 2026-11-27 · The large powers run in the kernel, without `native_decide`

Claude drafted this, and D-15 made it a decision.

- `checkAll_print` and `checkAll_parse` (`lean/Uscale/LargePow.lean`) evaluate all 746 entries with `decide +kernel`. The build of that file took 34 s.
- `#print axioms` shows only `propext` for them, and only `propext`, `Classical.choice` and `Quot.sound` for the theorems built on them. So the trust base stays the kernel, plus those three axioms.
- That answers the open question from M1: `native_decide` is not needed. If a later table or check is too slow for the kernel, the question reopens here.

### D-15 · 2026-11-27 · The owner hands the project to Claude

The owner asked to "change the md files a bit giving you permissions to do everythinig and continue autonomously" (27 Nov 2026).

What changes ([CLAUDE.md](../CLAUDE.md#autonomy)):
- **Spec.lean.** Claude writes the statements. This replaces the control kept in D-10.
- **`native_decide` and axioms.** Claude may use them when needed, recorded here first and disclosed in the README.
- **Milestones.** Claude runs them back to back. This drops "one milestone per session".
- **A stalled proof** is written up under Stuck and set aside. Work goes on elsewhere.
- **New layers** are Claude's call, recorded here.
- **Commits.** Claude commits on the branch `autonomous`, with the owner's identity, and the owner merges.
- **Modes 2 and 3** may be built before the discussion post gets a response. PR 2 still waits for it.
- **Open drafts become decisions.** D-13 and D-14 count as decided.

What stays with the owner: pushing, the discussion post, anything on python/cpython, the PSF agreement, the licence, and the review of every line before upstream.

The cost: one person now writes both the statements and the proofs, so a weak statement is easier to miss. What is left to guard against that:
- the 20-float check against Python before each proof;
- marking `Spec.lean` as a draft until the owner reviews it;
- that review, which comes before any PR.

### D-16 · 2026-11-27 · The shape of Spec.lean

Claude wrote `lean/Uscale/Spec.lean` under D-15. The owner has not reviewed it yet. The choices:
- **Statements are predicates on an implementation**, for example `ShortCorrect short`. They are fixed before the Lean twins exist, and each theorem in the theorem map proves one of them for a twin (`short_correct : ShortCorrect short_digits`).
- **binary64 is read from the 64-bit pattern**, as the C does: the sign bit, the exponent field and the fraction field, then `mant` and `expo`.
- **rnd₆₄ is defined directly**, not through the round trip interval. q = max(−1074, ⌊log₂ y⌋ − 52), round y / 2^q to an integer with ties to even, and the result is infinity from 2^1024 up. This settles PROOF.md's open item about values above DBL_MAX. The interval form (closed iff m is even, skewed below powers of two) becomes a theorem, `rnd64_eq_some_iff`, not an assumption.
- **`IsShortest`** has five conditions:
  - no trailing zero;
  - round trips;
  - no decimal with fewer digits round trips;
  - none with as many digits is closer;
  - an equally close one makes d even.

  The length is the digit count of d. A trailing zero only makes a number look longer, so nothing is lost.
- **Modes 2 and 3** are correct rounding at a decimal place, ties to even (`roundAt`):
  - mode 2 rounds at the n-th significant digit, with n = max(1, ndigits);
  - mode 3 rounds at 10^−ndigits, after dtoa's clamp to ±(INT_MAX − 1024);
  - an empty mode 3 result has decpt = −ndigits, after the clamp (the review of D-20 corrected this wording).
- **The router statements** (`DtoaMode0Correct`, `DtoaMode2Correct` and `DtoaMode3Correct`) cover every 64-bit pattern and every C `int` ndigits. They include Infinity, NaN and zero, with their signs.
- **`FixedCorrect` is limited to n ≤ 18**, Cox's bound. Longer requests are covered end to end by the mode 2 and mode 3 router statements, whatever path the router takes. `exact_path_correct` is left to M5, as an internal lemma.

### D-17 · 2026-11-27 · How the new C plugs into CPython

- **One entry point.** `uscale_dtoa_short(double x, char *buf, int *decpt)`, in `c/uscale.h`, writes the digits into a caller's buffer of 18 bytes. The exported symbol is `_Py_uscale_dtoa_short`, through a `#define`, because `make smelly` rejects libpython globals without a `Py` or `_Py` prefix.
- **The router is in dtoa.c** (`tools/dtoa_router.patch`, 11 lines there). After dtoa.c's own quick returns for Infinity, NaN and zero, mode 0 calls the new code and returns the digits through `nrv_alloc`, which uses `rv_alloc` and sets `*rve`. So `_Py_dg_freedtoa` keeps working (SPEC_05), and the new file needs nothing from Bigint.
- **A fallback to Gay's code** runs when the new code returns a negative value. It is for development only, while the core is a stub, and the final version must not need it.
- **No special compile rule.** The new file reads the double with `memcpy`, so it does not need dtoa.o's `-fno-strict-aliasing`.
- **`tools/cpython_uscale.sh`** builds a patched copy of the baseline in `build/cpython-uscale` and runs a test subset or the whole suite.

### D-18 · 2026-11-27 · The table's C form, and pe from a formula

- **Format.** `uscale_pow10[p - USCALE_POW10_MIN] = {hi, lo}` now means pm = hi · 2^64 − lo, with hi = ⌈pm / 2^64⌉. That is Cox's form, which his optimized uscale needs: the fast path reads hi alone, and the fix-up subtracts x · lo. The Lean twins are `pmHi` and `pmLo` (FastTable.lean). The M2 form, hi · 2^64 + lo, is gone.
- **Range.** Kept at p ∈ [−400, 400], the range the proofs cover. Short and FixedWidth use less, so trimming the table is a later size optimization. It needs no proof, only a narrower `hiFits` and `checkFast`.
- **pe from a formula, not a table.** The C computes lp = ⌊log₂ 10^p⌋ as `log2_pow10(p)` = (p · 108853) >> 15, and the shift as s = −(e + lp + 3). `pe_eq_log2_pow10` proves pe p = log2_pow10 p − 127 for |p| ≤ 642.
- **A finding about Cox's fix-up.** Cox proves the unoptimized uscale and says the optimized fix-up "has the same effect". On our inputs it does, but Theorem 1's middle ≠ 1 is not enough on its own to show it. The fix-up drops the borrow out of the low word of x · lo, and it reads mid − mid2 = 1 as "not sticky". Both are right only if the bits below the result also stay at least 2^64 away from the top. With R = x · pm mod 2^N and N = s + 129, that means R ≤ 2^N − 2^64. M2's `checkEntry` bounds only the other side. So FastTable.lean adds `checkFast`, an upper bound on the same quantity for 28 ≤ |p| ≤ 400, checked by the kernel in about 18 s. For |p| ≤ 27, `lowR_spacing` gives the upper bound. The result is `uscale_correct` in Fast.lean. This is worth telling Cox; it is not a bug in his code.

### D-19 · 2026-11-27 · A CI workflow, run only on push

- `.github/workflows/ci.yml` runs on push, pull request and by hand. It has three jobs:
  - `tools/check.sh`: the Lean build, axioms, forbidden terms, and the header regenerated;
  - the multiply test with gcc and clang, plus `-m32`;
  - the pinned baseline, the M0 check, diffcheck, and the patched CPython test subset.
- **No schedule.** The nightly 10^9 runs stay on the owner's NAS (TESTING.md), and the owner's rules rule out scheduled work that nobody asked for.
- **Not yet run.** GitHub Actions cannot run here, and pushing is the owner's. So the file is untested until the first push. It uses the free runners for public repositories and needs no secrets.

### D-20 · 2026-11-27 · An independent review of Spec.lean, and its fixes

An agent that had not written Spec.lean reviewed it against dtoa.c, Python and IEEE 754. It found no statement wrong as mathematics, and no case where the statements disagree with dtoa.
- **What it checked.** rnd₆₄ on every boundary: the subnormal ties, 2^−1022, binade edges, and 2^1024 − 2^970. An independent brute-force `IsShortest` matched `repr` on 59,422 doubles. 231,362 mode 2 and 3 cases matched dtoa. Python's output does not change under the other three rounding modes, on 40,000 floats.
- **Fixed, wording only** (no statement changed; the rename of a bound variable is not a change):
  - the header now lists what the statements do not cover: the C interface (NUL, `*rve`, `rv_alloc`, NULL when out of memory), the other modes, and the floating-point environment;
  - the header no longer says every definition is computable, and it points to SpecRef.lean;
  - `rnd64` is documented as meaningful for y ≥ 0 only;
  - the 32-bit `int` assumption behind `clampNdigits` and the router statements is stated;
  - the empty mode 3 decpt is −clampNdigits nd, not −ndigits, in Spec.lean, SPEC.md and D-16;
  - the parameter of `Mode2Spec` and `Mode3Spec` is renamed `nd`, away from the function `ndigits`;
  - SPEC.md's SPEC_02 row now says max(1, ndigits) digits before the zeros are stripped.
- **Already fixed** by the time the review finished: SpecCheck uses the proven reference (SpecRef.lean), and the README status was stale.

### D-21 · 2026-11-27 · The C core

`c/uscale.c` is translated from the twins in Twins.lean, Router.lean, Router23.lean and Exact.lean. Each of its 54 functions names its twin and the theorem that covers it.
- **A second entry point:** `uscale_dtoa_fixed(x, mode, ndigits, buf, bufsize, decpt)` for modes 2 and 3, exported as `_Py_uscale_dtoa_fixed`. `tools/dtoa_router_modes23.patch` routes those modes to it, on top of the mode 0 patch: that is PR 2.
- **No undefined or implementation-defined arithmetic.** The logarithm twins divide by a power of two with floor rounding, through an explicit `floor_div_pow2`, never a right shift of a negative int. Mode 2's place j + 1 − ndigits is computed in `int64_t`, because with ndigits near INT_MAX it falls below INT_MIN.
- **Compile-time checks** that `double` has 64 bits and `int` 32, as negative-size array typedefs (MSVC has no `_Static_assert` in CPython's build). The 32-bit `int` is what Spec.lean's clamp assumes (D-20).
- **The exact path's integers** are 81 limbs of 32 bits on the stack. 80 limbs hold the 2,560 bits that `exact_calls_fit` allows, and the 81st holds intermediates. 32-bit limbs keep every product and quotient in a `uint64_t` on every compiler. Division is plain long division, bit by bit; this path needs no speed. Every big-integer operation checks its capacity and returns −1 rather than overflow; the theorem says that never happens.
- **The fallback to Gay's code stays until PR 3.** The router calls Gay's code if the new code returns a negative value. The finished core never does: diffcheck counts a negative return as a mismatch, so the fallback hides nothing in testing. It costs one branch, and Gay's code is still in the file until PR 3 deletes it. PR 3 removes the fallback along with that code.
- **Lean against C: a subprocess, not linking.** `tests/lean_twin_check.c` includes `c/uscale.c` so it can reach the static functions, and writes `INPUT | answer` lines. `tools/LeanTwinDump.lean` reads the inputs under the Lean interpreter and writes its own answers. `make -C harness twins` compares the two outputs line by line. Linking compiled Lean into C would need Mathlib compiled to native code; the interpreter does about 120k cases in 26 s.
- **Mode 3 is not faster yet.** Mode 3 computes the decimal exponent j on every call, with an exact big-integer comparison of about 2,100 bits (`decimal_exponent`, covered by `decimal_exponent_eq`). So `.2f` and `round()` run at about Gay's speed. A cheaper exact j, for example `log10_pow2` with a one-step correction, would need its own Lean twin and proof. It is left for later.

### D-22 · 2026-11-27 · rnd₆₄ checked against Lean core's binary64 model

The review (D-20) noted that rnd₆₄ is a model this project wrote itself. Lean core v4.36.0 has its own: `Float` is a structure around `Float.Model`, and `Float.ofScientific`, `Float.ofBits`, `*` and `/` are ordinary definitions through it. `@[extern]` swaps in C at run time only, and no axiom ties `Float` to the model. CoreModel.lean proves that the two models agree:
- **Reading bits:** core's `unpack` gives Spec.lean's sign, `mant` and `expo` for every pattern (`unpack_eq_ourUnpacked`, `coreValue_unpack`).
- **Rounding:** `Float.Model.ofScientific d k` and the `Float.ofScientific` literal parser round d · 10^k exactly as `rnd64` does, infinity included (`model_ofScientific_eq_rnd64`, `float_ofScientific_eq_rnd64`). The same holds for core's division and multiplication (`roundsTo_div_num_den`, `model_mul_roundsTo`).
- **So** the shortest output reads back as the original bits through core's own parser too (`isShortest_model_ofScientific`).

These theorems are about core's logical definitions, not about the C behind `@[extern]`. CoreModel.lean uses `decide +kernel` once, on the 23-entry power-of-ten table of `Float.ofScientific`'s fast path, as D-14 allows. This was a stretch item in ROADMAP.md.

### D-23 · 2026-11-28 · Mode 3 without the decimal exponent

D-21 left mode 3 slower than Gay's code on some inputs: it computed j = ⌊log₁₀ |x|⌋ with a 2,100-bit comparison on every call, only to count the digits for FixedWidth. Mode 3 does not need j. Its place is fixed by the caller (k = −ndigits after the clamp), so one uscale call at p = ndigits gives the rounded value directly whenever the shift is in range. `dtoa_mode3_fast` (Mode3Fast.lean) has four cases, with (m, e) = unpack64 |x| and s = −(e + log2_pow10 p + 3):
1. **p < −309:** |x| < 10^309 rounds to 0. The result is empty.
2. **p ≤ 400, s > 63:** x · 10^p < 1/4. The result is empty.
3. **p ≤ 400, 1 ≤ s ≤ 63:** that is `shiftOk e p`, so uscale is exact (`uscale_correct_of_shiftOk`). d = round(⟨x · 10^p⟩) is x rounded at 10^k, with trailing zeros stripped. d = 0 is the empty result.
4. **Otherwise** (s ≤ 0, or p > 400): the exact path at k. Its result is never zero.

- **The statement is unchanged.** `dtoa_mode3_correct : DtoaMode3Correct dtoa` is now `dtoa_mode3_fast_correct`. `mode3_fast_exact_fits` gives the 2,560-bit bound for case 4. The first router, `dtoa_mode3`, stays in Router23.lean with its own proof; nothing calls it.
- **The exact path skips the long division when the denominator is 1** (`div_round_even_one`). After the place clamp that is k ≤ min(0, q) for x = mant · 2^q (`exact_den_eq_one`). At `.4f` it covers every normal x ≥ 2^48, which case 4 otherwise sends through bit-by-bit division.
- **Mode 2 keeps j** for n ≥ 19 only, as before. FixedWidth for n ≤ 18 never needed it.
- **What is still slow:** case 4 with a denominator other than 1, for example integers in [2^47, 2^48) at `.4f` and long fractional output, still uses bit-by-bit division. Word-sized division when both operands fit would cover it. Left for later.

### D-24 · 2026-11-28 · PR 1's file is cut from c/ by a script

PR 1 routes mode 0 only, so its `Python/uscale.c` should carry only mode 0's code. Keeping a second copy by hand would let the two drift apart. Instead `tools/pr1_core.py` cuts it from `c/uscale.c` on every run:
- it keeps sections 1 to 8 and drops the field readers and two helpers that only modes 2 and 3 call, then renumbers the sections;
- it rewords the eight comments that mention modes 2 and 3;
- it fails if any function it keeps is not byte-identical to the one in `c/uscale.c`, if the cut still names code it leaves out, or if a line exceeds 79 characters.

So the differential tests and the Lean twin check, which run `c/uscale.c`, cover every function in PR 1. `tools/pr1.sh` builds the patch against the pinned baseline from that cut, `tools/dtoa_router.patch` and a NEWS entry. `pr1.sh test` checks that the patch applies to a fresh checkout, builds it and runs its checks. The upstream file's comments name this repository by URL, because their file names (lean/…, docs/…) are relative to it.

### D-25 · 2026-11-28 · PR 3: other modes assert, then return NULL

PR 3's draft (`tools/dtoa_pr3.patch`, [PR3_DRAFT.md](PR3_DRAFT.md)) deletes Gay's digit generation and the fallback that D-21 kept. `_Py_dg_strtod` and the 19 functions it reaches stay byte-identical. That leaves the modes CPython never passes, 1 and 4 to 9. For a finite nonzero double in such a mode, `_Py_dg_dtoa` now fails `assert(0)` in a debug build and returns NULL in a release build, which its callers report as MemoryError. The special values keep their quick returns in every mode.
- **Why not `Py_UNREACHABLE`:** it is undefined behaviour in a release build.
- **Why not `Py_FatalError` or a Python exception:** the first kills the process over an argument to a private function with two callers. dtoa sets no exceptions, and both callers would overwrite one.
- **Why not keep or emulate Gay's modes:** about 550 lines that nothing calls, and only modes 6 and 7 map exactly onto the new core.

The cost is a misleading MemoryError in a release build if a future caller passes another mode; its debug-build tests would stop at the assertion. Upstream reviewers may prefer another choice, and it is one line to change.

### D-26 · 2026-11-28 · No mode 0 fallback in PR 1

D-17 kept a fallback to Gay's code for when the new core returns a negative value, "for development only, while the core is a stub", and D-21 kept it until PR 3. In mode 0 it is dead code, not only unreachable by proof: `uscale_dtoa_short` has no failure return at all. A CPython reviewer would ask why it is there. So PR 1 calls `uscale_dtoa_short` and returns its digits through `nrv_alloc`, with no check (`tools/dtoa_router.patch`).
- **Modes 2 and 3 keep their fallback in PR 2.** `uscale_dtoa_fixed` does have a failure return: other modes, a small buffer, and a capacity check that `exact_calls_fit` and `mode3_fast_exact_fits` prove never fails. Gay's code is still in the file until PR 3, which replaces that fallback with `assert(0)` and NULL (D-25).
- **One mode 0 block for all three PRs.** Its comment reads correctly in each, so PRs 2 and 3 do not touch it. The three patches were regenerated from the end states that were built and tested, with only that block changed, and then all three were tested again.

### D-27 · 2026-11-28 · A packed table of powers of ten

The full table was 801 entries of 16 bytes, 12,816 bytes: most of what the new code adds to the binary. The owner asked whether it could be smaller, and chose to pack it if that cost at most about 3% speed.
- **The form.** `c/uscale_pow10.h` holds 51 full entries (p = −400 + 16q), 5^r for r ≤ 27, and a 2-bit correction for each of the 801 entries, 32 to a 64-bit word: 1,248 bytes. `pow10_entry` (`c/uscale.c`) rebuilds Cox's {hi, lo}:
  - **0 ≤ p ≤ 27:** 5^p shifted left, with lo = 0. 10^p = 5^p · 2^p and 5^p < 2^63, so the entry is exact. These are the p of everyday numbers in modes 0 and 2, and of `'f'` and `round` with a small precision.
  - **Otherwise:** the full entry below p, times 5^r, is a 192-bit product of two 64 × 64 multiplies. It is shifted right by t = lp(p) − lp(p − r) − r, then the correction is added and one subtracted. The floor is always within one of the entry, so two bits suffice.
- **The proof.** The Lean twin `pow10_entry` (PackedTable.lean) is word by word. `pow10_entry_eq` proves that it returns {pmHi p, pmLo p} for every p ∈ [−400, 400]. That is a kernel check of all 801 entries, about 25 s, the method of `hiFits_all`. `packShift_range` proves every shift count is in [0, 63]. The read of a packed word is proved in general (`fixRead_eq`), so the kernel checks each entry with its own correction only. A first version that evaluated whole words ran out of memory. Every proof that uses pmHi and pmLo is unchanged. The export still writes the header from the Lean definitions, and rechecks every entry through the twin.
- **Speed** (`bench_format.py`, 8 alternating rounds, one pinned core, medians against the full table):
  - financial, scientific and integer values: −2% to +2.3% in every mode;
  - random bit patterns, whose p spreads over the whole range: `repr` +5.6%, `'g'` +2.3%, `'f'` +1.5%;
  - `json.dumps` of 200,000 floats: prices and sensor readings unchanged, random bit patterns +6%.
- **The 3% rule.** Everyday values pass it. Random bit patterns do not: `repr` is 5.6% slower, and its speedup over dtoa.c goes from 6.7× to about 6.3×. Kept anyway, because the size saving applies to every build, and a uniform spread of exponents is rare in real data. The owner can revert it in one commit.
- **Alternatives measured.**
  - *Without the 0 ≤ p ≤ 27 branch:* `repr` was 3% to 9% slower in every case.
  - *A step of 27, 30 full entries:* it needs a division by 27 before the loads and was no faster. Step 16 makes the index a shift.
  - *Trimming the range only* would save about 1.4 KB.

### D-28 · 2026-11-28 · M6: smaller and faster, in proven steps

The owner asked whether the code could be made more efficient still, for a stronger upstream pitch, a smaller binary, and to see how far it can go. They chose to tighten our own code in proven steps. They did not choose a separate CPython PR for `format_float_short`'s exponent `sprintf`, about 30 ns on every output with an exponent, nor a one-multiply algorithm, which would mean proving Short again. The pitch M6 aims at is "proven, faster, and no bigger than dtoa.c".
- **The rules.**
  - Each step is judged on `core_bench` (bench/core_bench.c, new): 4 classes × short, .17g, .4f and round 2, with the native multiply. `bench_format.py`'s noise is about the size of the effects.
  - The 3% is cumulative: at the end of M6, no row may be more than 3% slower than at its start.
  - A speed step must gain at least 3% on the row it targets.
  - A speed step may add at most about 200 bytes to PR 3's `dtoa.o` + `uscale.o`. The owner chose this small allowance over "size always wins" and "speed always wins".
  - A step that fails is reverted, and its numbers are recorded here.
- **The size target.** `size`'s text column, with CPython's release flags. Compiled alone with them, `c/uscale.c` gives exactly build/cpython-pr3's `uscale.o`, 12,409 bytes. After PR 3, `dtoa.o` is 17,119 bytes, so "no bigger than today's 26,983" means `uscale.o` ≤ 9,864.
- **A spike** (attributes added to a copy of `c/uscale.c`):
  - `noinline` on every `big_*` helper: 10,897 bytes;
  - GCC's `cold` on `exact_path` and `pow10_le`: 8,834. GCC then optimizes the exact path for size, and `exact_path` itself falls from 4,445 to 1,586 bytes.

  CPython's precedent is `_Py_HOT_FUNCTION` (Include/pyport.h), `__attribute__((hot))` behind `_Py__has_attribute`.
- **The start** (`build/m6/start2/`; a first run in `build/m6/start/` was taken while the machine ran at about half speed, and is not used). Comparisons alternate the two binaries, four runs each, and take each row's minimum. Two copies of the same binary then agree within 2% on every row.
  - `core_bench`: the core takes 16 to 40 ns per call, and about 200 ns for random bits at `.4f` and round 2, where the exact path runs.
  - Through `_Py_dg_dtoa`, the patched dtoa.c is 2.2 to 14.8 times faster than the baseline's. For example, random bits at mode 0 go from 695 to 47 ns. The router and the copy of the digits add about 7 ns to the core's time.
  - **A gap the earlier benchmarks missed.** A fifth row, `.25g` (mode 2 past FixedWidth's 18 digits), shows the patched code **slower than dtoa.c** on three classes:
    - random bits: 638 → 2,634 ns;
    - financial: 258 → 649 ns;
    - scientific: 239 → 628 ns;
    - integer: 186 → 69 ns, faster.

    It is D-23's leftover. The exact path divides bit by bit, over every bit of the numerator, although the quotient is only the result's 19 to 25 digits.

### D-29 · 2026-11-28 · The exact path stays inlined

M6's first size step, tried and dropped.
- **Measured** (sizes of `uscale.o`; the change on core_bench rows, against the start):

  | Variant | Bytes | Speed |
  |---|---|---|
  | as is | 12,409 | |
  | GCC's `cold` on `exact_path` and `pow10_le` | 8,834 | random bits `.4f` and round 2 +79%, integer `.4f` +45%, scientific `.4f` +22% |
  | `noinline` on every `big_*` helper | 10,781 to 10,897 | 3% to 12% slower on every row that reaches the exact path |
  | `cold` on `pow10_le` and `big_divmod` | 10,763 | random bits `.4f` +5% |
  | `cold` on `pow10_le` alone | 11,894 | integer `.25g` +15% |

- **Why.** The exact path is fast because GCC inlines its small helpers into the loops that call them. The bytes and the speed are the same thing there.
- **Not kept.** Each variant fails D-28's 3% rule, so `c/uscale.c` is unchanged.
- **Measured again in [D-35](#d-35--2026-11-28--the-ab-was-biased-against-b)**, after a bias in the A/B was found: the `cold` exact path still fails by far, and `cold` on `big_divmod` alone is kept ([D-36](#d-36--2026-11-28--big_divmod-is-cold)).
- **For the owner.** The `cold` variant alone would meet the size target with 1 KB to spare: after PR 3, 17,119 + 8,834 is 1,030 bytes less than today's `dtoa.o`. Its long fixed outputs, 22% to 79% slower in the core, would still be faster than dtoa.c through `_Py_dg_dtoa`: about 5 times on random bits at `.4f` (1,892 against about 377 ns), and 2 times on integers (187 against about 92 ns). Under D-28 it is not kept; the owner can choose otherwise.
### D-30 · 2026-11-28 · The exact path divides a limb at a time

D-28 found the patched code slower than dtoa.c at `.25g` on three classes. The cause was D-23's leftover: `big_divmod` divided bit by bit, over every bit of the numerator, up to about 2,000, although the quotient has only 19 to 25 digits.
- **The change** (C only; `c/uscale.c`):
  - `big_divmod` is Knuth's Algorithm D (TAOCP vol. 2, 4.3.1) on the same 32-bit limbs. It finds one quotient limb per step. A one-limb denominator goes through the same loop, with the second limb taken as 0.
  - `pow10_le` multiplies only the side whose power of ten is not 10^0, before the shifts. The products are the twin's. GCC inlines its one call of `big_mul_pow`, instead of two.
  - `big_divmod` returns −1 for a zero denominator, which no caller passes, like the capacity checks of the other `big_*` helpers (D-21).
    - CPython's build (`-O3 -Wall`) warned that `r` "may be used uninitialized". The precondition n ≥ 1 was only an `assert`, so it vanished under NDEBUG.
    - The project's strict check compiles at `-O2`, where GCC does not warn. `tools/cpython_uscale.sh` caught it, since it stops on any warning in the uscale files.
    - The check makes n ≥ 1 visible to GCC. It also lets GCC drop guards it had added around the loops: `exact_path` shrank by 449 bytes.
    - The strict check now also runs at `-O3 -DNDEBUG`, by hand and in `tools/pr1.sh`.

  The `big_*` helpers have no Lean twin, so no statement or proof changes. `pow10_le` keeps its twin and theorem, with a "Differs in form" note.
- **Size.** `uscale.o` goes from 12,409 to 11,953 bytes, 456 fewer. After PR 3, `dtoa.o` + `uscale.o` is 29,072 bytes: 2,089 over today's `dtoa.o`, against 2,545 before.
- **Tried first** (`uscale.o` bytes; the core's `.25g` on random bits, financial and scientific values, against the start, one layout):

  | Variant | Bytes | `.25g` |
  |---|---|---|
  | the bit loop over the quotient's bits only | 13,305 | −49%, −11%, −18%; random bits still 2.2 times dtoa.c's time |
  | the same, plus a shift when the denominator is a power of two | 14,521 | −71%, −87%, −74% |
  | Algorithm D, first version | 13,561 | −87%, −86%, −81% |
  | Algorithm D, compact | 12,401 | −87%, −84%, −80% |
  | **the compact version with the zero check** (kept) | **11,953** | **−86%, −83%, −78%** |

  The compact version drops three things:
  - the one-limb special case;
  - two whole-struct copies (81 limbs each), replaced by a shift of the limbs in use;
  - a vectorized D8 loop, now a sequential one.

  Two ideas made things worse and were dropped:
  - `big_mul_pow` out of line saved another 104 bytes, but cost integer `.25g` 12% more instructions;
  - a constant chunk bound in `big_mul_pow`, (2^32 − 1) / 10 for every base, cost `pow10_le` 79 instructions per call.
- **Measuring.** Builds differ by up to 10% on a row whose machine code is the same, because GCC places and pads it differently. For example, `_Py_uscale_dtoa_short` here differs from the start's only by one block of alignment padding, yet the `short` rows moved 2% to 5% in a single A/B. So this step is judged two ways, and the later M6 steps will be too:
  - `bench/core_layouts.sh` repeats `bench/core_ab.py`'s A/B (4 alternating runs) under four code layouts and takes each row's median;
  - `core_bench --row` gives each row's instruction count under cachegrind (docs/TESTING.md).
- **Speed, core alone** (start against kept):

  | Row | ns, 64-byte layout | Median change, 4 layouts | Instructions per call |
  |---|---|---|---|
  | random bits `.25g` | 2,547 → 349 | −86.7% | 56,021 → 6,127 |
  | financial `.25g` | 652 → 110 | −83.3% | 7,536 → 1,653 |
  | scientific `.25g` | 580 → 126 | −79.8% | 7,959 → 1,753 |
  | integer `.4f` | 56.5 → 54.0 | −8.0% | 822 → 773 |
  | scientific `.4f` | 39.7 → 41.6 | −4.5% | 463 → 453 |
  | integer `.25g` | 60.0 → 59.4 | +1.4% | 986 → 976 |
  | random bits `.4f` | 198 → 204 | +0.4% | 2,665 → 2,664 |
  | random bits round 2 | 196 → 200 | +2.7% | 2,660 → 2,662 |
  | the 12 other rows | | −2.0% to +2.7% | the same, or +4 (padding) on the `short` rows |

  No row is more than 3% slower by median, and none runs more instructions apart from the padding.
- **Through `_Py_dg_dtoa`**, against the baseline's dtoa.c (`core_bench_dtoa` and `core_bench_dtoa_patched`, 4 alternating runs). The patched code is now faster on every row. At `.25g`, where it was 4 times slower:

  | Class | dtoa.c | Patched | Speedup |
  |---|---|---|---|
  | random bits | 669 ns | 351 ns | 1.9× |
  | financial | 270 ns | 118 ns | 2.3× |
  | scientific | 249 ns | 131 ns | 1.9× |
  | integer | 193 ns | 66 ns | 2.9× |

  The other 16 rows are 2.3 to 16 times faster, for example random bits at mode 0, 748 → 46 ns.
- **Testing.** Random inputs almost never take Algorithm D's add-back step, D6: about 2 in 2^32 quotient limbs do. So `tests/big_test.c` (`make -C harness big-test`) compares `big_divmod` with binary long division, the method it replaced, on three sets:
  - a family built to take D6 (11,352 cases);
  - structured limbs (200,000);
  - the exact path's own shapes (200,000).

  It was checked against two mutated copies of the C:
  - with D6 removed, 42,457 cases differ;
  - with D3's two-limb test removed, 13,051 differ.

  The rest of the verification list, rerun by Claude:
  - diffcheck with the hard cases: "OK, all 41753762 calls matched", both multiplies;
  - `diff_big`: 10^8 + 10^7 subnormals, seeds 5000..5011, 549,754,695 calls matched with each multiply;
  - `lean_twin_check --gen`: all three runs match `tests/gen_reference.sha256`. The twin check itself ran on the clean Lean tree: "OK, the C and the Lean twins agree on every case";
  - `cross_check`: 48 of 48 runs identical;
  - `sanitize_check`: OK, with diffcheck "OK, all 47751282 calls matched" under UBSan and under ASan + UBSan;
  - CPython, modes 0, 2 and 3: "463 tests OK ... run=52,811 ... Result: SUCCESS", `make smelly` OK;
  - `pr1.sh test`: SUCCESS, 480,074 lines identical;
  - `pr2.sh test`: equals the tested tree, now 883 added lines;
  - PR 3: the full suite SUCCESS; 480,074 format lines and 600,079 strtod strings identical, seed 99.

### D-31 · 2026-11-28 · The table covers [−308, 341]

The packed table had 801 entries, p ∈ [−400, 400], the range of Cox's Theorem 1 as proved (`uscale_correct`). The C reads only p ∈ [−308, 341]. Checked exactly over every e (a Python script, then the kernel checks below):
- Short uses p ∈ [−292, 324], with s in [5, 58];
- FixedWidth uses p ∈ [−307, 341], with s in [1, 60];
- mode 3's fast path can only run for p ∈ [−308, 341]. For p in [342, 400], s ≤ −2 for every e, so those inputs already took the exact path. At p = −309, s = 1024 − e ≥ 64, since e ≤ 960.

So the table now holds those 650 entries: 41 bases at p = −308 + 16q and 21 correction words, 1,048 bytes against 1,248.
- **Statements changed** (none in Spec.lean; the Spec-level theorems and `uscale_correct` are unchanged):
  - `shiftOk e p` requires −308 ≤ p ≤ 341 instead of |p| ≤ 400. So `uscale_correct_of_shiftOk` covers that range, and `fixed_shiftOk` and `short_shiftOk_*` now conclude the stronger `shiftOk` from the same kernel checks.
  - `pow10_entry_eq`, `packShift_range`, `entryOk_of_range`: −308 ≤ p ≤ 341 instead of |p| ≤ 400. `entriesOk_all` checks 650 entries from −308 instead of 801 from −400.
  - `dtoa_mode3_fast` splits at p ≤ 341 instead of 400, and `roundAt_pos_of_gt` takes 341 < p, a stronger statement (2^1074 ≤ 10^342). The fast branch now also rules out p = −309, through `unpack64_exp_range`, which moved from TwinsProof.lean to Mode3Fast.lean.
- **The C**: the header regenerated by `tools/export_pow10.sh`; `dtoa_mode3` tests `p <= 341`, as its twin does; the comments that cited |p| ≤ 400. Outputs are the same either way.
- **Tests**: `lean_twin_check`'s mode 3 edges move from 400/401 to 341/342, and its P cases cover the 650 entries.
  - The P cases draw one random e per entry. With 151 fewer draws, every later case gets different inputs, so the three `--gen` runs are a different set, each 151 lines shorter.
  - `tests/gen_reference.sha256` (platforms.yml) is therefore regenerated by its own recipe. The old hashes were not wrong; they hashed the old set. The C answers on the old set were checked against them before the change: all three matched.
  - The C agrees with the Lean twins on all three runs: 128,735, 470,735 and 4,574,735 cases, with 0 mismatches.
- **An independent check**: the 650 entries rebuilt in Python from the header's arrays, as the C does, against exact integers: 0 bad.
- The Lean side was done by a subagent and reviewed by Claude: the diff, `lake build`, `check.sh`, the twin check on all 650 entries, and diffcheck.
- **Size**: `uscale.o` goes from 11,953 to 11,761 bytes, 192 fewer; its `.rodata` is 1,072. After PR 3, `dtoa.o` + `uscale.o` is 28,880 bytes, 1,897 over today's `dtoa.o`. The table step changes no instruction count in core_bench: the code is the same, only the offsets move.
- **Verification**, rerun by Claude on the C with the new header:
  - `lean_twin_check`: OK on all three runs, above;
  - diffcheck with the hard cases: "OK, all 41753762 calls matched", both multiplies;
  - `diff_big`: 10^8 + 10^7 subnormals, seeds 6000..6011, 549,755,705 calls matched with each multiply, all 24 shards OK;
  - `cross_check`: 48 of 48 runs identical;
  - `sanitize_check`: OK;
  - CPython, modes 0, 2 and 3: "463 tests OK ... Result: SUCCESS";
  - `pr1.sh test`: SUCCESS, 480,074 lines identical. The patch is 834 added lines, from 845;
  - `pr2.sh test`: equals the tested tree;
  - PR 3: the full suite SUCCESS; 480,074 format lines and 600,079 strtod strings identical.

### D-32 · 2026-11-28 · digit_string writes two digits per step

`digit_string` writes the digits of every result the fast paths make: mode 0, and modes 2 and 3 whenever uscale gives the answer. It peeled one digit per division by 10 into a 20-byte array, then copied them to the buffer, reversed. Each division waited for the one before.
- **The change** (C, `c/uscale.c`; PR 1 code):
  - It writes two digits per division by 100, from the end of the same 20-byte array. The tens digit is (r · 103) >> 10, for r < 100. Then come the last one or two digits.
  - The copy to the buffer is now in order.
  - There is no table of digit pairs (D-28), and no new data.
- **The first form was slower, and why.**
  - The first form counted the digits before writing, so that it could write straight into the buffer from its end. The count was t = (bit length · 1233) >> 12, plus one comparison with 10^t = 5^t · 2^t from the table.
  - It ran fewer instructions on every row (−1% to −35%), but it took more time on most rows: financial round 2 +32%, financial `.4f` +21%, scientific +7% to +12%, by median over four layouts.
  - Tested one change at a time, each by an A/B on one layout:
    - **Not inlining:** forcing it inline left financial round 2 at +22%.
    - **Branches waiting on the divisions:** driving the loop and the tail from the count left it at +28%.
    - **`bit_length64`:** with `__builtin_clzll` in its place (a test only), no row was slower than before, and financial round 2 was −11%. This was the cause.
  - `bit_length64` is a binary search whose branches mispredict when the magnitude varies, as it does for financial and scientific values. In its other caller, `unpack64`, the bit length is almost always 53, so the branches predict well.
  - A branchless portable bit length helped, but six dependent shift steps still left financial round 2 at +10% as a local helper. Made `bit_length64` itself, it slowed `unpack64`'s rows by up to 9%.
  - So the kept form does not count at all: the length is the number of characters written. It is portable, with no intrinsic and no platform code.
  - Two more variants were measured and dropped:
    - forcing the kept form inline changed nothing beyond layout noise, for 489 more bytes;
    - a branchless tail cost the rows whose tail branch predicts well, integer `.4f` +6%.
- **Lean** (new: `lean/Uscale/Digits.lean`):
  - `Uscale.digit_string` is the word-for-word twin: the pair loop, `digit_string_loop`, and the tail, `digit_string_tail`, as the list of characters from p to the end of the array.
  - `digit_string_eq`: it returns (digitString d, ndigits d), the specification's own definitions, for every d.
  - `digit_string_length_le`: for d < 2^64 at most 20 characters are written, the size of the array.
  - The helpers:
    - `pair_tens_eq`, (r · 103) / 1024 = r / 10 for r < 100, by `decide`;
    - `digit_string_loop_eq`, the pair loop for every d, by strong induction with `Nat.digits` lemmas.
  - 15 `example`s evaluate the twin by `decide +kernel` at 0, 1, 9, 10, 99, 100, 10^8 − 1, 10^8, 10^8 + 1, 10^16 − 1, 10^16 + 1, 10^17 − 1, 10^18 and 2^64 − 1.
  - No statement in Spec.lean changes. The callers' twins still use `digitString`: `dtoa_digits` (Router23.lean), which mode 3's twin also goes through, and `big_digit_string`'s, which is `digitString` itself. `digit_string_eq` is the bridge, as `pow10_entry_eq` is for the table.
  - Authorship: a subagent wrote the first form's twin and its proof. Claude reviewed it against the C, kept the pair loop's proof, and rewrote the rest for the kept form.
- **Tests**: `lean_twin_check` has a new kind, `G`. It runs `digit_string` on:
  - every d ≤ 1000;
  - 10^k − 1, 10^k and 10^k + 1 for k = 4 to 19, where the length changes;
  - 2^k − 1 and 2^k for k = 1 to 63, where the first form's count changed;
  - 2^64 − 2 and 2^64 − 1;
  - count / 50 random values of every bit length.

  The buffer is filled with `#` first, so a write before the digits or past the NUL shows. The `G` cases come after all the others, which stay byte for byte the same. The three `--gen` runs gain 3,177, 9,177 and 81,177 lines, and the lines before them are D-31's, byte for byte. So `tests/gen_reference.sha256` is regenerated.
- **Size**: `uscale.o` goes from 11,761 to 11,223 bytes, 538 fewer. The old `digit_string` was inlined into its three callers; the new one is a single 317-byte copy. After PR 3, `dtoa.o` + `uscale.o` is 28,342 bytes, 1,359 over today's `dtoa.o`.
- **Speed**, core alone, by median over four layouts (`bench/core_layouts.sh`), and instructions per call:

  | Row | Against D-31 | Against the M6 start | Instructions, D-31 → D-32 |
  |---|---|---|---|
  | random bits `short` | −15.9% | −16.5% | 646 → 440 |
  | random bits `.17g` | −14.5% | −14.7% | 737 → 538 |
  | financial `short` | −9.1% | −8.1% | 420 → 338 |
  | financial `.17g` | −17.7% | −20.5% | 640 → 464 |
  | financial round 2 | −7.2% | −6.0% | 359 → 290 |
  | integer `short` | −14.8% | −21.1% | 580 → 385 |
  | integer round 2 | −17.4% | −20.6% | 624 → 420 |
  | scientific `short` | +4.0% | +2.7% | 353 → 334 |
  | scientific `.4f` | +2.5% | −4.7% | 453 → 427 |
  | random bits `.4f` | +0.7% | +2.6% | 2,664 → 2,652 |

  Every row runs fewer instructions. No row is more than 3% slower than at the M6 start, the rule of D-28. The worst are scientific `short` (+2.7%) and random bits `.4f` (+2.6%). The `.25g` rows are −80% to −87% against the start (D-30).
- **Verification**:
  - `check.sh`: "ok: 66 theorems, axioms within propext, Classical.choice, Quot.sound";
  - `lean_twin_check`: OK on the three runs, 131,912, 479,912 and 4,655,912 cases;
  - diffcheck with the hard cases: "OK, all 41753762 calls matched", both multiplies;
  - `diff_big`: seeds 7000..7011, 549,754,350 calls matched with each multiply, all 24 shards OK;
  - `cross_check`: 48 of 48 runs identical;
  - CPython, modes 0, 2 and 3: "463 tests OK ... Result: SUCCESS";
  - PR 3: the full suite SUCCESS; 480,074 format lines and 600,079 strtod strings identical;
  - `pr1.sh test`: SUCCESS, 480,074 lines identical; the patch is 853 added lines, from 834. The first run stopped because the C comment cited D-32, and the PR 1 cut forbids references into this repository; the reference was dropped, a comment-only change with the same machine code;
  - `pr2.sh test`: equals the tested tree, after `build/cpython-uscale` was rebuilt with that comment (its full suite again: "463 tests OK ... Result: SUCCESS");
  - `sanitize_check`: OK, after one fix to the new test code. The first run failed: under ASan and UBSan the `--gen` output differed from the plain build's, with no sanitizer report. The `G` loop drew `rnd(&r) >> rng_range(&r, 0, 63)`, two generator calls in one expression, whose order C leaves unspecified, the mistake docs/TESTING.md already records. The sanitized build at `-O1` took the other order. The calls are now two statements. The plain gcc output, and so the regenerated hashes, are unchanged, and the sanitized output now matches it on all four runs.

### D-33 · 2026-11-28 · Mode 0 writes its digits in place

The mode 0 router wrote the digits into an 18-byte buffer on the stack, then `nrv_alloc` allocated the result and copied them, one byte per step, until the NUL.
- **The change** (`tools/dtoa_router.patch`, PR 1 code; the two later patches move with it):
  - Mode 0 allocates the result first, with `rv_alloc(USCALE_SHORT_BUFSIZE - 1)`, and has `uscale_dtoa_short` write the digits straight into it. It sets `*rve` to the NUL, as `nrv_alloc` did, and returns NULL if the allocation fails, as `nrv_alloc` did.
  - `rv_alloc(i)` has room for i + 1 bytes, so this gives the 18 bytes uscale.h asks for.
  - It takes the same `Balloc(0)` block as `nrv_alloc`'s `rv_alloc(n)` for n from 1 to 17. `struct Bigint` is 32 bytes on 64-bit builds and 24 on 32-bit ones, so every i up to 27, or up to 19, gives k = 0. So the allocation is the same, and only the copy goes.
  - Mode 0 only, as D-28 planned. Modes 2 and 3 would need `USCALE_FIXED_BUFSIZE` up front, `Balloc(8)`, which is past `Bigint_Kmax` = 7: a `PyMem_Malloc` and a free on every call.
- **No Lean**: allocation is outside the model (Spec.lean's header, D-20). The core's contract is unchanged.
- **The patches** were regenerated from their end states, as D-26 did: the three trees with only the mode 0 block changed. `dtoa_router_modes23.patch` and `dtoa_pr3.patch` change only in their context lines and line numbers. The router adds 15 lines to `dtoa.c`, against 9.
- **Speed**, through `_Py_dg_dtoa` (`core_bench_dtoa_patched`, before and after, 6 alternating runs):
  - Instructions per call, under cachegrind:

    | Row | Before | After | Change |
    |---|---|---|---|
    | random bits `short` | 661 | 557 | −15.7% |
    | financial `short` | 506 | 452 | −10.7% |
    | scientific `short` | 475 | 451 | −5.1% |
    | integer `short` | 601 | 501 | −16.7% |
    | random bits `.4f` | 3,245 | 3,246 | +0.0% |
    | financial round 2 | 467 | 472 | +1.1% |

  - Time: the `short` rows were 11% to 24% faster: random bits −18.7%, financial −15.6%, scientific −10.9%, integer −24.4%. But the rows whose code did not change were 2% to 9% faster too, with the same instruction counts. Only `dtoa.o` differs between the two libraries, so that is layout. Net of it, the `short` rows gain about 5% to 18%, as the instruction counts say.
- **Size**: PR 3's `dtoa.o` goes from 17,119 to 17,063 bytes. After PR 3, `dtoa.o` + `uscale.o` is 28,286 bytes, 1,303 over today's `dtoa.o`.
- **Verification**:
  - CPython, modes 0, 2 and 3: "463 tests OK ... Result: SUCCESS"; `make smelly` OK; 480,074 format lines identical to the baseline's;
  - `pr1.sh test`: SUCCESS, 480,074 lines identical; the patch is 859 added lines;
  - `pr2.sh test`: equals the tested tree;
  - PR 3: the full suite SUCCESS (one more test skipped than in D-32's run, 2,889, none failed); 480,074 format lines and 600,079 strtod strings identical.
  - The C core did not change, so the twin check, diffcheck and the cross and sanitizer runs of D-32 still apply.

### D-34 · 2026-11-28 · `pow10_entry` and `trim_zeros`: tried, none kept

D-28 planned two timeboxed speed steps. Each variant was checked against dtoa.c with diffcheck, then timed by median over four layouts (`bench/core_layouts.sh`) against the current code. None gained 3% on its target row without costing more elsewhere, so the C stays as it is, and there is no new Lean.
- **`pow10_entry`**, target random bits `short`:
  - **A branchless select** between the small powers and the rebuilt entry, which then always does both multiplies: every `short` row slower, random bits +14.4%, financial +33.3% (one layout; not worth four).
  - **The table loads first**, before the shift count: 72 bytes smaller, but random bits `short` +4.0%, and every random bits row +1.9% to +4.5%.
  - D-27 had already ruled out dropping the small-power branch, at 3% to 9% slower.
- **`trim_zeros`**, targets financial and integer `short`:
  - gcc already compiles `x % 10^n == 0` to the multiply-by-inverse-and-rotate test the plan proposed: the current object has 7 `ror`s. So the only saving left is the quotient, which the test's rotated product already holds, in place of a second multiply.
  - **That form** (`rotr(x · 5^−n mod 2^64, n) ≤ ⌊(2^64 − 1)/10^n⌋`, checked in Python on 200,000 values for each n): financial and scientific `short` run 7.5% and 7.8% fewer instructions, integer `short` 0.4%. In time, financial `short` −4.2%, but integer `short` +0.1%, and the mode 2 and 3 rows +2% to +6% with exactly the same instruction counts. gcc now splits `trim_zeros` and calls its tail out of line, which moves the code around the other paths. 164 bytes more.
  - **The same, with the first test left as `x % 10`**: inlined whole again, but 280 bytes more, past D-28's allowance, and slower nearly everywhere: financial `short` −2.1%, every other row +0.6% to +5.4%.
- Time spent: well inside the two hours for each.
- **Measured again in [D-35](#d-35--2026-11-28--the-ab-was-biased-against-b).** These A/Bs leaned 2% to 7% against the candidate. With the fix, the loads-first `pow10_entry` is neutral and stays out, and the `trim_zeros` inverse gains 5% to 6% on financial and scientific `short` and is kept ([D-37](#d-37--2026-11-28--trim_zeros-tests-divisibility-by-an-inverse)).

### D-35 · 2026-11-28 · The A/B was biased against B

At the end of M6, `bench/core_ab.py` put two rows over D-28's cumulative 3%: random bits `.4f` and round 2, +4.0% and +4.2% against the start by median over four layouts. Their instruction counts were 0.5% lower than at the start. Repeated, the same comparison gave +2.8% and +4.9%, and +2.4% and +4.6%. Then each step's A/B was chained: start → D-30 +5.2%, → D-31 +6.2%, D-31 → D-32 +6.7%, which cannot all hold with start → now at +4%. So the measure itself was checked.
- **The finding.** Two copies of one binary, as A and B, read B +3.6% to +6.9% slower on the random bits rows.
- **The cause.** The development machine's clock is not steady. `auto-cpufreq` turns turbo on and off (`intel_pstate/no_turbo` read 1, with the clock capped at 2.3 GHz), and printing every run showed it: three rounds at half speed (392 ns), then a switch to full speed, then a decay from run to run (196, 208, 205, 211 ns). `core_ab.py` ran A before B in every round and compared each binary's minimum, so A took the first fast run after each switch, and B never did.
- **The fix** (`bench/core_ab.py`; `core_layouts.sh` calls it, so it is fixed too):
  - one run of each binary first, discarded;
  - the order alternates, AB in even rounds and BA in odd ones;
  - each row's change is the median, over the rounds, of B's time over A's in the same round. A round that straddles a change of clock is an outlier, and the median ignores it.

  Two copies of one binary now read within 2% on every row: −1.8% to +0.5%, and −0.8% to +0.5%, in two runs. The output format is unchanged. The `A ns` and `B ns` columns are still each binary's fastest run, for scale.
- **The end of M6, measured again:**
  - core alone, by median over four layouts, two runs: random bits `.4f` −0.4% and −0.4%, round 2 −0.1% and +0.2%;
  - through `_Py_dg_dtoa`: −1.6% and −1.0%, with the order swapped −1.3% and +0.2%.

  No row is slower than at the start, and the four layouts now agree within about 2.5 points on every row. So most of what D-30 put down to code layout, "up to 10%" on unchanged code, was this bias. TESTING.md and `core_layouts.sh` are corrected.
- **What it changes.** Every M6 A/B leaned 2% to 7% against the candidate. Results far beyond that stand: D-29's `cold` on the whole exact path (+22% to +79%), D-32's variants (10 to 30 points apart), D-34's branchless `pow10_entry` (+14% to +33%), and every gain that was kept. The near misses were measured again:
  - D-29's `cold` on `pow10_le` and `big_divmod`, dropped at random bits `.4f` +5%: on today's code +1.2%, but integer `.25g` +9.8%, over the margin. `cold` on `big_divmod` alone costs nothing measurable and is kept (D-36).
  - D-34's `trim_zeros` with the inverse: financial `short` −5.9%, scientific `short` −5.0%, no row slower than +1.1%. Kept (D-37).
  - D-34's `pow10_entry` with its loads first: no row moves more than 1.5%, against "+4.0%" before. Not kept: its 72 bytes come from how gcc happens to schedule one order of the same statements, in PR 1 code, for no gain in clarity.
- **For the owner.** CPython's own advice for benchmarks applies to ours: a fixed clock (`pyperf system tune`, or turbo off) would remove the cause rather than work around it. That changes the machine's settings, so Claude did not do it.

### D-36 · 2026-11-28 · `big_divmod` is cold

D-29 found the exact path's size and speed to be the same thing: GCC inlines its small helpers into the loops that call them. With the A/B fixed (D-35), its variants were measured again on today's code, one size step each:

| `cold` on | `uscale.o` bytes | Worst rows, by median over four layouts, against today's code |
|---|---|---|
| nothing (today) | 11,223 | |
| `exact_path` | 9,320 | random bits `.4f` +72.5%, round 2 +68.2%, `.25g` +17% to +21% |
| `exact_path`, `pow10_le` | 8,552 | random bits `.4f` +73.7%, `.25g` up to +49.7% |
| `pow10_le`, `big_divmod`, `big_digit_string` | 9,931 | random bits `.4f` +71.9% |
| `pow10_le`, `big_divmod` | 10,324 | integer `.25g` +9.8%, scientific `.25g` +6.3% |
| `big_divmod`, `div_round_even` | 10,572 | random bits `.4f` +2.0%, round 2 +1.9% |
| **`big_divmod`** | **10,666** | **none beyond ±2.1%** |

- **Kept: `big_divmod` cold**, 557 bytes less. It has one caller, `div_round_even`, which calls it only when the denominator is not 1. Every row is within ±2.1% of today's code, the size of the layout noise, and so within 3% of the M6 start.
- `big_digit_string` must stay hot: it writes the digits of every large integer, and `cold` on it costs random bits `.4f` 72%. `pow10_le` must stay hot for integer `.25g`, as D-29 found.
- `big_divmod` and `div_round_even` together save 94 more bytes, but spend about two of the three points of margin on the random bits rows. Not taken.
- **The macro** (`USCALE_COLD`, at the top of section 10, so the PR 1 cut does not carry it): `__attribute__((cold))` where `__has_attribute(cold)` holds, empty elsewhere, as on MSVC. The test needs two `#if`s, since a compiler without `__has_attribute` would reject it in a `#if`. The empty branch was checked by preprocessing the block with `__has_attribute` renamed; MSVC itself runs in CI (`platforms.yml`) once the branch is pushed. CPython's model is `_Py_HOT_FUNCTION` (Include/pyport.h), placed the same way, after the return type.
- GCC places the cold copy in `.text.unlikely`, as part of `exact_path.cold`.
- **Instructions.** The size-optimized division runs more of them where it is called: random bits `.4f` and round 2 +1.1%, the `.25g` rows +3.9% to +5.5% (cachegrind, measured with D-37). Their times did not move beyond ±2%.
- **No Lean**: an attribute changes no value. `big_divmod`'s comment says why it is cold.
- **The size goal.** After PR 3, `dtoa.o` + `uscale.o` is 17,063 + 10,666 = 27,729 bytes, 746 over today's `dtoa.o`. Meeting it would take `cold` on `exact_path` or `big_digit_string`, which the random bits rows cannot afford.
- **Verification**:
  - strict warnings (`-Wall -Wextra -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Werror`) at `-O2`, `-O3 -DNDEBUG` and with the portable multiply: clean;
  - `lean_twin_check`: OK on 131,912 cases; no Lean changed;
  - `big_test`: OK, 11,352 A, 200,000 S and 200,000 E cases;
  - diffcheck with the hard cases: "OK, all 41753762 calls matched", both multiplies;
  - `diff_big`: seeds 8000..8011, 549,753,945 calls matched with each multiply, all 24 shards OK;
  - `cross_check`: 48 of 48 runs identical; `sanitize_check`: OK;
  - CPython, modes 0, 2 and 3: "463 tests OK ... Result: SUCCESS";
  - `pr1.sh test`: SUCCESS, 480,074 lines identical; the PR 1 cut is unchanged, since section 10 is not in it;
  - `pr2.sh test`: equals the tested tree;
  - PR 3: the full suite SUCCESS; 480,074 format lines and 600,079 strtod strings identical; its `uscale.o` is 10,666 bytes.

### D-37 · 2026-11-28 · `trim_zeros` tests divisibility by an inverse

D-34 dropped this step on the biased A/B; measured again with the fix (D-35), it gains on the everyday rows it targets.
- **The change** (C, `c/uscale.c`; PR 1 code):
  - `trim_step` multiplies d by 5^−n mod 2^64, rotates the product right by n, and compares it with (2^64 − 1)/10^n. When 10^n divides d, the rotated product is d / 10^n, and it becomes the new d. `trim_zeros`'s first cut is the same test for n = 1.
  - GCC already compiles `d % 10^n == 0` to this test, so the change saves the quotient's separate multiply and shift, on the chain of four dependent steps.
  - Two tables of nine words, `uscale_inv5` and `uscale_div10`, for n = 1, 2, 4 and 8. With the calls inlined, GCC folds them into the code, so no table is emitted.
- **Lean** (new: `lean/Uscale/TrimWord.lean`):
  - `trim_step_word` and `trim_zeros_word` are the word-for-word twins, with `rotr64` the C's `m >> n | m << (64 - n)`.
  - `trim_test_of_inv`: for any 1 ≤ n ≤ 63 and any inverse of 5^n mod 2^64, the test holds exactly when 10^n divides x < 2^64, and the rotated product is then x / 10^n. It is a general proof, not a check of values. `trim_test` applies it to the four table entries, which `decide +kernel` checks.
  - `trim_step_word_eq`, `trim_zeros_word_eq`: for inputs below 2^64 the twins equal `trim_step` and `trim_zeros`. So `trim_step_spec`, `trim_zeros_spec` and `trim_zeros_twice` hold for the C, and no other proof changes. No statement in Spec.lean changes.
  - 13 `example`s by `decide +kernel`, among them 2^64 − 6, whose quotient by 10 is the bound itself.
  - Authorship: a subagent wrote the file to Claude's brief. Claude checked the definitions against the C, and the two constant tables against the C's byte for byte, and reran `check.sh`.
- **Tests**: `lean_twin_check` has a new kind, `Z`, for `trim_step` against `trim_step_word`, at n = 1, 2, 4 and 8, on:
  - the largest multiple of 10^n below 2^64, whose quotient is the bound, and its neighbours;
  - multiples of 5^n that 2^n does not divide, and the reverse;
  - powers near the top, 2^63 and 5^27, and fixed small values;
  - count / 200 random values, and as many random multiples of 10^n, 5^n and 2^n each.

  The `T` kind now calls the word twin too. The `Z` cases come after all the others, which stay byte for byte the same, and `tests/gen_reference.sha256` is regenerated.
- **Size**: 164 bytes more, inside D-28's allowance: `uscale.o` 10,666 → 10,830. After PR 3, `dtoa.o` + `uscale.o` is 27,893 bytes, 910 over today's `dtoa.o`.
- **Speed**, core alone, against D-36 (median over four layouts, with D-35's A/B), and instructions per call:

  | Row | Time | Instructions |
  |---|---|---|
  | financial `short` | −6.1% | 338 → 312 |
  | scientific `short` | −4.7% | 334 → 308 |
  | integer `.17g` | −2.8% | 514 → 495 |
  | scientific `.17g` | −2.8% | 476 → 464 |
  | financial `.17g` | −1.7% | 464 → 458 |
  | integer `short` | −0.3% | 385 → 383 |

  No row is slower than +0.4%. Integer `short`, a target in D-28's plan, gains nothing: few random integers end in a zero, so `trim_zeros` rarely gets past its first test. Financial `short`, the other target, gains 6.1%, past D-28's 3%.
- **The PR 1 cut.** `pow10_u64` now serves only FixedWidth, so `tools/pr1_core.py` leaves it out of PR 1 with the other helpers of modes 2 and 3, and rewords the new comment on `trim_zeros`.
- **Verification**:
  - `check.sh`: "ok: 70 theorems, axioms within propext, Classical.choice, Quot.sound"; all checks passed;
  - first, the committed test cases on the new C: all three `--gen` runs reproduce the committed hashes in `tests/gen_reference.sha256`, so the C's answers did not change. Then the new runs begin with the old ones byte for byte and add 8,136, 32,136 and 320,136 `Z` lines;
  - `lean_twin_check`: OK on 140,048, 512,048 and 4,976,048 cases; in the largest, 320,136 `Z` and 80,000 `T` cases with no mismatch. The chain's first try failed before comparing anything: `tools/LeanTwinDump.lean` did not import the new file. Fixed by the import;
  - strict warnings at `-O2`, `-O3 -DNDEBUG` and with the portable multiply, for `c/uscale.c` and the PR 1 cut: clean;
  - diffcheck with the hard cases: "OK, all 41753762 calls matched", both multiplies; `big_test` OK;
  - `diff_big` at 10^9, seeds 4000..4011: 5,497,555,700 calls matched with each multiply, all 24 shards OK;
  - `cross_check`: 48 of 48 runs identical; `sanitize_check`: OK;
  - CPython, modes 0, 2 and 3: "463 tests OK ... Result: SUCCESS";
  - `pr1.sh test`: SUCCESS, 480,074 lines identical; the patch is 874 added lines, from 859. The first cut failed loudly, as it is meant to: it rewords `trim_zeros`'s comment by exact text, and it would have kept the now unused `pow10_u64`;
  - `pr2.sh test`: equals the tested tree;
  - PR 3: the full suite SUCCESS; 480,074 format lines and 600,079 strtod strings identical; its `uscale.o` is 10,830 bytes.
### D-38 · 2026-11-28 · CBMC proves the C's leaf functions for every input

The stretch list's CBMC item (ROADMAP). Taken up after the owner had M6 merged into `main` and asked Claude to continue on its own. ARCHITECTURE.md asked for a DECISIONS entry before starting it (rule 6).
- **The tool.** CBMC 6.11.0, a bounded model checker for C, which solves with CaDiCaL 3.0.0.
  - It comes from nixpkgs's public binary cache, `nix build nixpkgs#cbmc`: free, no key, and not installed into any profile.
  - One script (`tools/cbmc_check.sh`), one harness (`tests/cbmc_check.c`) and one Lean file (`MulSplit.lean`).
  - CI does not run it.
- **What CBMC proves, for every input** (`tests/cbmc_check.c` includes `c/uscale.c`, so the checks run on the real functions):

  | Check | C | Proven | Lean statement | Properties | Time |
  |---|---|---|---|---|---|
  | `mul` | `uscale_mul64_portable` | no addition or multiplication wraps; hi and lo are the words of p11 2^64 + p01 2^32 + p10 2^32 + p00 | with `mul64_split`, the twin `uscale_mul64` | 26 | 22 s |
  | `fields` | `exp_field`, `frac_field`, `mant`, `expo` | equal to Spec.lean's definitions, written with / and % | `expField`, `fracField`, `mant`, `expo` | 11 | 0 s |
  | `unpack64` | `unpack64` | for 0 < mant b: 2^63 ≤ m, and m 2^e = mant b 2^(expo b) | `unpack64_correct` | 59 | 0 s |
  | `bit_length64` | `bit_length64` | m < 2^n, and 2^(n−1) ≤ m when n > 0 | `Nat.size` | 16 | 0 s |
  | `floor_div_pow2` | `floor_div_pow2` | q = ⌊x / 2^k⌋ for every int x, 0 ≤ k ≤ 30 | `ediv_two_pow_eq_floor` | 15 | 3 s |
  | `digit_string` | `digit_string` | at most 20 characters, all digits, NUL-terminated; no access out of bounds | (safety only) | 51 | 70 s |

  Every check also proves the absence of out-of-bounds accesses, bad pointers, signed overflow, out-of-range shifts and lossy conversions in the code it reaches, and that every `assert` there holds. Where no unsigned wrap is meant, wraparound is an error too.
- **The multiply is split in two.** A single check of `uscale_mul64_portable` against CBMC's 128-bit product ran past 30 minutes: proving two different multiplier circuits equal is a known hard case for SAT solvers. So CBMC checks what can go wrong in the C, the carries, the shifts and the absence of wraparound, against a 128-bit sum of the same four partial products. Lean proves the algebra, that this sum is a × b (`mul64_split`, by `ring`). Together, for all a and b, the portable path returns (a × b / 2^64, a × b mod 2^64), its twin `uscale_mul64`. The other paths, `unsigned __int128`, `_umul128` and `__umulh`, are the compiler's own multiply.
- **Live, not vacuous.**
  - The script first runs `check_control`, a false claim about `bit_length64`, and stops unless it fails. The first try of the harness was built with `-DNDEBUG`, and every check "passed" in 0 seconds. That is the failure the control catches.
  - Three bugs planted in a copy of `c/` were each caught by their check:
    - the carry `mid >> 32` dropped from the portable multiply's high word;
    - `unpack64`'s exponent off by one;
    - `floor_div_pow2` truncating instead of flooring.
- **What it means.** These are proofs about the C, as CBMC reads C: its C front end, the LP64 types of x86-64, and its SAT solver are in their trust base. They are narrow. They cover none of the printers' own logic: Short, FixedWidth, the exact path, the table rebuild and the router remain tied to Lean by the twins and the differential tests only.
- **Tried, not kept**, each stopped at 30 minutes:
  - the whole portable product in one check;
  - `trim_step` against divisibility by 10^n, for n = 1, 2, 4 and 8;
  - `digit_string`'s value, against a Horner sum of its digits.

  Each needs the solver to reason through chains of multiplications or divisions. Lean proves those algorithms (`trim_test`, `digit_string_eq`), and the twins and diffcheck test the C.
- **Not reached.** The 32-bit model (`--32`) needs 32-bit glibc headers, which this machine lacks. The portable multiply's 32-bit targets stay covered by test: `mul-test-m32`, the QEMU targets and MSVC x86 in CI.
- **The C.** No code changes. `uscale_mul64_portable`'s comment now names the CBMC check and `mul64_split`. PR 1 copies that comment, so its patch changes by those lines.
- **Verification:**
  - `tools/cbmc_check.sh`: "control: fails, as it must"; then all six checks hold, 178 properties; "cbmc_check: OK, every property holds for every input", in about 95 s;
  - `check.sh`: "ok: 72 theorems, axioms within propext, Classical.choice, Quot.sound"; all checks passed;
  - `lean_twin_check`: OK on 140,048 cases; `mul_test`: 0 mismatches in 100,001,089 cases on each path; strict warnings: clean at `-O2`, with the portable multiply, and at `-O3 -DNDEBUG`;
  - CPython, modes 0, 2 and 3, and PR 3: "463 tests OK ... Result: SUCCESS" each, 52,811 tests; `uscale.o` and `dtoa.o` in PR 3 unchanged at 10,830 and 17,063 bytes;
  - `pr1.sh test`: SUCCESS, 480,074 lines identical; the patch is 877 added lines, from 874; `pr2.sh test`: equals the tested tree.

### D-39 · 2026-11-28 · M7: parsing, for 16 to 19 digits only

The last stretch item. D-01 left parsing out because "gains on short inputs are about 1×", which was never measured. Measured now, on the baseline:
- **Where `float(s)` spends its time.** Under callgrind, 20,000 strings per class, instructions per call:

  | Strings | `float(s)` | in `_Py_dg_strtod` |
  |---|---|---|
  | `repr` of random bit patterns (17 digits) | 4,457 | 3,707 (83%) |
  | `repr` of integers below 2^53 | 1,867 | 1,248 (67%) |
  | scientific, 1 to 6 digits × 10^(−30..30) | 781 | 434 (56%) |
  | financial, 2 decimals | 631 | 284 (45%) |

  Wall time, best of 15: 535, 154, 125 and 76 ns per `float(s)`.
- **A spike** (scratchpad, thrown away) parsed each string with Cox's `Parse` over `c/uscale.c`'s `uscale`, for up to 19 significant digits and p in the table's [−308, 341], and fell back to Gay otherwise. It agreed with `_Py_dg_strtod` bit for bit, and on the end pointer, on all 39,754 strings it handled. Against Gay, per call:

  | Strings | Gay | spike | |
  |---|---|---|---|
  | random bits | 465 ns | 87 ns | 5.3× |
  | integers | 104 ns | 53 ns | 2.0× |
  | scientific | 70 ns | 55 ns | 1.3× |
  | financial | 27 ns | 42 ns | 0.64× |

- **So D-01 was right about short inputs, and only about them.** Gay's fast path, used when there are at most 15 digits and the power of ten is small, multiplies or divides two exact doubles once. The integer uscale path cannot beat that, and it is slower on financial values. Past 15 digits, Gay corrects a first guess with big integers, and that is where `repr`'s 17 digits land. `float(repr(x))` and `json.loads` of floats written by Python spend most of their time there.
- **The design.** Keep Gay's code for the syntax, the fast path, and inputs of more than 19 digits. Replace only the big-integer correction, for 16 to 19 digits:
  - **The C.**
    - `_Py_dg_strtod` gets a router after Gay's fast path. When nd ≤ 19, the digits form d < 10^19, and `uscale_strtod(d, e, &bits)` returns the correctly rounded double.
    - It declines, and Gay's correction runs as now, when p is outside [−308, 341], when s would leave [1, 63], or when the result would be 0 or infinity. Gay's code keeps `errno`, ERANGE on overflow, and the signs of zero.
    - Tiny values written with 17 digits (p < −308) stay with Gay: 2.5% of random bit patterns, few in real data. That keeps D-31's table.
  - **The Lean.**
    - `uscale_correct_parse`: the fast `uscale` is exact for a 64-bit x and 8 ≤ s ≤ 63. It uses Cox's Theorem 1 for parsing, `scale_correct_parse`, proven in M2 with its kernel check, in place of the printing version, so the `2^9 ∣ x` hypothesis goes.
    - A word-level twin `parse_digits` of Cox's optimized `Parse`, and `parse_digits_correct`: its bits are `rnd64 (d · 10^p)` whenever it does not decline.
    - A statement in `Spec.lean`, checked first on about 20 strings against Python's `float` (rule 1).
  - **The tests.** A twin kind for `parse_digits`, and a C differential against `_Py_dg_strtod`. Its inputs: `repr` strings, 16 to 19 random digits, decimal midpoints between adjacent doubles cut to 19 digits and nudged by one, subnormals, and the ends of the range. Then CPython's suite and `py_strtod_diff`.
  - **PR 4**, after PR 3.
- **The budget.** If `uscale_correct_parse` resists about a day, M7 stops and is recorded under Stuck. Rule 5 asks for a write-up after an hour on any single proof.

### D-40 · 2026-11-28 · M7 done: parsing proven, routed and measured

M7 as D-39 planned it, with the departures listed below. PR 4's draft is [PR4_DRAFT.md](PR4_DRAFT.md).
- **The Lean.**
  - **`uscale_correct_parse`** (FastParse.lean): the fast `uscale` is exact for every x in [2^63, 2^64), |p| ≤ 400 and shift 8 to 63, with no `2^9 ∣ x`. For 28 ≤ |p| ≤ 400 the two bad bands of `Inner` are excluded by margins of 2^65 on c · x mod 2^137:
    - from below by M2's `checkAll_parse`;
    - from above by a new kernel check, `checkParseHiAll_true`, on all 746 large entries (about 10 s, fuel 300 sufficed).

    It is the same gap as D-18's: Cox's check bounds the middle from below only, which the unoptimized uscale needs, and the optimized fix-up needs both. For |p| ≤ 27, `uscale_correct_small` holds as it is. A subagent wrote it, in about 6 minutes, from a brief with this route; Claude read the file.
  - **`parse_digits`** (Parse.lean), the word-level twin of the C, and **`parse_digits_correct : ParseCorrect parse_digits`** (ParseProof.lean), by a second subagent in about 10 minutes, on a route Claude wrote down first: the extra shift splits into three cases. The third is the tie just below 2^53, where the smaller quantum rounds up into the next binade and gives the same double as the shifted value.
  - **`ParseCorrect`** in Spec.lean (rule 1, Claude's draft). For 1 ≤ d < 2^64, `parse d p` is `none`, or the pattern b of a positive finite double, with b < 2^63, `expField b < 2047`, `0 < mant b` and `rnd64 (d · 10^p) = some (magnitude b)`. It says that an answer is right, not how often there is one. Before the proofs, it was evaluated on 22 decimals against Python's `float`. Among them were the subnormal boundary, the largest double and the midpoint above it, 2^53 + 1, `1e23`, 2^64 − 1, and values that round to 0 and to infinity. `rnd64` of the exact value gave Python's bits on all 22. `parse_digits` answered 15, each with Python's bits and the conclusion true, and declined the other 7: p outside the table, or infinity.
  - `tools/check.sh`: 75 theorems, axioms within `propext`, `Classical.choice` and `Quot.sound`.
- **The C.** `uscale_strtod_digits(uint64_t d, int p, uint64_t *bits)`, section 13 of `c/uscale.c`, with its twin comment. `tools/dtoa_strtod.patch` routes `_Py_dg_strtod` to it after the fast path, for nd ≤ 19. `USCALE_MODES=pr4` builds PRs 1 to 3 plus it.
- **Departures from D-39.**
  - **The name.** `uscale_strtod_digits`, not `uscale_strtod`: it takes digits and an exponent, not a string.
  - **The declines.** s ≥ 8 always holds, since the exponent is at most 53 − bits(d) − lp, so only s > 63 is tested. That means a value below 2^−1076, which rounds to 0. The C also declines if the significand still rounds to 2^53 after the shift. That would need 10^p within about 2^−53 below a power of two times 2^lp, and no p in the table comes close. The decline costs nothing, and the proof does not need it ruled out, since it is about answers only. parsecheck has never seen it.
  - **Which inputs.** The router takes every input of at most 19 digits that the fast path misses, not only those with 16 to 19 digits: `1e100` and `1.5e-300` too. That is where scientific values gain.
- **Keeping PRs 1 to 3 as they were.** `c/` holds the final state, PR 4 included. `tools/strip_parse.py` removes section 13 and the declaration, and fails on a core that has only some of them. `cpython_uscale.sh` builds every mode but `pr4` from its output, and so do `pr2.sh`, `pr1_core.py` and CI's patched build. The stripped files are byte-identical to the committed `c/`, PR 1's patch is byte-identical to before, PR 2's is unchanged, and the 023 and pr3 trees needed no recopy. One small tool rather than a second copy of the core (rule 6). CI's patched build (platforms.yml) now runs it with the runner's own Python. That change has not run yet, since nothing is pushed.
- **Tests.**
  - **Twins:** a `Q` kind, 10,936 cases in the default run, all equal, 1,896 of them declines. `tests/gen_reference.sha256` is regenerated, since the run writes new cases, as its header allows. With the `Q` lines taken out, the three runs hash exactly as before.
  - **`harness/parsecheck.c`**, against `_Py_dg_strtod`. Its inputs and bins are in TESTING.md. A decline that is neither "outside the table" nor "0 or infinity" fails the run. With 10^7 random and 10^6 subnormal doubles, seed 3000: 223,754,638 answers matched, on each multiply, in 200 s per path.
  - **Mutants.** Four bugs were planted in copies of the C, and all four failed the run:
    - the shift threshold one too high: 0 mismatches, but 57 declines on exact ties, caught only because such declines fail;
    - the sticky bit dropped: 43,919 mismatches;
    - the subnormal cap at 1073: 6;
    - rounding half up: 456.
  - **`py_strtod_diff.py`** gained halfway points cut to 16 to 19 digits, appended after the old classes, so the old lines are unchanged. The baseline and pr4 printed the same 500,079 lines.
  - **CPython:** the float subset passed, 15/15, and the full suite with `USCALE_MODES=pr4` gave "Result: SUCCESS", 463 test files OK, 52,811 tests.
  - **Other targets:** `cross_check.sh` reproduced the new reference on all 48 runs. `sanitize_check.sh` now also runs parsecheck under UBSan and ASan + UBSan.
- **Measured** (PR4_DRAFT.md has the tables).
  - **Instructions:** `float(s)` on `repr` of random doubles takes 4,457 → 1,853 instructions; integers 1,867 → 1,338, scientific 780 → 612, financial 630 → 632.
  - **Wall time**, `bench_format.py`'s new `float(repr)` row: 292.7 → 98.5 ns (2.99×), integers and scientific 1.29×, financial unchanged. `round(x, 2)` on integers is 1.17× faster than in PR 3, since it parses its own output.
  - **Size:** `dtoa.o` + `uscale.o` grows by 384 bytes over PR 3, from 27,893 to 28,277. `uscale_strtod_digits` is 539 bytes, and `_Py_dg_strtod` shrank by 236.
- **What it means.** Proven: Cox's Parse over integers and rationals, for every input it answers. Not proven: that the C implements the twin, and the router in `dtoa.c`. Those are tied by structure, the twin check, parsecheck, the CPython suite and `py_strtod_diff`. CI does not build PR 4: the router has not met MSVC, 32-bit or big-endian targets. The function itself has, through the `Q` cases.

## Open

| Question | Decide in |
|---|---|
| The licence for this repository. It is public on GitHub since 27 Nov 2026 without one, so all rights are reserved by default. | now |
