# Architecture

## Overview

```mermaid
flowchart LR
  P["pystrtod.c<br/>format_float_short"] --> R
  F["floatobject.c<br/>double_round"] --> R
  F --> S
  A["_PyOS_ascii_strtod"] --> S
  R{"_Py_dg_dtoa<br/>router"} -->|"mode 0"| SH["Short"]
  R -->|"modes 2, 3<br/>n ≤ 18"| FW["FixedWidth"]
  R -->|"modes 2, 3<br/>n > 18"| EX["Exact"]
  S["_Py_dg_strtod<br/>Gay's code, unchanged"]
```

The replacement produces only the digit string, decpt and sign ([SPEC.md](SPEC.md)). Everything else stays as it is:
- `_Py_dg_strtod`;
- `_PyDtoa_Init` and `_PyDtoa_Fini`;
- `struct _dtoa_state` and its per-interpreter pools;
- `pystrtod.c` and `floatobject.c`.

## The router

`_Py_dg_dtoa` keeps its signature and becomes a thin router.

1. **Special values first.** Zero, -0.0, Infinity and NaN get exactly dtoa.c's outputs (SPEC_01).
2. **Mode 0** goes to Short.
3. **Modes 2 and 3** compute three things in order:
   1. The decimal exponent, j = ⌊log₁₀ x⌋.
   2. The digit count n.
      - Mode 2: n = ndigits, at least 1 (SPEC_02).
      - Mode 3: n = j + 1 + ndigits. When n ≤ 0, the answer is empty or a single carried digit, and this case is handled explicitly (SPEC_03).
   3. The path: FixedWidth if n ≤ 18, otherwise Exact.

   If rounding carries up to 10^n, the result renormalizes to one digit and decpt grows by 1.
4. **Finish.** Strip trailing zeros, set decpt and sign, and allocate the result (see [Result buffer](#result-buffer)).

j is computed exactly by `decimal_exponent`: one big-integer comparison with a power of ten (`pow10_le`), covered by `decimal_exponent_eq`. Being off by one in j would change n. The comparison is slow, about 2,100 bits; a faster exact j is left for later ([D-21](DECISIONS.md#d-21--2026-11-27--the-c-core)).

## The three paths

**Short (mode 0).**
- Cox's shortest printer, built on uscale.
- Returns the shortest digits that round trip, and the closest of those, with dtoa.c's tie rule.
- Covered by `short_correct`.

**FixedWidth (modes 2 and 3, n ≤ 18).**
- Cox's fixed width printer.
- Returns n correctly rounded digits, ties to even, from one uscale call.
- Covered by `fixed_correct`.

**Exact (modes 2 and 3, n > 18).**
- This path is rare and needs no speed.
- x = m × 2^q has a finite decimal expansion. So the digits are round_even(x × 10^s) for the right power s, computed with integers.
- It is about 150 lines, and close to its own specification.
- Covered by `exact_path_correct`.

**How big the exact path's integers get.** The plan says "a few hundred bits". That holds for ordinary inputs, but not in the worst case.
- Once s ≥ −q, x × 10^s is an integer and every further digit is zero. Since −q ≤ 1074, at most 1074 digits after the point, or about 767 significant digits, can be nonzero.
- So clamp s to at most −q first. The output does not change, because trailing zeros are stripped.
- After the clamp, the largest integer is m × 5^1074 < 2^2547, for the smallest subnormals at 1074 places.
- A fixed buffer of 2,560 bits (40 limbs of 64 bits) is therefore enough, and the exact path needs no heap either.
- The clamp and the bound belong inside `exact_path_correct` ([PROOF.md](PROOF.md#theorem-map)).

## Result buffer

- `_Py_dg_freedtoa` reads a Bigint header stored just before the string, and `_Py_dg_dtoa` allocates with `rv_alloc` ([SPEC_05](SPEC.md#spec_05-freeing)).
- Every path therefore allocates its result through dtoa.c's `rv_alloc`. That keeps the ownership contract unchanged.
- A NULL return still means only out of memory.
- **The sizes are proven** (Bounds.lean): mode 0 returns at most 17 digits (`dtoa_mode0_digits_length`), modes 2 and 3 at most 767 (`dtoa_mode2_digits_length`, `dtoa_mode3_digits_length`), and decpt fits a 32-bit `int` (`dtoa_decpt_lt`; −323 to 309 for a nonzero finite result). 767 is attained, by the largest subnormal at 1100 places. So the C's work buffers are 18 and 768 bytes, and the result never needs more than 768 bytes, however large ndigits is. Gay's code can ask `rv_alloc` for about 2 GiB there.

## Powers of ten table

1. The 128-bit table of rounded-up powers of ten is defined once, in Lean. It has fewer than 1000 entries.
2. A Lean executable in `tools/` writes `c/uscale_pow10.h`. The header carries a "generated, do not edit" banner that names the Lean commit.
3. CI regenerates the header and fails on any difference.

So the C table equals the proven table by construction.

**Done in M2, settled in M3 ([D-18](DECISIONS.md#d-18--2026-11-27--the-tables-c-form-and-pe-from-a-formula)).**
- **How to regenerate.** Run `tools/export_pow10.sh`. It runs `tools/ExportPow10.lean` through Lake and stamps the commit in the banner, marked `-dirty` when `lean/` has uncommitted changes.
- **Range**: p ∈ [−400, 400], 801 entries. That is the range the proofs cover. Cox's Go table needs [−343, 341]; trimming it is a later size optimization.
- **Format**: `uscale_pow10[p - USCALE_POW10_MIN] = {hi, lo}`, with pm = hi · 2^64 − lo and hi = ⌈pm / 2^64⌉, Cox's form for the optimized uscale. Lean twins `pmHi` and `pmLo` (lean/Uscale/FastTable.lean).
- **pe is a formula, not a table.** The C computes lp = ⌊log₂ 10^p⌋ as `log2_pow10(p)` = (p · 108853) >> 15, and the shift s = −(e + lp + 3). `pe_eq_log2_pow10` covers it.
- **CI** runs step 3 through `tools/check.sh` once the branch is pushed ([D-19](DECISIONS.md#d-19--2026-11-27--a-ci-workflow-run-only-on-push)). It has not run yet.

## The 64 × 128 multiply

The core step is a 64 × 128-bit multiply. It sits behind one small interface:

| Toolchain | Primitive |
|---|---|
| GCC and Clang, 64-bit | `unsigned __int128` |
| MSVC x64 | `_umul128` |
| MSVC ARM64 | `__umulh` for the high half. Not in the plan, but CPython ships Windows ARM64 builds. |
| 32-bit targets (armv7, wasm32) and any other compiler | portable 32-bit limb code |

Most machines will never run the portable path. So a macro forces it on, and CI tests it separately. The macro's name is settled in M3.

## Rules for the C

- C11, PEP 7.
- No heap allocation in the fast path (Short and FixedWidth). The only allocation is the result buffer.
- No global mutable state. The table is `const`.
- No dependence on the floating point environment. After the fields are extracted from the bits, all arithmetic is on integers.
- `_Py_dg_dtoa`'s signature and `_Py_dg_freedtoa`'s ownership contract stay unchanged. Then `pystrtod.c` and `floatobject.c` need no edits in PR 1.

## The link between Lean and C

Three mechanisms tie the C to the Lean definitions. **None of them is a proof**, and every writeup says so.

1. **One table.** The header is generated from Lean (above).
2. **Same structure.** Every C function has a Lean twin with the same identifier and the same integer steps. It carries a comment naming the theorem that covers it (CLAUDE.md rule 4). `grep -rn "Lean twin:" c/` lists the whole map.
3. **Differential testing against Lean itself.** The Lean twins run under the Lean interpreter, in a separate process, on the same inputs as the C, and must agree (`make -C harness twins`, [D-21](DECISIONS.md#d-21--2026-11-27--the-c-core)). This checks the translation, separately from checking against dtoa.c.

**Optional, not scheduled: CBMC.** CBMC is a bounded model checker for C. It could check the C multiply and field extraction against the Lean model over the full 64-bit input space. Starting it needs a DECISIONS entry (rule 6).

## Where the code goes

- Development happens in this repo, under `c/`.
- Upstream, a new file in CPython's `Python/` holds the uscale code, and `_Py_dg_dtoa` routes to it. The file is named at PR 1.
- The Lean proofs stay here, because CPython will not vendor Lean ([D-06](DECISIONS.md#d-06--2026-11-26--lean-stays-out-of-cpython)).

## Open design questions

| Question | Decided in |
|---|---|
| The name of the upstream C file. The patches use `Python/uscale.c` for now. | PR 1 |
| A faster exact j for mode 3 (D-21). | later |

Decided in M3: the Lean twins run in a subprocess under the interpreter (D-21). Decided in M5: j by one exact comparison (D-21).

Decided in M0: the harness links a pinned CPython build statically and starts an interpreter, so `_PyDtoa_Init` sets up the pools ([D-11](DECISIONS.md#d-11--2026-11-27--the-harness-links-a-pinned-cpython-build)).
