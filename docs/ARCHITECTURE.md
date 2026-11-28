# Architecture

## Overview

```mermaid
flowchart LR
  P["pystrtod.c<br/>format_float_short"] --> R
  F["floatobject.c<br/>double_round"] --> R
  F --> S
  A["_PyOS_ascii_strtod"] --> S
  R{"_Py_dg_dtoa<br/>router"} -->|"mode 0"| SH["Short"]
  R -->|"mode 2, n ≤ 18<br/>mode 3, shift in range"| FW["FixedWidth"]
  R -->|"mode 2, n > 18<br/>mode 3, otherwise"| EX["Exact"]
  S{"_Py_dg_strtod<br/>Gay's syntax and fast path"} -->|"≤ 19 digits (PR 4)"| PA["Parse"]
  S -->|"otherwise, or Parse declines"| G["Gay's big-integer code"]
```

The printers produce only the digit string, decpt and sign ([SPEC.md](SPEC.md)). PR 4's draft adds one router inside `_Py_dg_strtod` (see [Parsing](#parsing)). Everything else stays as it is:
- the rest of `_Py_dg_strtod`;
- `_PyDtoa_Init` and `_PyDtoa_Fini`;
- `struct _dtoa_state` and its per-interpreter pools;
- `pystrtod.c` and `floatobject.c`.

## The router

`_Py_dg_dtoa` keeps its signature and becomes a thin router.

1. **Special values first.** Zero, -0.0, Infinity and NaN get exactly dtoa.c's outputs (SPEC_01).
2. **Mode 0** goes to Short.
3. **Mode 2** has n = ndigits digits, at least 1 (SPEC_02). FixedWidth takes n ≤ 18. For n ≥ 19 the decimal exponent j = ⌊log₁₀ x⌋ gives the place j + 1 − n for Exact. If rounding carries up to 10^n, the result renormalizes to one digit and decpt grows by 1.
4. **Mode 3** rounds at the place k = −ndigits after the clamp (SPEC_03). It needs no j ([D-23](DECISIONS.md#d-23--2026-11-28--mode-3-without-the-decimal-exponent)). With s the shift of one uscale call at p = ndigits:
   - p < −309, or s > 63: x rounds to 0, and the result is empty;
   - 1 ≤ s ≤ 63: one uscale call gives x rounded at 10^k, and a result of 0 is empty;
   - otherwise (s ≤ 0, or p > 341, the table's top): Exact at k.
5. **Finish.** Strip trailing zeros, set decpt and sign, and allocate the result (see [Result buffer](#result-buffer)).

j is computed exactly by `decimal_exponent`: one big-integer comparison with a power of ten (`pow10_le`), covered by `decimal_exponent_eq`. Being off by one in j would change n. The comparison is slow, about 2,100 bits, but only mode 2 with n ≥ 19 needs it.

## The three paths

**Short (mode 0).**
- Cox's shortest printer, built on uscale.
- Returns the shortest digits that round trip, and the closest of those, with dtoa.c's tie rule.
- Covered by `short_correct`.

**FixedWidth (mode 2, n ≤ 18; mode 3 with the shift in range).**
- Cox's fixed width printer.
- Returns n correctly rounded digits, ties to even, from one uscale call.
- Covered by `fixed_correct`.
- Mode 3 makes the same single uscale call with p chosen by the caller instead of by a digit count. Covered by `dtoa_mode3_fast_correct`.

**Exact (mode 2 with n > 18, mode 3 when the shift is out of range).**
- In mode 2 this path is rare. In mode 3 it is not: a large x with many decimals lands here, such as an integer above 2^48 at `.4f`. Those have a denominator of 1 after the clamp, and the C skips the division for them (D-23).
- x = m × 2^q has a finite decimal expansion. So the digits are round_even(x × 10^s) for the right power s, computed with integers.
- The one division, num / den rounded half to even, is Knuth's Algorithm D on 32-bit limbs: one quotient limb per step, so its cost follows the quotient's 19 to 25 digits rather than the numerator's bits ([D-30](DECISIONS.md#d-30--2026-11-28--the-exact-path-divides-a-limb-at-a-time)).
- It is about 150 lines, and close to its own specification.
- Covered by `exact_path_correct`.

**How big the exact path's integers get.** The plan says "a few hundred bits". That holds for ordinary inputs, but not in the worst case.
- Once s ≥ −q, x × 10^s is an integer and every further digit is zero. Since −q ≤ 1074, at most 1074 digits after the point, or about 767 significant digits, can be nonzero.
- So clamp s to at most −q first. The output does not change, because trailing zeros are stripped.
- After the clamp, the largest integer is m × 5^1074 < 2^2547, for the smallest subnormals at 1074 places.
- A fixed buffer of 2,560 bits is therefore enough: 80 limbs of 32 bits, plus one for intermediates (D-21). The exact path needs no heap either.
- The clamp and the bound belong inside `exact_path_correct` ([PROOF.md](PROOF.md#theorem-map)).

## Parsing

PR 4's draft (M7, [D-39](DECISIONS.md#d-39--2026-11-28--m7-parsing-for-16-to-19-digits-only)). `tools/dtoa_strtod.patch` adds a router to `_Py_dg_strtod`, after Gay has read the syntax and tried his floating-point fast path. At that point dtoa.c has the nd significant digits, without leading or trailing zeros, and an exponent e such that the input is ±(those digits) · 10^e.
- **nd ≤ 19.** The digits form an integer d < 10^19 < 2^64. `uscale_strtod_digits(d, e, &bits)` computes Cox's `Parse`:
  - b = bits(d), lp = ⌊log₂ 10^e⌋, and a binary exponent that puts z = d · 2^exp · 10^e in [2^52, 2^54), or 1074 for a subnormal;
  - one `uscale` call gives ⟨z⟩ exactly (`uscale_correct_parse`: any 64-bit x, shift 8 to 63);
  - if ⟨z⟩ rounds to 2^53 or more, one more bit goes, then the significand is rounded, ties to even, and packed.
  
  It declines when e is outside the table's [−308, 341], or when the result rounds to 0 or to infinity. Gay's code then runs as before, with its `errno` and its signs of zero. When it answers, `_Py_dg_strtod` returns the double with the sign applied.
- **nd ≥ 20**, and every decline: Gay's big-integer correction, unchanged.

Gay's fast path stays first, because it is faster than an integer multiply for its inputs (at most 15 digits times 10^k for |k| ≤ 22: one exact double operation). So the router takes every input of at most 19 digits that the fast path misses: `repr`'s 16 and 17 digits above all, and short inputs with large exponents such as `1e100`.

The table is D-31's, unchanged. Inputs written with 17 digits below about 10^−292 have e < −308 and stay with Gay's code.

## Result buffer

- `_Py_dg_freedtoa` reads a Bigint header stored just before the string, and `_Py_dg_dtoa` allocates with `rv_alloc` ([SPEC_05](SPEC.md#spec_05-freeing)).
- Every path therefore allocates its result through dtoa.c's `rv_alloc`. That keeps the ownership contract unchanged.
- A NULL return still means only out of memory.
- **The sizes are proven** (Bounds.lean): mode 0 returns at most 17 digits (`dtoa_mode0_digits_length`), modes 2 and 3 at most 767 (`dtoa_mode2_digits_length`, `dtoa_mode3_digits_length`), and decpt fits a 32-bit `int` (`dtoa_decpt_lt`; −323 to 309 for a nonzero finite result). 767 is attained, by the largest subnormal at 1100 places. So the C's work buffers are 18 and 768 bytes, and the result never needs more than 768 bytes, however large ndigits is. Gay's code can ask `rv_alloc` for about 2 GiB there.

## Powers of ten table

1. The 128-bit table of rounded-up powers of ten is defined once, in Lean. The C reads 650 of its entries.
2. A Lean executable in `tools/` writes `c/uscale_pow10.h`, packed ([D-27](DECISIONS.md#d-27--2026-11-28--a-packed-table-of-powers-of-ten)). The header carries a "generated, do not edit" banner that names the Lean commit.
3. CI regenerates the header and fails on any difference.

So the C arrays equal the Lean ones by construction. A kernel check proves that rebuilding an entry from them, word by word as the C does, gives the proven entry (`pow10_entry_eq`).

**Done in M2, settled in M3 ([D-18](DECISIONS.md#d-18--2026-11-27--the-tables-c-form-and-pe-from-a-formula)), packed in [D-27](DECISIONS.md#d-27--2026-11-28--a-packed-table-of-powers-of-ten), trimmed in [D-31](DECISIONS.md#d-31--2026-11-28--the-table-covers-308-341).**
- **How to regenerate.** Run `tools/export_pow10.sh`. It runs `tools/ExportPow10.lean` through Lake and stamps the commit in the banner, marked `-dirty` when `lean/` has uncommitted changes.
- **Range** (D-31): p ∈ [−308, 341], 650 entries, the p the C asks for. Short uses [−292, 324], FixedWidth [−307, 341], and mode 3's fast path is limited to [−308, 341] by `shiftOk`. Above 341 the shift s is at most −2 for every exponent, and at −309 it is at least 64, so no uscale call needs those entries. `uscale_correct` itself covers |p| ≤ 400. Cox's Go table needs [−343, 341].
- **What the C uses**: {hi, lo} with pm = hi · 2^64 − lo and hi = ⌈pm / 2^64⌉, Cox's form for the optimized uscale. Lean twins `pmHi` and `pmLo` (lean/Uscale/FastTable.lean).
- **What the header stores** (D-27), 1,048 bytes against 10,400 for all 650 entries in full:
  - `uscale_pow10_base[q]`, the 128-bit pm at p = −308 + 16q, 41 entries;
  - `uscale_pow5[r]` = 5^r for r ≤ 27;
  - `uscale_pow10_fix`, a 2-bit correction per entry, 32 to a word.
- **How the C rebuilds an entry** (`pow10_entry`, Lean twin `Uscale.pow10_entry` in PackedTable.lean):
  - for 0 ≤ p ≤ 27, hi = 5^p << (63 − (lp − p)) and lo = 0, exactly;
  - otherwise the base below p times 5^r, two 64 × 64 multiplies into 192 bits, shifted right by t, plus the correction minus one.
  - This adds about a dozen cycles before uscale's multiply, off the small-power path. D-27 has the measurements.
- **pe is a formula, not a table.** The C computes lp = ⌊log₂ 10^p⌋ as `log2_pow10(p)` = (p · 108853) >> 15, and the shift s = −(e + lp + 3). `pe_eq_log2_pow10` covers it.
- **CI** runs step 3 through `tools/check.sh` on every push ([D-19](DECISIONS.md#d-19--2026-11-27--a-ci-workflow-run-only-on-push)). Its first run, on 28 Nov 2026, passed.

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

- C11, PEP 7. The one compiler-specific feature is `USCALE_COLD`, GCC's and Clang's `cold` attribute behind `__has_attribute`, empty elsewhere (D-36).
- No heap allocation in the fast path (Short and FixedWidth). The only allocation is the result buffer.
- No global mutable state. The table is `const`.
- No dependence on the floating point environment. After the fields are extracted from the bits, all arithmetic is on integers.
- `_Py_dg_dtoa`'s signature and `_Py_dg_freedtoa`'s ownership contract stay unchanged. Then `pystrtod.c` and `floatobject.c` need no edits in PR 1.

## The link between Lean and C

Three mechanisms tie the C to the Lean definitions. **None of them is a proof**, and every writeup says so.

1. **One table.** The header is generated from Lean (above).
2. **Same structure.** Every C function has a Lean twin with the same identifier and the same integer steps. It carries a comment naming the theorem that covers it (CLAUDE.md rule 4). `grep -rn "Lean twin:" c/` lists the whole map.
3. **Differential testing against Lean itself.** The Lean twins run under the Lean interpreter, in a separate process, on the same inputs as the C, and must agree (`make -C harness twins`, [D-21](DECISIONS.md#d-21--2026-11-27--the-c-core)). This checks the translation, separately from checking against dtoa.c.

**CBMC, for a few leaves** ([D-38](DECISIONS.md#d-38--2026-11-28--cbmc-proves-the-cs-leaf-functions-for-every-input)). CBMC is a bounded model checker for C. `tools/cbmc_check.sh` has it prove, for every input, that some leaf functions of the C meet what Lean states of their twins:
- the portable multiply's carries, with `Uscale.mul64_split` for the algebra;
- the bit fields, `unpack64`, `bit_length64` and `floor_div_pow2`;
- `digit_string`'s memory safety.

`uscale_strtod_digits` is not among them. Its twin `Uscale.parse_digits` is checked like the others, by `make -C harness twins` (the `Q` cases), and the C against `_Py_dg_strtod` by `make -C harness parse`.

Unlike the three mechanisms above, this one is a proof, though of narrow claims and as CBMC reads C. The printers themselves are beyond it: a whole 64-bit multiply, a divisibility test or a value built from divisions by 100 each ran past 30 minutes.

## Where the code goes

- Development happens in this repo, under `c/`.
- Upstream, a new file in CPython's `Python/` holds the uscale code, and `_Py_dg_dtoa` routes to it. The file is named at PR 1.
- The Lean proofs stay here, because CPython will not vendor Lean ([D-06](DECISIONS.md#d-06--2026-11-26--lean-stays-out-of-cpython)).

## Open design questions

| Question | Decided in |
|---|---|
| The name of the upstream C file. The patches use `Python/uscale.c` for now. | PR 1 |

Decided in M6: word-sized division in the exact path, Knuth's Algorithm D (D-30); the table trimmed to the range the C reads (D-31); digit strings written two digits per division, with no digit count first, because the portable bit length mispredicts on values of varying size (D-32); `big_divmod` marked cold, for 557 bytes (D-36); trailing zeros tested by a multiply by 5^−n and a rotation, which also gives the quotient (D-37). Decided in M3: the Lean twins run in a subprocess under the interpreter (D-21). Decided in M5: j by one exact comparison (D-21), and mode 3 without j (D-23).

Decided in M0: the harness links a pinned CPython build statically and starts an interpreter, so `_PyDtoa_Init` sets up the pools ([D-11](DECISIONS.md#d-11--2026-11-27--the-harness-links-a-pinned-cpython-build)).
