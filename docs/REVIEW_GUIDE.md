# Review guide

**Claude's draft, for the owner's review.**

Before anything goes upstream, the owner reviews every line, "starting with the statements in Spec.lean, and being able to explain it without notes" ([CLAUDE.md](../CLAUDE.md#autonomy)). This guide is a reading order for that review:
1. the statements in `lean/Uscale/Spec.lean`;
2. every function in PR 1's C;
3. a checklist to finish with.

It does not re-explain the project. For that, see [PROOF.md](PROOF.md) (the model and the theorem map), [SPEC.md](SPEC.md) (CPython's contract), [ARCHITECTURE.md](ARCHITECTURE.md) (the C), and [D-16](DECISIONS.md#d-16--2026-11-27--the-shape-of-speclean) and [D-20](DECISIONS.md#d-20--2026-11-27--an-independent-review-of-speclean-and-its-fixes) for Spec.lean's choices and its independent review. What this guide adds is an evaluated example for each statement, traces of the C with every intermediate value, and the question to ask at each step.

| Evening | Read | Open next to it |
|---|---|---|
| 1 | Part 1, Spec.lean (under an hour), then SpecRef.lean's references | `lean/Uscale/Spec.lean`, `lean/Uscale/SpecRef.lean` |
| 2 | Part 2, the functions, bottom up | `build/pr1/Python/uscale.c`, `lean/Uscale/Twins.lean` and the twin files it names |
| 3 | Part 2, the traces, then Part 3 | `build/review_guide/trace.out` |

PR 1 relies only on the mode 0 items of Part 1: §1 to §3, §5, `Mode0Spec`, `ShortCorrect` and `DtoaMode0Correct`. The rest is for PR 2, but Spec.lean is one file and is reviewed as a whole.

## Where the numbers come from

Every number below was printed by one of these commands, on 28 Nov 2026, at commit `34e267c` with `c/` and `lean/` unchanged. Only comments changed in `c/` and `lean/` after that, and the mode 0 hunk of dtoa.c (D-26). Each number carries its tag. The scratch programs are in `build/review_guide/`, which is not committed (`build/` is ignored). If `c/` or `lean/` changes, rerun them.

| Tag | Command | What it runs |
|---|---|---|
| [L] | `cd lean && ~/.elan/bin/lake env lean ../build/review_guide/SpecExamples.lean` | `#eval` of Spec.lean's definitions, SpecRef.lean's references and the twins, on the built `.olean`s (10 s). Output: `spec_examples.out` |
| [D] | `build/harness/pycheck --probe X MODE NDIGITS` | Gay's `_Py_dg_dtoa` in the pinned baseline: the raw digits, decpt and sign |
| [P] | `build/cpython/python -c '…'` | the baseline's `repr` and `format` |
| [T] | `build/review_guide/trace_short X …` | `short_digits`' body, copied with a `printf` at each step, compiled against `c/uscale.c`: `gcc -std=c11 -O1 -I c -o build/review_guide/trace_short build/review_guide/trace_short.c`. Output: `trace.out`, `trace_more.out` |
| [H] | `build/review_guide/helpers` | one call per helper of `uscale.c`. Output: `helpers.out` |
| [X] | `python3 -I build/review_guide/exact_check.py` | the traced `uscale` calls in exact rational arithmetic. Output: `exact_check.out` |
| [E] | `python3 -I build/review_guide/explain.py` | the "why" numbers: logarithms, scaled footprints, percentages. Output: `explain.out` |
| [F] | `build/review_guide/find_fixup` | 20,000,000 random bit patterns, the non-finite ones skipped, through Short's `uscale` calls, counting each branch |

The tracer checks itself. It compares each traced `uscale` value with `uscale()` and its (d, k) with `short_digits()`, and prints `uscale_dtoa_short`'s output. Built with `-DUSCALE_PORTABLE_MUL`, it prints the same traces (diffed). Its `short_digits` is `c/uscale.c`'s. PR 1's copy is byte-identical: `tools/pr1_core.py` checks that on every run, and it was diffed again for this guide.

## Part 1: Spec.lean

### Two questions about the whole file

1. **Could a statement allow no output, or several?** No. SpecRef.lean proves that each `Mode*Spec` holds for exactly one output, a computable reference: `mode0Spec_iff : Mode0Spec b out ↔ out = mode0_ref b`, and the same for modes 2 and 3. So "weaker than intended" cannot mean "allows more outputs". It can only mean "pins down the wrong output".
2. **Is it the output dtoa gives?** That is answered by testing, not by a proof:
   - `tools/spec_check.sh` compares the reference with Gay's `_Py_dg_dtoa`. Eight mutated specs, each with one piece swapped, must each differ from dtoa on some case. Below they are called controls (i) to (viii), as in `tools/SpecCheck.lean`. Their case counts are in [STATUS.md](STATUS.md), in the paragraph "M1 is done". They were not rerun for this guide.
   - An agent that had not written the file reviewed it against dtoa.c, Python and IEEE 754 (D-20).
   - rnd₆₄ is proven equal to Lean core's own binary64 rounding ([D-22](DECISIONS.md#d-22--2026-11-27--rnd-checked-against-lean-cores-binary64-model)).

Read Spec.lean's header first. It lists what the statements do not cover.

### §1. The fields: `signBit`, `expField`, `fracField`, `mant`, `expo`, `magnitude`

- **Says.** A pattern b < 2^64 is read as IEEE 754 reads it. |x| = mant · 2^expo, where mant has the implicit bit 2^52 unless expField = 0. expo is −1074 for expField 0 and for expField 1: both have the same spacing.
- **Example [L].**
  - 0.1 is `0x3fb999999999999a`. signBit is false, expField 1019, fracField 2702159776422298, mant 7205759403792794, expo −56, and magnitude 3602879701896397/36028797018963968.
  - 5e−324 is `0x1`: expField 0, mant 1, expo −1074, magnitude 2^−1074.
  - −0.0: signBit true, expField 0, mant 0.
- **Ask.** Is expo right at the subnormal edge? Lean core's own bit reading gives the same sign, mant and expo for every pattern (`unpack_eq_ourUnpacked`, CoreModel.lean, D-22).

### §2. Reading back: `roundHalfEven`, `quantumExp`, `rnd64`

- **Says.** rnd64 y rounds y ≥ 0 to the nearest multiple of 2^q, where q = max(−1074, ⌊log₂ y⌋ − 52), ties to the even multiple. From 2^1024 up it returns `none`, for infinity.
- **Example [L].**
  - roundHalfEven gives 2 for 5/2, 4 for 7/2, 2 for 12/5 and 3 for 13/5.
  - quantumExp(1/10) = −56. quantumExp(2^−1022) = quantumExp(2^−1074) = −1074.
  - rnd64(1/10) = some (magnitude of 0.1): the decimal 0.1 reads back as the double 0.1. rnd64(2/10) is not that.
  - rnd64(2^1024 − 2^970) = none, and rnd64(2^1024 − 2^970 − 1) = some DBL_MAX.
  - rnd64(10^23) = some (magnitude of the double 1e23).
  - rnd64(3 · 2^−1075) = some (2 · 2^−1074): a tie between two subnormals goes to the even one. rnd64(2^−1075) = some 0.
- **Ask.**
  - Ties to even, not away? Control (i) rounds ties away, and it differs from dtoa.
  - What happens above DBL_MAX? The midpoint 2^1024 − 2^970 rounds up to infinity, as IEEE says, because DBL_MAX's significand is odd (D-16, and the example above).
  - Is this IEEE rounding at all? `model_ofScientific_eq_rnd64` and `float_ofScientific_eq_rnd64` prove it equals Lean core's `Float.ofScientific` (D-22).
  - Negative y? rnd64 is meaningful for y ≥ 0 only, and every use is on d · 10^k ≥ 0 (D-20).
  - Where is the round trip interval that Short uses? It is a theorem, not a definition: `rnd64_eq_some_iff` (Rnd64.lean), with `InRoundTrip` (Interval.lean). The interval is closed iff mant is even. Below a power of two with expField ≥ 2, its lower half is half as wide.

### §3. Mode 0: `ndigits`, `IsShortest`

- **Says.** `IsShortest v d k` has five conditions:
  - d has no trailing zero;
  - d · 10^k reads back as v;
  - nothing with fewer digits reads back as v;
  - nothing with as many digits that reads back is closer;
  - if one is equally close, d is even.
- **Example [L].** ndigits 0 = 0, ndigits 7 = 1 and ndigits 1230 = 4. `mode0_ref_at` (SpecRef.lean) tries L = 1, 2, … digits and stops at the first L with a candidate.
  - 0.1 stops at L = 1, with ("1", decpt 0).
  - 2^50 + 0.25, SPEC_01's tie: L = 16 has no candidate. At L = 17, both 11258999068426242 · 10^−1 and 11258999068426243 · 10^−1 read back, and both are 1/20 from v. The even one wins: ("11258999068426242", decpt 16). [D] gives the same, and [P] `repr` gives `1125899906842624.2`.
  - 1e23 gives ("1", 24) at L = 1. 2^−25 gives ("29802322387695312", −7) at L = 17. DBL_MAX gives ("17976931348623157", 309). 5e−324 gives ("5", −323). All equal [D].
  - `decide (Mode0Spec 0.1 ⟨"1", 0, false⟩)` is true. With "10" in place of "1" it is false, because of the trailing zero.
- **Ask.**
  - Without `tie_even`? Control (ii) ties to the odd one, and it differs from dtoa.
  - Without `closest`? Control (iii) takes v rounded to L digits instead, and it differs.
  - Without `no_trailing_zero`? Then d · 10^k would not determine d and k, and `isShortest_unique` (Rnd64.lean) would fail. D-16 explains why counting the digits of d loses nothing.
  - Do `shortest` and `closest` range over every exponent k', not only the one d uses? Yes, so a decimal at another exponent competes.
  - Is the reference's stop at 20 digits safe? `SpecRef.rt_seventeen` proves that at L = 17 one candidate always reads back, because 2^53 < 10^16.
  - D-20's reviewer also checked `IsShortest` against `repr` by brute force.

### §4. Modes 2 and 3: `roundAt`, `sigPlace`

- **Says.** roundAt v k is v / 10^k rounded to an integer, ties to even. sigPlace v n is the k of v's n-th significant digit, from the exact `Int.log 10 v`.
- **Example [L].**
  - roundAt(1/8, −2) = 12, roundAt(3/8, −2) = 38, roundAt(15, 1) = 2 and roundAt(1234.5, 2) = 12. These are SPEC_03's probes.
  - sigPlace(0.1, 3) = −3, because `Int.log 10` of the double 0.1 is −1. That double is a little above 1/10.
- **Ask.** Ties to even in both modes? Controls (iv), mode 3, and (viii), mode 2. Could the logarithm be off by one? No: `Int.log` is exact over ℚ, so there is no floating-point log to be off.

### §5. The output: `DtoaOut`, `digitString`, `Encodes`, `specialOut`

- **Says.**
  - dtoa returns digits, decpt and sign, and the value is 0.d₁…dₙ × 10^decpt.
  - `Encodes s y out` says y = d · 10^k with no trailing zero in d, the digits are d's, and decpt = k + ndigits d.
  - `specialOut` gives Infinity and NaN with decpt 9999, and zero as "0" with decpt 1, each with its sign bit.
- **Example [L].**
  - digitString 1230 = "1230", and digitString 0 = "".
  - The output that encodes 1230 · 10^−3 is ("123", decpt 1) (`ref_encode`).
  - specialOut gives ("Infinity", 9999, false) for +inf, ("NaN", 9999, false) for `0x7ff8…`, ("NaN", 9999, true) for `0xfff8…` and ("0", 1, true) for −0.0. For 1.0 it gives `none`. The four outputs equal [D].
- **Ask.**
  - Should a NaN keep its sign? Yes: dtoa sets it (dtoa.c:2253), and pystrtod drops it later (SPEC_01).
  - What is not modelled? The NUL terminator, `*rve`, `rv_alloc` and the NULL return. Spec.lean's header says so (D-20).

### §6. The contract per mode: `Mode0Spec`, `Mode2Spec`, `clampNdigits`, `Mode3Spec`

- **Says.** Special values come first. Then:
  - mode 0 is `IsShortest` of |x|;
  - mode 2 rounds at the max(1, nd)-th significant digit;
  - mode 3 rounds at 10^−clampNdigits nd. A result of 0 is empty, with decpt = −clampNdigits nd.
- **Example [L]**, each equal to [D]:

  | Case | Reference (digits, decpt) | What it shows |
  |---|---|---|
  | mode 2, 0.125, nd 2 | ("12", 0) | tie to even; [P] `f"{0.125:.1e}"` is `1.2e-01` |
  | mode 2, 0.125, nd 0 | ("1", 0) | max(1, nd) |
  | mode 2, 9.5, nd 1 | ("1", 2) | the carry: roundAt gives 10, encoded as 1 · 10^1; [P] `f"{9.5:.0e}"` is `1e+01` |
  | mode 3, 1e−10, nd 2 | ("", −2) | an empty result |
  | mode 3, 15, nd −1 | ("2", 2) | 20 |
  | mode 3, 5, nd −1 | ("", 1) | an exact half rounds to the even 0 |
  | mode 3, 5, nd −2^31 | ("", 2147482623) | the clamp: clampNdigits(−2^31) = −2147482623 |

- **Ask.** The controls cover the pieces most likely to be wrong: (v) the empty decpt off by one, (vi) mode 2 without max(1, ·), (vii) mode 3 without the clamp. The clamp assumes a 32-bit `int` (D-20), and the C checks that at compile time ([D-21](DECISIONS.md#d-21--2026-11-27--the-c-core)).

### §7. The statements: `ShortCorrect`, `FixedCorrect`, `DtoaMode0Correct`, `DtoaMode2Correct`, `DtoaMode3Correct`

- **Says.** Each statement is a predicate on a Lean function, so it was fixed before the twin existed (D-16).
  - `ShortCorrect`: for every positive, finite, nonzero pattern (b < 2^63), the result is `IsShortest`.
  - `FixedCorrect`: for 1 ≤ n ≤ 18, the result has exactly n digits and equals roundAt at sigPlace.
  - The three router statements cover every b < 2^64, and in modes 2 and 3 every 32-bit nd.
- **Proven as** `short_correct : ShortCorrect short_digits`, `fixed_correct : FixedCorrect fixed_width`, `dtoa_mode0_correct : DtoaMode0Correct dtoa`, and so on (TwinsProof.lean). `tools/check.sh` prints their axioms.
- **Example [L].**
  - `short_digits` gives (1, −1) for 0.1, (11258999068426242, −1) for the tie, (5, −324) for 5e−324, (1, 0) for 1.0 and (22250738585072014, −324) for 2^−1022. The C gives the same [T].
  - `fixed_width` 0.1 3 = (100, −3), which is roundAt(v, sigPlace v 3) = 100 at k = −3.
  - `fixed_width` 9.5 1 = (1, 1): after a carry, the digit count stays at n.
  - `dtoa b 0 nd` equals `mode0_ref b` on 0.1, the tie and 5e−324.
- **Ask.**
  - What about negative patterns? `ShortCorrect` says nothing about them. The sign is the router's job, and `DtoaMode0Correct` covers every b < 2^64.
  - Why stop at 18 digits? Longer requests are covered end to end by `DtoaMode2Correct` and `DtoaMode3Correct`, whatever path the router takes (D-16).
  - Why every nd in mode 0? Mode 0 ignores it.
  - Does any of this say something about the C? No (Spec.lean's header, and the README's trust base).

### §7b. Parsing: `ParseCorrect` (PR 4 only)

- **Says.** For 1 ≤ d < 2^64 and any p, `parse d p` is either `none` or a pattern b with b < 2^63, `expField b < 2047`, `0 < mant b` and `rnd64 (d · 10^p) = some (magnitude b)`: a positive, finite, nonzero double, the one nearest d · 10^p, ties to even (D-40).
- **Proven as** `parse_digits_correct : ParseCorrect parse_digits` (ParseProof.lean), on `uscale_correct_parse` (FastParse.lean).
- **Example [L].** Evaluated before the proof (D-40):
  - `parse_digits 1 (-1)` is 0.1's pattern, 0x3FB999999999999A, as Python's `float("1e-1")`;
  - `parse_digits 9007199254740993 0` is 2^53's pattern: the tie goes to the even significand;
  - `parse_digits 17976931348623158 292` is DBL_MAX's, and `parse_digits 18446744073709551615 320` is `none`, since it rounds to infinity;
  - `parse_digits 22250738585072014 (-324)` is `none`: p is outside the table, so Gay's code parses 2^−1022.
- **Ask.**
  - What stops a parser that always says `none` from meeting it? Nothing: the statement is about answers only. How often the C answers is measured (parsecheck's bins), not proven.
  - Why `0 < mant b`? The C declines results that round to 0, so that dtoa.c keeps the sign of zero and its own handling.
  - Does it say anything about the syntax, `*se` or `errno`? No: those stay Gay's (Spec.lean's header).

### §8. SpecRef.lean, briefly

Read its header, `mode0_try`, `mode0_search`, `mode2_ref` and `mode3_ref`, and the statements of `mode0_ref_spec`, `mode0Spec_iff`, `rt_seventeen` and `no_tie`. The proofs can wait.
- **Why two candidates are enough.** At L digits, `mode0_try` looks only at a · 10^k and (a + 1) · 10^k, with a = ⌊v / 10^k⌋. These are the nearest numbers with at most L digits on each side of v (`le_cand`, `cand_le`). The round trip set is an interval (`rnd64_convex`), so if neither reads back, nothing with L digits or fewer does.
- **Why `no_tie` is needed.** `mode0_try` breaks a tie by the parity of the count a, but `IsShortest` uses the parity of d after its zeros are stripped. The two disagree only for a tie between 9 and 10 at L = 1: 10 is even, but it strips to d = 1, which is odd. `no_tie` proves that this tie never happens for a double (`isShortest_of_choice`'s comment).

## Part 2: PR 1's C

Get the files with `python3 tools/pr1_core.py build/pr1/Python`. It writes four files:
- `uscale.c`: 20 functions, each byte-identical to `c/uscale.c`'s ([D-24](DECISIONS.md#d-24--2026-11-28--pr-1s-file-is-cut-from-c-by-a-script));
- `uscale.h`: the one entry point;
- `uscale_mul.h`: two inline functions;
- `uscale_pow10.h`: the table, packed (every 16th entry, 5^r, and a 2-bit correction per entry; [D-27](DECISIONS.md#d-27--2026-11-28--a-packed-table-of-powers-of-ten)), generated and never edited.

The change to `dtoa.c` is in `tools/dtoa_router.patch`.

Read each function next to its twin. Its comment names the twin, and `grep -n "Lean twin:" build/pr1/Python/uscale.c` lists them all. The twin check runs the C against the twins on the same inputs ([ARCHITECTURE.md](ARCHITECTURE.md#the-link-between-lean-and-c), `make -C harness twins`).

Keep two things from `uscale.c`'s header in mind. The twins compute on ℕ and ℤ, and the C on `uint64_t` and `int`; each comment gives the range where the two agree. And the twins' `/` on ℤ is floor division, while C's truncates.

### 2.1 Helpers

**`floor_div_pow2(x, k)`**: ⌊x / 2^k⌋ for an `int` x, 0 ≤ k ≤ 30.
- Twin: `x / 2 ^ k` on ℤ (Logs.lean). Theorem: `ediv_two_pow_eq_floor`.
- Easy to get wrong: floor, not truncation. [H] gives floor_div_pow2(−1, 2) = −1, but C's −1 / 4 = 0. With truncation, log10_pow2(−56) would be −16, not −17, so 0.1 would get p = 16 instead of 17 (trace 1). k ≤ 30 because 1 << 31 overflows an `int`.

**`bit_length64(m)`**: the number of bits of m, and 0 for 0.
- Twin: Mathlib's `Nat.size`. No theorem is needed: the proofs use `Nat.size` itself.
- Easy to get wrong: the length versus the index of the top bit. The last line adds the remaining bit. [H] gives 0 for 0, 1 for 1, 12 for 0x800 and 64 for 2^63.

**`uscale_mul64(a, b, &lo)` and `uscale_mul64_portable`** (`uscale_mul.h`): the exact 128-bit product, as its high and low words.
- Twin: `Uscale.uscale_mul64` = (a·b / 2^64, a·b % 2^64). No theorem: `tests/mul_test.c` checks the C against an independent product.
- Easy to get wrong: the middle sum in the portable path. It adds three terms below 2^32 each, so it stays below 3 · 2^32 and cannot overflow. [H]: on the call traced in 2.10, both paths give hi `0x7083fdcc657e99c0` and lo `0x87c17f2daf460000`.

### 2.2 Cox's logarithms

**`log10_pow2(x)`** = ⌊x · log₁₀ 2⌋ = floor(x · 78913 / 2^18).
- Twin: `Uscale.log10_pow2`. Theorem: `log10_pow2_eq`, for |x| ≤ 1650.
- Easy to get wrong: the floor of a negative number (2.1). The comment allows x in [−1074, 1023], so |x · 78913| < 2^27 fits an `int`. Short itself passes e + z in [−1074, 971]: [T] gives −1074 for 5e−324 and 971 for DBL_MAX. [H] gives log10_pow2(−1074) = −324 and log10_pow2(971) = 292.

**`log2_pow10(p)`** = ⌊p · log₂ 10⌋ = floor(p · 108853 / 2^15).
- Twin: `Uscale.log2_pow10`. Theorems: `log2_pow10_eq`, for |p| ≤ 642, and `pe_eq_log2_pow10`, pe p = log2_pow10 p − 127.
- Easy to get wrong: it replaces a table of pe ([D-18](DECISIONS.md#d-18--2026-11-27--the-tables-c-form-and-pe-from-a-formula)), and an error of one would double or halve every result. [H] gives 56 for 17, −4 for −1 and −1329 for −400. [X] checks 2^lp ≤ 10^p < 2^(lp+1) for the five p traced below.

**`skewed(e)`** = ⌊log₁₀(¾ · 2^e)⌋ = floor((e · 631305 − 261663) / 2^21).
- Twin: `Uscale.skewed`. Theorem: `skewed_eq`, for |e| ≤ 2936.
- Easy to get wrong: using `log10_pow2` instead at a power of two.
  - [E]: the two differ at 256 of the 2,046 exponents in [−1074, 971].
  - [H]: skewed(−52) = log10_pow2(−52) = −16, but skewed(−1023) = −309 while log10_pow2(−1023) = −308.
  - x = 2^−971 hits that exponent. [T]: it takes the skew branch with p = 309. [E]: its footprint then scales to 8.344, in [1, 10). With p = 308 it would scale to 0.834, and the window could miss every integer.

### 2.3 `unpack64(b, &m, &e)`

- Computes |x| = m · 2^e with 2^63 ≤ m < 2^64.
  - For a normal x, m = 2^63 | frac << 11 and e = (E − 1) − 1085, where E is the exponent field.
  - For a subnormal x, m = frac << 11 is shifted left by s = 64 − bit_length64(m), and e = −1085 − s.
- Twin: `Uscale.unpack64`. Theorems: `unpack64_correct`, `unpack64_normal`, `unpack64_subnormal`.
- Easy to get wrong:
  - the E − 1, because exponent fields 0 and 1 share a scale;
  - b = 0, which must never reach it: s would be 64, and `m << 64` is undefined in C (the twin returns 0).
- [H]:
  - 1.0 gives (2^63, −63), and 2^−1022 gives (2^63, −1085);
  - the largest subnormal, `0x000fffffffffffff`, gives (`0xfffffffffffff000`, −1086), with s = 1;
  - 5e−324 gives (2^63, −1137), with s = 52.

### 2.4 The scaler and `uscale`

**`struct uscale_pm`, `pow10_entry(p, lp)`**: the table entry for 10^p, rebuilt from the packed header (D-27), as {hi, lo} with pm = hi · 2^64 − lo ≈ 10^p / 2^pe and pe = lp − 127.
- Twin: `Uscale.pow10_entry`, with `pow10_rebuild` and `fixRead` (PackedTable.lean). Theorem: `pow10_entry_eq`, a kernel check that the twin gives {pmHi p, pmLo p} for all 650 p in [−308, 341]; `packShift_range`, every shift count in [0, 63]. The table's twins are `pmHi` and `pmLo` (FastTable.lean).
- **0 ≤ p ≤ 27:** hi = 5^p << (63 − (lp − p)) and lo = 0. 10^p = 5^p · 2^p with 5^p < 2^63, so pm is a multiple of 2^64. [X] p = 17: lp = 56, so 5^17 << 24 = `0xb1a2bc2ec5000000`.
- **Otherwise:** i = p + 308 = 16q + r. Take the base entry pm(p − r), multiply by 5^r into 192 bits (w2, w1, w0), shift right by t = lp − lp(p − r) − r, then add the 2-bit correction c and subtract 1. hi is the high word, plus 1 unless the low word is 0; lo is minus the low word, mod 2^64. [X] p = 241 (the entry 2.10 uses): base p = 236, r = 5, t = 12, c = 2:

  | | Value |
  |---|---|
  | base pm(236) | `0xfb9b7cd9a4a7443c` `0x169840ef017da3b2` |
  | × 5^5 | `0xbff` `0x610b0cc6edd3f17f` `0xd090a58d32af3bda` |
  | >> 12, + c − 1 | `0xbff610b0cc6edd3f` `0x17fd090a58d32af4`, which is pm(241) |
  | {hi, lo} | `0xbff610b0cc6edd40`, `0xe802f6f5a72cd50c`, table[241] in 2.10 |

  [X] p = −1: base p = −4, r = 3, t = 7, c = 1, giving hi = `0xcccccccccccccccd`, lo = `0x3333333333333333`, that is, pm = ⌈2^131 / 10⌉.
- Easy to get wrong:
  - the shift by t: `w2 << (63 - t) << 1`, two steps, because a shift by 64 is undefined when t = 0. t = 0 happens only for r = 0 (a base itself, p < 0 or p > 27).
  - the correction: c − 1 is added as a 128-bit number, so c = 0 subtracts 1 and borrows from hi when the low word is 0. `hi += (lo < fix) - (fix >> 63)` does that carry and borrow in one line.
  - the corrections are 0, 1 or 2, never 3: 12, 331 and 279 of the 622 rebuilt entries [X].

**`struct uscale_scaler`, `prescale(e, p, lp)`**: takes the entry from `pow10_entry` and sets the shift s = −(e + lp + 3).
- Twin: `Uscale.Scaler`, `Uscale.prescale`. Theorem: `uscale_correct_of_shiftOk`, with `pow10_entry_eq` for the entry.
- Easy to get wrong:
  - the minus sign: pm = hi · 2^64 − lo, with hi rounded up. D-18 replaced M2's hi · 2^64 + lo;
  - the index, p − USCALE_POW10_MIN = p + 308.
- [X]: for p = 17, 1, 16, 241 and −1, hi · 2^64 − lo = ⌈10^p / 2^pe⌉. For 17, 1 and 16, 10^p / 2^pe is an integer, so lo = 0.
- What s means. Let P = x · pm, the exact 192-bit product, and N = s + 129. Then z = x · 2^e · 10^p ≈ P / 2^(N+1). [X] confirms this on every traced call: bit N of P is z's ½ bit, and bit N − 1 is its ¼ bit. hi, the top word of x · c.hi · 2^64, is P's top word or one more (the borrow below), so hi >> s keeps P's bits from N − 1 up.

**`uscale(x, c)`**: ⟨x · 2^e · 10^p⟩, the unrounded value 4 · ⌊z⌋ + 2 · (½ bit) + sticky.
- Twin: `Uscale.uscale`. Theorem: `uscale_correct_of_shiftOk`, for 2^62 ≤ x < 2^64, 2^9 | x, −308 ≤ p ≤ 341 (the table's range) and 1 ≤ s ≤ 63. FastRange.lean checks, for every e, that Short's p and s are in range (`short_shiftOk_normal`, `_skewed`, `_subnormal`).
- **The fast path.** If the low s bits of hi are not all zero, it returns hi >> s | 1. Those bits lie below the ½ bit. The x · lo it skips can lower hi by at most 1, which leaves hi >> s unchanged, and the bits below stay nonzero (Fast.lean's header, `word_core`).
- **The fix-up.** Otherwise it takes mid2, the high word of x · lo, borrows 1 from hi when mid < mid2, and sets sticky = (mid − mid2 > 1).
- Easy to get wrong:
  - `> 1`, not `!= 0`. The fix-up drops the borrow out of the low word, so mid − mid2 = 1 can mean a true middle of 0. That is D-18's finding (2.10).
  - The range of s: the mask uses `c.s & 63`, and s must be in [1, 63], since s = 64 would be an undefined shift.
- **The inputs reach the edges of the theorem's hypotheses.** [T]: Short's mn is exactly 2^62 for 5e−324 (`0x4000000000000000`). A skewed mn has only 9 zero bits at the bottom (1.0: `0x7ffffffffffffe00`), the least that 2^9 | x allows.

### 2.5 Unrounded numbers

**`u_floor`, `u_round`, `u_ceil`**: ⌊z⌋, z rounded half to even, and ⌈z⌉, from u = ⟨z⟩.
- Twins: `Uscale.u_floor`, `u_round`, `u_ceil`. Theorems: `u_floor_unrounded`, `u_round_unrounded`, `u_ceil_unrounded`.
- [H]:
  - u = 28 (z = 7 exactly) gives 7, 7 and 7;
  - u = 29 (7 < z < 7.5) gives floor 7, ceil 8 and round 7;
  - u = 30 (z = 7.5) rounds to 8, and u = 26 (z = 6.5) rounds to 6, where rounding half up would give 7.
- Easy to get wrong: `u_round`'s tie rule. It adds bit 2 of u, the parity of ⌊z⌋, so an exact half goes to the even neighbour. This is where mode 0's tie rule lives (trace 2). Every u here is below 2^63 (s ≥ 1), so u + 3 cannot wrap.

**`u_nudge(u, delta)`**: u + delta, for delta in {−1, 0, 1}, with 0 − 1 giving 0.
- Twin: `Uscale.u_nudge`, ((u : ℤ) + δ).toNat. Theorems: `u_ceil_nudge_unrounded`, `u_floor_nudge_unrounded`.
- Easy to get wrong: what it is for. It moves an exact endpoint out of the window. [H]: at z = 7 exactly, u_ceil(u_nudge(28, +1)) = 8 and u_floor(u_nudge(28, −1)) = 6. Short nudges only when m is odd, that is, when the round trip interval is open. And u_nudge(0, −1) = 0, as in the twin, where Go would wrap.

### 2.6 `trim_step(n, xp)`, `trim_zeros(x, p)`

- Computes x · 10^p with its trailing zeros removed. It cuts one zero or returns, then cuts 8, 4, 2 and 1, so at most 16 zeros.
- The test for one cut of n zeros ([D-37](DECISIONS.md#d-37--2026-11-28--trim_zeros-tests-divisibility-by-an-inverse)): q is d · 5^−n mod 2^64, rotated right by n. 10^n divides d exactly when q ≤ (2^64 − 1) / 10^n, and q is then d / 10^n. The two constants are `uscale_inv5[n]` and `uscale_div10[n]`.
- Twins: `Uscale.trim_step_word`, `trim_zeros_word` (TrimWord.lean). Theorems:
  - `trim_test`, the test, for n = 1, 2, 4, 8 and x < 2^64;
  - `trim_step_word_eq`, `trim_zeros_word_eq`: the twins equal `trim_step` and `trim_zeros` (UnroundedOps.lean) below 2^64;
  - so `trim_step_spec` holds, and `trim_zeros_spec` for 0 < x with fewer than 17 trailing zeros.
- [H]:
  - trim_zeros(10^15, −16) = (1, −1), as in trace 1;
  - trim_zeros(1230000, 3) = (123, 7). The first cut: 1230000 · 5^−1 mod 2^64 is 246000, which rotates to 123000, so (123000, 4). The cuts of 8 and 4 fail: their q are 0x78a5f84cad57bc7f and 0x833333333333333f, above the bounds. The cut of 2: 123000 · 5^−2 is 4920, which rotates to 1230. The cut of 1 gives 123;
  - trim_step(1, (15, 0)) keeps 15: 15 · 5^−1 is 3, which is odd, so the rotation puts its low bit at the top, 2^63 + 1;
  - trim_zeros(10^16, 0) = (1, 16), and outside the precondition trim_zeros(10^17, 0) gives (10, 16).
- Easy to get wrong:
  - the precondition. Short passes dmax / 10, with dmax < 10^18 (the window facts in Short.lean's header), so there are at most 16 zeros;
  - the rotation, `m >> n | m << (64 - n)`, with 1 ≤ n ≤ 8, so both shifts are defined;
  - the tables have nine entries, indexed by n. Only 1, 2, 4 and 8 are read, and the others are 0.

### 2.7 `digit_string(d, buf)`, `dtoa_digits(r, buf, &decpt)`

**`digit_string`**: the decimal digits of d, NUL-terminated. It returns how many there are. It writes them two per division by 100, from the end of a local 20-byte array, then copies them ([D-32](DECISIONS.md#d-32--2026-11-28--digit_string-writes-two-digits-per-step)).
- Twin: `Uscale.digit_string` (Digits.lean), the list of characters from p to the end of the array. Theorems: `digit_string_eq`, which gives `digitString d` from Spec.lean and `ndigits d`; `digit_string_length_le`, at most 20 characters for d < 2^64.
- [H]: 1230 ≥ 100, so the loop takes q = 12 and r = 30, with tens = (30 · 103) >> 10 = 3, and writes "30". Then d = 12 is at least 10, and the tail writes "12" before it. n = 4, and "1230" is copied. 0 writes nothing: "" and 0.
- Easy to get wrong:
  - the buffer needs ndigits d + 1 bytes, for the NUL. d = 0 gives "", which Short never returns;
  - (r · 103) >> 10 is r / 10 only for r < 100 (`pair_tens_eq`);
  - the array: 2^64 − 1 has 20 digits, so 20 bytes are enough, with no NUL in it (`digit_string_length_le`).

**`dtoa_digits`**: the digits of r.d, and decpt = r.k + n.
- Twin: `Uscale.dtoa_digits` (Router23.lean). Theorem: `encodes_digits`.
- [H]: (123, −2) gives "123" with decpt 1, since 1.23 = 0.123 × 10^1.
- Easy to get wrong: decpt is counted from the left of the digits, so it is k + n, not k.

### 2.8 `short_digits(b)`

Read it next to its twin in Twins.lean: they match line by line. Then read Short.lean's header, which makes Cox's prose precise and lists three departures from it. Then read the traces in 2.9.
- Computes Cox's Short: (d, k) such that d · 10^k is `IsShortest` for |x|.
- Twin: `Uscale.short_digits`. Theorem: `short_correct`.
- The steps:
  1. unpack, then decide `skew`;
  2. compute z, p, mn, mx and odd;
  3. call `prescale`, then compute dmin and dmax;
  4. take one of three branches.
- How p is chosen. The footprint is the width of the round trip interval: one ulp, 2^(e+z), or ¾ ulp when skewed. p makes the scaled footprint lie in [1, 10). So the window [dmin, dmax] holds at least one integer and at most one multiple of 10.
- The three branches:
  1. A multiple of 10 lies in the window: return dmax / 10, one digit shorter, through `trim_zeros`.
  2. Otherwise, if the window holds two integers or more, round x · 10^p itself, ties to even.
  3. Otherwise dmin = dmax, the only integer (Short.lean proves dmin ≤ dmax).
- Easy to get wrong:
  - **`skew` excludes 2^−1022.** There e = −1085 = min_exp, and the neighbour below, the largest subnormal, is at the same spacing (`isSkewed`, Interval.lean). [T]: 2^−1022 has skew 0, but 1.0 and 2^−971 have skew 1.
  - **z for a subnormal** is 11 + (−1085 − e), that is, 11 plus `unpack64`'s shift. [T]: z = 12 for the largest subnormal and 63 for 5e−324.
  - **The nudges follow odd**, because the interval is closed iff m is even.
  - **Branch 1 is not only "one digit fewer".** For 2 · 2^−1074 the window reaches below 10, and Short.lean's header explains why the result is still right (the third departure from Cox). [T]: dmin = 8, dmax = 12, branch 1, output ("1", decpt −322), equal to [D].

### 2.9 Three traces of `short_digits`

All three come from [T]: `build/review_guide/trace_short 0.1 1125899906842624.25 1.0`, saved in `trace.out`. Exact values of z are from [X], and the scaled footprints from [E].

**Trace 1: x = 0.1.** Branch 1, shortened to one digit.

| Step | Value | Why |
|---|---|---|
| bits | `0x3fb999999999999a` | |
| unpack64 | m = `0xccccccccccccd000`, e = −67 | normal: 2^63 \| frac << 11; e = (1019 − 1) − 1085 |
| skew | 0 | m ≠ 2^63 |
| z, m >> z, e + z | 11, 7205759403792794, −56 | m >> z is §1's mant, and 2^(e+z) is one ulp, 2^expo |
| p | 17 | −log10_pow2(−56); [E] log₁₀ 2^−56 = −16.8577, and the scaled footprint 10^17 · 2^−56 = 1.3878 |
| mn, mx | m − 2^10, m + 2^10 | the midpoints to the neighbours, half an ulp, 2^(z−1), each side |
| odd | 0 | 7205759403792794 is even: the interval is closed, so no nudge |
| lp, s | 56, 8 | lp = log2_pow10(17); s = −(−67 + 56 + 3) |
| table[17] | hi = `0xb1a2bc2ec5000000`, lo = 0 | 10^17 / 2^pe is an integer [X] |
| uscale(mn) | 39999999999999999: ⌊z⌋ 9999999999999999, ½ bit 1, sticky 1 | z = 9999999999999999.861…; fast path, the low 8 bits of hi are `0x71` |
| uscale(mx) | 40000000000000005: ⌊z⌋ 10000000000000001, ½ bit 0, sticky 1 | z = 10000000000000001.249…; fast path |
| dmin | 10000000000000000 | ⌈9999999999999999.86…⌉ |
| dmax | 10000000000000001 | ⌊10000000000000001.25…⌋ |
| dmax / 10 · 10 | 10000000000000000 ≥ dmin | a multiple of 10 lies in the window, so 16 digits are enough |
| branch | 1: trim_zeros(10^15, −16) | the 16-digit candidate is 10^15 · 10^−16 |
| (d, k) | (1, −1) | trim_zeros removes 15 zeros |
| output | "1", decpt 0 | equals [D] and [L]; [P] `repr` is `0.1` |

**Trace 2: x = 2^50 + 0.25 = 1125899906842624.25.** Branch 2, SPEC_01's tie.

| Step | Value | Why |
|---|---|---|
| bits | `0x4310000000000001` | |
| unpack64 | m = `0x8000000000000800`, e = −13 | the significand is 2^52 + 1 |
| skew | 0 | m ≠ 2^63, because its low bit is set |
| z, e + z | 11, −2 | one ulp is 2^−2 = 0.25 |
| p | 1 | −log10_pow2(−2); [E] log₁₀ 2^−2 = −0.6021, and the scaled footprint is 2.5 |
| mn, mx | m − 2^10, m + 2^10 | x − 0.125 and x + 0.125 |
| odd | 1 | 2^52 + 1 is odd: the interval is open |
| lp, s | 3, 7 | |
| table[1] | hi = `0xa000000000000000`, lo = 0 | 10 · 2^60, exact [X] |
| uscale(mn) | 45035996273704965: ⌊z⌋ 11258999068426241, ½ bit 0, sticky 1 | z = …241.25 exactly. The fix-up runs, because the low 7 bits of hi are 0, and mid = mid2 = 0. The sticky 1 is bit N − 1 of P, the ¼ bit, which hi >> s places in the sticky position [X] |
| uscale(mx) | 45035996273704975: ⌊z⌋ …243, ½ bit 1, sticky 1 | z = …243.75 |
| dmin | 11258999068426242 | nudged by +1 (odd), then the ceiling |
| dmax | 11258999068426243 | nudged by −1, then the floor |
| dmax / 10 · 10 | 11258999068426240 < dmin | no 16-digit candidate |
| branch | 2: dmin < dmax | two 17-digit candidates, …242 and …243 |
| uscale(m) | 45035996273704970: ⌊z⌋ …242, ½ bit 1, sticky 0 | z = 11258999068426242.5 exactly: a tie |
| u_round | 11258999068426242 | ⌊z⌋ is even, so the half rounds down: `IsShortest.tie_even` |
| (d, k) | (11258999068426242, −1) | |
| output | "11258999068426242", decpt 16 | equals [D] and `mode0_ref` [L]; [P] `repr` is `1125899906842624.2` |

**Trace 3: x = 1.0.** A power of two, so it takes the skew branch.

| Step | Value | Why |
|---|---|---|
| bits | `0x3ff0000000000000` | |
| unpack64 | m = 2^63, e = −63 | |
| skew | 1 | m = 2^63 and e = −63 > −1085 |
| z, e + z | 11, −52 | |
| p | 16 | −skewed(−52). [E]: the footprint is ¾ · 2^−52, log₁₀ −15.7785, scaled 1.6653. Here log10_pow2 gives the same −16 [H] |
| mn | m − 2^9 = `0x7ffffffffffffe00` | the gap below is half the gap above, so a quarter ulp |
| mx | m + 2^10 | half an ulp above |
| odd | 0 | the significand 2^52 is even: the interval is closed |
| lp, s | 53, 7 | |
| table[16] | hi = `0x8e1bc9bf04000000`, lo = 0 | exact [X] |
| uscale(mn) | 39999999999999997: ⌊z⌋ 9999999999999999, ½ bit 0, sticky 1 | z = 9999999999999999.44…; fast path (`0x63`) |
| uscale(mx) | 40000000000000005: ⌊z⌋ 10000000000000001, ½ bit 0, sticky 1 | z = 10000000000000001.11…; fast path (`0x38`) |
| dmin, dmax | 10^16, 10^16 + 1 | |
| branch | 1: trim_zeros(10^15, −15) | |
| (d, k) | (1, 0) | |
| output | "1", decpt 1 | equals [D]; [P] `repr` is `1.0` |

**Other edges, briefly** ([T], `trace_more.out`; every output equals [D]):

| x | m, e | skew | z | p | s | dmin, dmax | branch | (d, k) |
|---|---|---|---|---|---|---|---|---|
| 5e−324 = 2^−1074 | 2^63, −1137 | 0 | 63 | 324 | 58 | 3, 7 | 2 | (5, −324) |
| 2 · 2^−1074 | 2^63, −1136 | 0 | 62 | 324 | 57 | 8, 12 | 1 | (1, −323) |
| 2^−1022 | 2^63, −1085 | 0, since e = min_exp | 11 | 324 | 6 | …012, …016 | 2 | (22250738585072014, −324) |
| 2^−971 | 2^63, −1034 | 1 | 11 | 309 | 5 | …317, …325 | 1 | (5010420900022432, −308) |

### 2.10 One `uscale` call, word by word

The call is `uscale(m)` in branch 2 for x = 3.1670323470761626e−225 (`0x1152c1a2c1229bb7`). [F] found it among calls that take the fix-up with lo ≠ 0 and a borrow. [T] prints it, and [X] checks it exactly.

| | Value |
|---|---|
| x = m | `0x960d160914ddb800` |
| e, p, lp, s, N = s + 129 | −809, 241, 800, 6, 135 |
| table[241] | hi = `0xbff610b0cc6edd40`, lo = `0xe802f6f5a72cd50c` |
| x · c.hi | hi = `0x7083fdcc657e99c0`, mid = `0x87c17f2daf460000` |
| low 6 bits of hi | 0, so the fix-up runs |
| x · c.lo | mid2 = `0x87fd98d2f6aab9b9`; lo2 = `0x191fe7ed147ca000` is not used |
| borrow | mid < mid2, so hi becomes `0x7083fdcc657e99bf` |
| sticky | mid − mid2 mod 2^64 = `0xffc3e65ab89b4647` > 1, so sticky = 1 |
| result | (hi − 1) >> 6 \| 1 = 126681293883046503: ⌊z⌋ 31670323470761625, ½ bit 1, sticky 1 |
| exact [X] | P = x · pm has top word `0x7083fdcc657e99bf`, the borrowed hi, and middle word `0xffc3e65ab89b4646`. ⟨z⟩ equals the result. R = P mod 2^135 ≈ 2^134.00 |

The C's mid − mid2 ends in `4647`, but the exact middle word ends in `4646`. The difference is the borrow out of the low word, which the fix-up drops.

**What D-18 found** ([D-18](DECISIONS.md#d-18--2026-11-27--the-tables-c-form-and-pe-from-a-formula), last point). The fix-up is not a full 192-bit subtraction: it drops that low borrow, and it reads mid − mid2 = 1 as "no sticky". Both shortcuts are harmless only if R = x · pm mod 2^N is not exactly 2^64 and stays at least 2^64 below 2^N, that is, R ≤ 2^N − 2^64. Cox's Theorem 1 bounds R from below only. The upper bound is new: the kernel check `checkFast` covers it for 28 ≤ |p| ≤ 400, and `lowR_spacing` for |p| ≤ 27. In the call above, R + 2^64 ≤ 2^N holds with a margin of about 2^134 [X].

**The other shortcut, seen once** ([T], [X]). For x = 3.295177171467615e+17 (`0x43924aba78b6ebe4`), the call uscale(mn) at p = −1 gives mid − mid2 = 1, which the code reads as not sticky. The result is exact (z = 32951771714676144), and R = `0x1d445d8df1796c00` < 2^64. So the 1 was the dropped low borrow, and "no sticky" is right. It would be wrong only at R = 2^64 exactly, which D-18's conditions exclude.

**How often** ([F], [E]). Over 20,000,000 random bit patterns, `short_digits` made 49,133,674 `uscale` calls:
- 1.43% took the fix-up;
- 1.08% took it with lo ≠ 0;
- 0.39% borrowed;
- 0.036% had mid − mid2 ≤ 1.

The fix-up is rare, but it is not dead code.

### 2.11 `uscale_dtoa_short(x, buf, &decpt)`, and the change to dtoa.c

**`uscale_dtoa_short`**: the entry point. It reads the bits with `memcpy`, then calls `short_digits` and `dtoa_digits`.
- Twin: the finite nonzero case of `dtoa_mode0` (Router.lean). Theorem: `dtoa_mode0_correct`.
- Easy to get wrong: the precondition. x must be positive, finite and nonzero, and only `assert`s check that. The caller guarantees it: dtoa.c clears the sign and returns Infinity, NaN and zero before the new code (dtoa.c:2251–2272 at the baseline).

**The dtoa.c hunk** (15 lines, `tools/dtoa_router.patch`).
- It adds `#include "uscale.h"`.
- After the quick returns, mode 0 allocates its result with `rv_alloc(USCALE_SHORT_BUFSIZE - 1)`, returns NULL if that fails, and has `uscale_dtoa_short` write the digits into it. It sets `*rve` to the NUL, as `nrv_alloc` does. So `_Py_dg_freedtoa` still works (SPEC_05), and no copy is made ([D-33](DECISIONS.md#d-33--2026-11-28--mode-0-writes-its-digits-in-place)).
- Easy to get wrong: `rv_alloc(i)` has room for i + 1 bytes, so `USCALE_SHORT_BUFSIZE - 1` gives the 18 bytes uscale.h asks for. It takes the same `Balloc(0)` block that `nrv_alloc` took for 1 to 17 digits: `struct Bigint` is 32 bytes on 64-bit builds, so every i ≤ 27 gives k = 0, and 24 bytes on 32-bit ones, so every i ≤ 19 does.
- **Ask.** Why is there no fallback to Gay's code? `uscale_dtoa_short` has no failure return: uscale.h says "It never fails for such an x", and the function returns `dtoa_digits`' digit count. Earlier versions kept a dead `if (n >= 0)` fallback; [D-26](DECISIONS.md#d-26--2026-11-28--no-mode-0-fallback-in-pr-1) removed it from PR 1. Modes 2 and 3 keep theirs in PR 2, until PR 3.

## Part 3: Checklist

Answer each without notes before PR 1 goes up.

| # | Question | Where the answer is |
|---|---|---|
| 1 | What does rnd64 return at 2^1024 − 2^970, and why? | Part 1 §2; Spec.lean, `rnd64`'s comment; D-16 |
| 2 | Why is expo −1074 for both expField 0 and 1? Where does the C use the same fact? | Part 1 §1; 2.3 (the E − 1) |
| 3 | State IsShortest's five conditions. Which control shows that the tie rule matters, and which that "closest" does? | Part 1 §3; STATUS.md, "M1 is done" |
| 4 | Why does IsShortest need "no trailing zero"? | D-16; `isShortest_unique` (Rnd64.lean) |
| 5 | How do we know Mode0Spec has exactly one solution, and that 17 digits suffice? | `mode0Spec_iff`, `rt_seventeen` (SpecRef.lean); Part 1 §8 |
| 6 | What is the decpt of an empty mode 3 result, and why does clampNdigits exist? | Part 1 §6; SPEC.md, SPEC_03 (gh-158446); D-20 |
| 7 | What do the statements not cover? What is proven about the C? | Spec.lean's header; README, trust base; ARCHITECTURE.md, "The link between Lean and C" |
| 8 | Why does floor_div_pow2 exist? What would truncation do to 0.1? | 2.1 |
| 9 | What is ⟨z⟩, and how do u_floor, u_ceil and u_round read it? Why is u_round half to even? | 2.5; trace 2; UnroundedOps.lean |
| 10 | How does Short pick p? Why must the scaled footprint lie in [1, 10)? | 2.8; trace 1; Short.lean's header |
| 11 | What does odd change, and when is the round trip interval closed? | 2.5 (u_nudge); trace 2; SPEC.md, SPEC_01 |
| 12 | Why do powers of two use skewed() and m − 2^(z−2)? Why is 2^−1022 not skewed? | 2.2; 2.8; trace 3; `isSkewed` (Interval.lean) |
| 13 | Explain short_digits' three branches. Why does branch 1 need trim_zeros? | 2.8; traces 1 and 3; `trim_zeros_spec` |
| 14 | In uscale, why can the fast path skip x · lo? What does the fix-up need that Cox's Theorem 1 does not give? | 2.4; 2.10; D-18; Fast.lean's header |
| 15 | Why is the table in the form hi · 2^64 − lo, and how is it known to be right? How is pe computed? | 2.4; D-18; PROOF.md, "The table"; `pe_eq_log2_pow10` |
| 15b | How does `pow10_entry` rebuild an entry from one in 16, and how is it known that every rebuilt entry is right? Why is 0 ≤ p ≤ 27 a separate path? | 2.4; D-27; `pow10_entry_eq`, `fixRead_eq` (PackedTable.lean) |
| 16 | Which multiply runs on a 32-bit build or MSVC, and how is it tested? | 2.1; ARCHITECTURE.md, "The 64 × 128 multiply"; TESTING.md |
| 17 | Why does PR 1 have no fallback to Gay's code, while PR 2 keeps one for modes 2 and 3? | 2.11; D-26 |
| 18 | How is PR 1's uscale.c kept equal to c/uscale.c, which all the tests run? | D-24; `tools/pr1_core.py` |
| 19 | (PR 4) Where does `_Py_dg_strtod` call the new code, and why after Gay's fast path? What does the C decline, and who handles it? | ARCHITECTURE.md, "Parsing"; D-39; D-40 |
| 20 | (PR 4) Why does parsing need a check from above that Cox does not state, and why no `2^9 ∣ x`? | FastParse.lean's header; D-18; D-40 |
| 21 | (PR 4) When ⟨z⟩ is just below 2^55, why do the shifted and unshifted roundings give the same double? | ParseProof.lean, `tail_correct`; D-40 |

## Found while writing this guide

None of these changes a statement or the C's behaviour. All five were fixed on 28 Nov 2026, after this guide was written (commit `4559ab4` and the next one, D-26).
- **A comment in `short_digits`**, in c/uscale.c and in PR 1, says "z = 11, or z = s for a subnormal, 12 <= z <= 63". z is 11 + s, where s is `unpack64`'s shift: 12 for the largest subnormal and 63 for 5e−324 ([T]). The range in the comment fits 11 + s.
- **Fast.lean's header** says "the result's ½ bit is bit N − 1 of P". [X] shows that z ≈ P / 2^(N+1), so the ½ bit is bit N, and bit N − 1 is the ¼ bit, which lands in the sticky position. The theorems state 2 · ⌊P / 2^N⌋ + [R ≥ 2^64], which is right. Only the prose is off by one.
- **The dtoa.c fallback** (2.11): its comment says a negative return means "it did not handle x". uscale.h says it never fails.
- **PR 1's `uscale_mul.h` and `uscale_pow10.h`** are copied unchanged, so their first lines still say `c/uscale_mul.h` and `c/uscale_pow10.h`. They name `tests/mul_test.c` and `tools/export_pow10.sh` without the repository URL that `uscale.c` and `uscale.h` carry.
- **Unrounded.lean** still says the fast `uscale` "will get its own Lean twin … in M2". It has one, in Fast.lean.
