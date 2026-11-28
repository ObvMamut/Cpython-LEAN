# Proof

## Model

Everything is stated over ℤ, ℕ and ℚ, never ℝ. Every quantity is a power of 2 or 10 times an integer, so equality is decidable and no analysis is needed ([D-03](DECISIONS.md#d-03--2026-11-26--integers-and-rationals-never-reals)).

- **binary64.** A positive finite value is m × 2^q, with integers m and q in the IEEE ranges, subnormals included. The usual encoding is 0 < m < 2^53 and −1074 ≤ q ≤ 971, with m ≥ 2^52 unless q = −1074. `Spec.lean` fixes the exact form.
- **Rounding.** We use our own round to nearest, ties to even: rnd₆₄ : ℚ → binary64. It is self-contained rather than taken from FloatSpec, which still has open `sorry`s ([D-02](DECISIONS.md#d-02--2026-11-26--own-binary64-model-not-floatspec)).
  - rnd₆₄ must also say what happens above the largest finite value. Shortest candidates near `DBL_MAX` can round to infinity.
  - Proving that rnd₆₄ agrees with Lean core's `Float.Model` is a stretch goal. It would make the spec harder to dispute.

Cox's unrounded form and the uscale primitive, for x ≥ 0:

$$\langle x \rangle = 2\lfloor 2x \rfloor + [\,2x \notin \mathbb{Z}\,], \qquad \operatorname{uscale}(x, e, p) = \langle x \cdot 2^{e} \cdot 10^{p} \rangle$$

## Main statements

These are the statements in prose. The authoritative versions are in `lean/Uscale/Spec.lean`, which is Claude's draft until the owner reviews it ([D-16](DECISIONS.md#d-16--2026-11-27--the-shape-of-speclean) lists its choices).

**Shortest printing** returns digits d and an exponent k such that:

$$\operatorname{rnd}_{64}(d \cdot 10^{k}) = x, \qquad \operatorname{len}(d) \text{ minimal}, \qquad |d \cdot 10^{k} - x| \text{ minimal among those}$$

**Fixed printing** with n significant digits returns the correctly rounded value, ties to even:

$$d = \operatorname{round}_{\text{even}}\left(x \cdot 10^{\,n - 1 - j}\right), \qquad j = \lfloor \log_{10} x \rfloor$$

A carry to 10^n renormalizes the result.

**Parsing** (PR 4's draft, M7), on a decimal d · 10^p with 1 ≤ d < 2^64, either declines or returns the pattern of the positive finite double

$$\operatorname{rnd}_{64}(d \cdot 10^{p})$$

It says nothing about how often it declines: `_Py_dg_strtod`'s own code handles those inputs.

In `Spec.lean`:

| Prose | Lean |
|---|---|
| rnd₆₄ | `rnd64`, with `quantumExp` and `roundHalfEven` |
| shortest, closest, ties to even | `IsShortest v d k` |
| fixed printing at a decimal place | `roundAt v k`, with `sigPlace` for the n-th significant digit |
| dtoa's output and its contract per mode | `DtoaOut`, `Mode0Spec`, `Mode2Spec`, `Mode3Spec` |
| the statements to prove | `ShortCorrect`, `FixedCorrect`, `DtoaMode0Correct`, `DtoaMode2Correct`, `DtoaMode3Correct`, `ParseCorrect` |

## Writing Spec.lean

1. Claude writes every main statement in `lean/Uscale/Spec.lean` and proves them ([D-15](DECISIONS.md#d-15--2026-11-27--the-owner-hands-the-project-to-claude)). The file stays marked as Claude's draft until the owner has reviewed it. That review comes before any PR (CLAUDE.md rule 1).
2. Before anything is proven, each statement is tried on about 20 concrete floats, and the results are compared with Python's own output. This catches a statement that says less than intended.
   - It needs computable reference definitions next to the statements.
   - Shortest is a bounded search, since no binary64 needs more than 17 digits. The rest is decidable over ℚ. So `#eval` or `decide` can run them.
   - Pick floats that hit the edges: 0.1, 5e-324, `DBL_MAX`, 2^−1022, 1e23, integers near powers of ten, and exact ties for fixed printing, such as 0.125 to 2 places.
3. The open items, all settled in the draft of 27 Nov 2026 (D-16):
   1. **The mode 0 tie rule.** M0 answered it, and `IsShortest` encodes it: the closest shortest decimal, ties to the even last digit, with the round trip interval closed iff m is even. Ties are common, and [SPEC_01](SPEC.md#spec_01-mode-0) lists concrete floats to try.
   2. **The router and the output encoding.** The theorem map proves the printers, but nothing in it proves the dispatch from `(x, mode, ndigits)` to `(digits, decpt)`. That dispatch covers:
      - computing j and n;
      - the n ≤ 0 case of mode 3;
      - the carry;
      - stripping trailing zeros.

      Without it, the headline claim about the fixed printers is not covered end to end. `Spec.lean` therefore has one statement per mode, in the terms of SPEC_01 to SPEC_04: `DtoaMode0Correct`, `DtoaMode2Correct` and `DtoaMode3Correct`, proven as `dtoa_mode0_correct` and so on.
   3. **rnd₆₄ above the largest finite value.** A result of 2^1024 or more is infinity, as IEEE 754 says. The midpoint above DBL_MAX, 2^1024 − 2^970, rounds up, because DBL_MAX has an odd significand.

## Theorem map

The estimates are in evenings of about 3 hours. They are guesses until M1 calibrates them. Fill in *Actual* as each theorem closes.

| Lean theorem | Source in Cox | Kind | Estimate | Actual | Status |
|---|---|---|---|---|---|
| `scaleR_correct` | Lemma 1 | deductive, algebra | 2 | under ½, with Lemma 2 | proven 27 Nov 2026 |
| `scale_correct_of_fields` | Lemma 2 | deductive | 2 | (with Lemma 1) | proven 27 Nov 2026 |
| `scale_exact` | Lemma 3 | deductive | 3 | M2, see the note | proven 27 Nov 2026 |
| `scale_inexact_mid` | Lemmas 4 to 6 (the carry is at most 1, the middle is at least 2). Lemma 4 is `scale_of_middle_ne_zero`. | deductive | 6 | M2 | proven 27 Nov 2026 |
| `small_pos_pow` | Lemma 7: p from 0 to 27, uses 5^p < 2^63 | deductive | 3 | M2 | proven 27 Nov 2026 |
| `small_neg_pow` | Lemma 8: p from −27 to −1 | deductive | 4 | M2 | proven 27 Nov 2026 |
| `modfirst_correct` | Cox's Euclid-like search for the least x with x × c mod m in a range | number theory, the hardest lemma | 6 to 10 | M2 | proven 27 Nov 2026 |
| `large_pow_print`, `large_pow_parse` | the per-entry check for p from 28 to 400 in absolute value | computation through modfirst | 3, plus kernel time | M2; kernel 34 s | proven 27 Nov 2026 |
| `pmNat_eq`, `pm_lt_two_pow_128` | the table: integer entries equal ⌈10^p / 2^pe⌉ and fit in 128 bits | deductive, plus a kernel check | (in M2) | M2 | proven 27 Nov 2026 |
| `mul64_split`, `mul64_split_words` | none (the portable multiply, D-38) | deductive: ring algebra on the 32-bit halves | (not planned) | stretch | proven 28 Nov 2026 (MulSplit.lean): the sum of the four partial products is a × b. With CBMC's check of `uscale_mul64_portable`'s carries, the C returns the words of a × b for every input |
| `trim_test`, `trim_step_word_eq`, `trim_zeros_word_eq`, `rotr64_eq` | none (the divisibility test, D-37) | deductive: the inverse of 5^n mod 2^64, for any n | (not planned) | M6 | proven 28 Nov 2026 (TrimWord.lean): the C's test, a multiply by 5^−n and a rotation, holds exactly when 10^n divides x < 2^64 and then gives x / 10^n, so its word-level twins equal `trim_step` and `trim_zeros` |
| `digit_string_eq`, `digit_string_length_le` | none (the digit writer, D-32) | deductive: strong induction over the pairs | (not planned) | M6 | proven 28 Nov 2026 (Digits.lean): the C's writer of two digits per step, word by word, gives (digitString d, ndigits d), and for d < 2^64 it writes at most 20 characters, the size of its array |
| `pow10_entry_eq`, `packShift_range`, `fixRead_eq` | none (the packed table, D-27) | a kernel check of all 650 entries, p ∈ [−308, 341] (D-31), plus a general lemma for the packed read | (not planned) | M5; kernel about 25 s | proven 28 Nov 2026 (PackedTable.lean): the C's rebuild of an entry, word by word, gives {pmHi p, pmLo p}, and every shift count is in [0, 63] |
| `scale_correct_print`, `scale_correct_parse` | Theorem 1: Scale is correct for \|p\| ≤ 400 | combines the rows above | (in M2) | M2 | proven 27 Nov 2026 |
| `uscale_correct`, `uscale_correct_of_shiftOk` | the optimized uscale ("has the same effect") | deductive, plus the kernel check `checkFast` | (not planned) | M3 | proven 27 Nov 2026. Needs an upper bound that Theorem 1 does not give (D-18). FastRange.lean checks the p and s range for every e |
| `uscale_correct_parse`, `uscale_correct_parse_of_range` | the optimized uscale on parsing inputs (Cox's `Parse`) | deductive, plus the kernel check `checkParseHiAll_true` | (not planned) | M7; kernel about 10 s | proven 28 Nov 2026 (FastParse.lean): exact for every 64-bit x ≥ 2^63, \|p\| ≤ 400 and shift 8 to 63, without the `2^9 ∣ x` that printing needs. The lower margin is M2's `checkAll_parse`; the upper margin, which Cox does not state, is the new check of all 746 large entries |
| `parse_digits_correct : ParseCorrect parse_digits` | Cox's `Parse`, prose only | deductive | (not planned) | M7; about 10 min of agent time | proven 28 Nov 2026 (ParseProof.lean): the word-level twin of `uscale_strtod_digits`, whenever it answers, returns the pattern of rnd₆₄(d · 10^p). Three cases on the extra shift, one of them the tie just below 2^53, where a smaller quantum rounds up to the larger binade |
| `short_correct : ShortCorrect short_digits` | Cox's prose argument only | a new proof, the novel part | 10 to 15 | M3; about 2 h of agent time | proven 27 Nov 2026. `short_q_unpack_correct` proves Short over `uscaleQ` (ShortCore.lean, Short.lean); `short_digits_eq` (TwinsProof.lean) joins the word-level twin to it |
| `fixed_correct : FixedCorrect fixed_width` | prose in Cox | deductive | 5 | M3, with uscale exact | proven 27 Nov 2026: `fixed_correct_q` over `uscaleQ`, then `fixed_width_eq` for the word-level twin |
| `exact_path_correct` | none | close to the definition; includes the size bound in [ARCHITECTURE.md](ARCHITECTURE.md#the-three-paths) | 2 | M3 | proven 27 Nov 2026, with `exact_calls_fit` (every exact rounding fits in 2560 bits) and `decimal_exponent_eq` (the exact j) |
| `dtoa_mode0_correct`, `dtoa_mode2_correct`, `dtoa_mode3_correct` (the router) | none | deductive | 2 to 3 | M3 | proven 27 Nov 2026 for the word-level twin `dtoa` (Twins.lean): `dtoa_mode0_correct`, `dtoa_mode2_correct`, `dtoa_mode3_correct` (TwinsProof.lean), through `dtoa_mode0_correct_of_short`, `dtoa_mode2_correct_of` and `dtoa_mode3_correct_of`; since 28 Nov 2026 mode 3 is `dtoa_mode3_fast_correct` (D-23) |
| `dtoa_mode3_fast_correct`, `mode3_fast_exact_fits`, `div_round_even_one` | none (mode 3 without j) | deductive | (not planned) | M5 | proven 28 Nov 2026 (Mode3Fast.lean): one uscale call at p = ndigits when its shift is in range, the exact path otherwise, within 2560 bits (D-23) |
| `dtoa_mode0_digits_length`, `dtoa_mode2_digits_length`, `dtoa_mode3_digits_length`, `dtoa_decpt_lt`, `short_digits_lt` | none (the C's buffer sizes) | deductive, from the specs | (not planned) | M3 | proven 27 Nov 2026 (Bounds.lean): at most 17 digits in mode 0 and 767 in modes 2 and 3, decpt within a 32-bit int. They are proven from Mode0Spec to Mode3Spec, so they hold for any correct printer |
| `mode0Spec_iff`, `mode2Spec_iff`, `mode3Spec_iff` | none | deductive | (not planned) | M1 | proven 27 Nov 2026 (SpecRef.lean): each statement has exactly one solution, the computable reference that tools/SpecCheck.lean compares with dtoa |
| `model_ofScientific_eq_rnd64`, `float_ofScientific_eq_rnd64`, `unpack_eq_ourUnpacked`, `isShortest_model_ofScientific` | none (Lean core's `Float.Model`) | deductive, one kernel check | (stretch) | M3 | proven 27 Nov 2026 (CoreModel.lean): rnd₆₄ and the bit reading agree with core's binary64 model (D-22) |
| `rnd64_eq_some_iff`, `rnd64_convex`, `isShortest_unique` | none (the IEEE model) | deductive | (not planned) | M1 | proven 27 Nov 2026. rnd₆₄ equals the round trip interval, and `IsShortest` has at most one solution, so `Mode0Spec` determines the output |
| `log10_pow2_eq`, `log2_pow10_eq`, `skewed_eq`, `pe_eq_log2_pow10`, `unpack64_correct` | Cox's helpers | kernel checks over ranges | (not planned) | M3 | proven 27 Nov 2026, on [−1650, 1650], [−642, 642] and [−2936, 2936] |

**Totals:**
- The uscale theorems, the first eight rows, were estimated at 29 to 33 evenings. That is M2's work, and it is done.
- Everything in the plan comes to 46 to 55 evenings, or 48 to 58 with the router theorem.

**Calibration from Lemmas 1 and 2.** The two lemmas took under half an evening together, against an estimate of 4.
- With Mathlib, the algebra is a few lines of `field_simp`, `linear_combination` and one lemma about floors, `Int.floor_div_natCast`.
- Don't scale the other estimates down from this. Lemmas 1 and 2 are the easiest rows. `modfirst_correct` and `short_correct` are where the real effort is.

**Calibration from M2.** Everything else in M2 took Claude about half an hour of wall clock on 27 Nov 2026. That covers Lemmas 3 to 10, modfirst, the table and its export.
- The estimates were for a person writing the proofs. With Claude writing them, the real cost moves to the owner's review: reading every line and being able to explain it ([README](../README.md#ai-disclosure)).
- Don't expect `short_correct` to go the same way. Lemmas 3 to 10 followed Cox's written proof step by step. `short_correct` has only his prose to follow.

### Where the definitions are, and where the Lean departs from Cox

- `lean/Uscale/Unrounded.lean` defines ⟨z⟩ (`unrounded`) and the exact uscale (`uscaleQ`). The name `Uscale.uscale` is kept for the fast C function's twin.
- `lean/Uscale/Scale.lean` defines Cox's `Scale` and `Scaleℝ` as `scale` and `scaleR`, with their fields (`top`, `middle`, `topR`, `middleR`, `bottomR`) and the table (`pe`, `pmR`, `pm`).
- **Two corrections to Cox's text**, both forced by his own proof of Lemma 1:
  - His Scale defines m = e + pe + b − 1. Scaleℝ, and the proof, use m = −e − pe − b − 1, which is the only one that works. The Lean uses −e − pe − b − 1 for both.
  - His middleℝ and bottomℝ are written with x · pm. They must use x · pmℝ.
- **One hypothesis was added**: m ≥ 0, so that the middle has a nonnegative number of bits. Every use in Cox has m ≥ 66.
- Lemmas 1 and 2 hold for any integer pe. Its actual value matters only from Lemma 7 on.

**The files from M2**, in dependency order:

| File | What it holds |
|---|---|
| `Carry.lean` | the carry analysis, `prodHi` and `prodHiR` (U and W in the proof), Lemmas 3 to 6 |
| `Pow10.lean` | pmℝ ∈ [2^127, 2^128); pmℝ = 5^p · 2^(p−pe); the shift p − pe is at least 65 for p ≤ 27 and at least 130 for p < 0 |
| `SmallPow.lean` | the spacing argument, Lemmas 7 and 8, and `scale_small`, which covers \|p\| ≤ 27 exact or not |
| `ModFirst.lean` | `modfirst` and `modfirst_correct` |
| `Table.lean` | `pmNat`, the table with naturals only; `pmNat_eq`; the 128-bit bounds |
| `PackedTable.lean` | the packed table of the header (D-27), the twin of the C's `pow10_entry`, and `pow10_entry_eq` |
| `LargePow.lean` | `checkGe`, Cox's two reductions, the kernel checks, Lemmas 9 and 10, Theorem 1 |

**Where the Lean departs from Cox's text in M2:**
- **Lemma 8 drops a step.** Cox's proof uses "m + b ≤ 128", which the stated cases don't imply: they only bound m from below. The Lean proof uses a spacing argument instead (`lowR_spacing`): if d · x · pmℝ is an integer divisible by 2^t, an inexact lowR stays at least 2^t / d away from 0 and from 2^(m+b). The hypothesis m ≥ 64 stays explicit; Cox derives it from "the output is at most 64 bits".
- **Lemma 7 needs no bound on m.** An inexact result forces m ≥ 1.
- **modfirst is a different program with the same specification.** Cox's is an imperative loop. The Lean one is a recursion with three steps: reflect when c > m/2, answer ⌈lo / c⌉ directly, or recurse on modulus c. It is only used inside the proof, and that formulation was easier to prove. Termination is by fuel, and the step count is not proven: nothing depends on it. It agrees with Cox's three Ivy examples and with brute force for every input with m ≤ 40.
- **"middle ≠ 1" is proven in a stronger form**: middle = 0 for exact results, and middle ≥ 2 otherwise.
- **Lemmas 9 and 10 prove Cox's two reductions** (`middle_ge_two_of_check`): narrower inputs are scaled up to b bits, and wider middles only grow. x = 0 goes through Lemma 3.

### Building

`lean/` is a Lake project, pinned in [D-13](DECISIONS.md#d-13--2026-11-27--lean-v4360-with-mathlib-v4360). With elan installed (`~/.elan/bin` on `PATH`):

```sh
cd lean
lake exe cache get   # prebuilt Mathlib, about 7 GB in lean/.lake
lake build
```

For axioms, run `#print axioms Uscale.scaleR_correct` (or any other theorem) in a file that imports `Uscale`. On 27 Nov 2026 it showed only `propext`, `Classical.choice` and `Quot.sound`. CI does not exist yet, so for now these checks are run by hand.

## Large powers

1. Prove `modfirst_correct` once.
2. Run modfirst on each table entry inside the kernel with `decide +kernel`. The kernel uses GMP-accelerated natural number arithmetic.
3. If that takes hours, there are two ways out:
   - **`native_decide`.** This adds the Lean compiler to the trusted base. It needs a DECISIONS entry first, and a disclosure in the README and the paper.
   - **A certificate** that the kernel checks quickly.

**Done in M2.** Steps 1 and 2 were enough, and step 3 was not needed.
- `checkAll_print` (b = 55, m = 66) and `checkAll_parse` (b = 64, m = 73) run all 746 entries in the kernel. Building `LargePow.lean` took 34 s on 27 Nov 2026. `#print axioms` shows only `propext` for both.
- The compiled checker reproduces Cox's failures: b = 55 with m = 63 fails at p = 167, b = 64 with m = 72 fails at p = −93, and b = 55 with m = 64 passes.

If M2 overruns, follow the rule in [ROADMAP.md](ROADMAP.md#the-m2-rule).

## The table

The 128-bit table of rounded-up powers of ten is defined in Lean. The large powers check proves it correct. How the table reaches C is in [ARCHITECTURE.md](ARCHITECTURE.md#powers-of-ten-table).

- `pm p = ⌈10^p / 2^pe⌉` is defined over ℚ through `Int.clog`.
- `pmNat p` computes the same entry with naturals and `Nat.log2`, which the kernel evaluates with GMP. `pmNat_eq` proves pmNat p = pm p for every p.
- `two_pow_127_le_pm` holds for every p. `pm_lt_two_pow_128` holds for \|p\| ≤ 400 and is checked by the kernel. pm < 2^128 is not automatic, because the ceiling of a value just under 2^128 could reach it.
- `tools/ExportPow10.lean` printed `pmHi` and `pmLo` for p ∈ [−400, 400] into `c/uscale_pow10.h` as `{hi, lo}` pairs, with pm = hi · 2^64 − lo (D-18). Since D-27 it prints the packed table of PackedTable.lean instead: every 16th pm, 5^r for r ≤ 27 and a 2-bit correction per entry. `pow10_entry_eq` proves that the C's rebuild, word by word, gives `pmHi p` and `pmLo p` for all 650 p in [−308, 341], the C's range since D-31, so what follows still describes the entries the C uses. `pmNat_add_pmLo`, `pmLo_lt`, `two_pow_63_le_pmHi` and `pmHi_lt` give the word bounds. Every entry was cross-checked against a separate exact computation in Python, with 0 mismatches (rerun 27 Nov 2026 on the new form: 801 entries, 0 bad; rerun 28 Nov 2026 on the trimmed header, rebuilt from its arrays as the C does: 650 entries, 0 bad).

## The fast uscale

`uscale_correct` (Fast.lean) proves that Cox's optimized word-level uscale returns the exact unrounded value ⟨x · 2^e · 10^p⟩. It covers 2^62 ≤ x < 2^64 with 2^9 ∣ x, |p| ≤ 400, lp = pe p + 127 and 1 ≤ s ≤ 63. FastRange.lean shows that every exponent Short and FixedWidth produce meets the p and s bounds, with kernel checks over every e.
- `uscale_word`: plain arithmetic on ℕ for the word code, given that R = x · pm mod 2^N avoids two bad bands.
- `uscale_eq_of_inner`: Cox's carry argument, with a fixed 64-bit bottom.
- The bands are excluded for 28 ≤ |p| ≤ 400 by `checkFast`, a kernel check, and for |p| ≤ 27 by `lowR_spacing`. `checkFast` is new: Theorem 1's middle ≠ 1 does not cover the upper band (D-18).

`uscale_correct_parse` (FastParse.lean) is the same theorem for the parser's inputs (M7): x is any value in [2^63, 2^64), with no divisibility, and the shift is 8 to 63. The bands are excluded for 28 ≤ |p| ≤ 400 by margins of 2^65 on c · x mod 2^137, from below by M2's `checkAll_parse` and from above by the new `checkParseHiAll_true`, and for |p| ≤ 27 by the same `uscale_correct_small`. `parse_digits_correct` (ParseProof.lean) builds the parser on it.

## Trust base

- `#print axioms` on every main theorem may show only `propext`, `Classical.choice` and `Quot.sound`.
  - If the `native_decide` route is approved, it may also show whatever axiom `native_decide` adds on the pinned toolchain, such as `Lean.ofReduceBool`. Read the names from `#print axioms` on that toolchain; don't assume them.
- No `sorry` remains in finished theorems.
- CI is planned to check both. Until it exists, `tools/check.sh` checks them by hand. It builds `lean/`, prints the axioms of every theorem listed in `tools/Axioms.lean`, scans `lean/Uscale` for `sorry`, `admit`, `axiom` and `native_decide` outside comments, and regenerates the header.
- The kernel checks (`checkAll_print`, `checkAll_parse`, `checkFastAll_true`, `checkParseHiAll_true` and the others named in the theorem map) run under `decide +kernel`. `native_decide` is not used anywhere.
- The CBMC checks of D-38 are outside Lean. They trust CBMC 6.11.0, its C front end and CaDiCaL 3.0.0, and prove properties of the C, not theorems here.

The toolchain is Lean v4.36.0 with Mathlib v4.36.0 (D-13).
