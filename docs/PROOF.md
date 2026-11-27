# Proof

## Model

Everything is stated over ℤ, ℕ and ℚ, never ℝ. Every quantity is a power of 2 or 10 times an integer, so equality is decidable and no analysis is needed ([D-03](DECISIONS.md#d-03--2026-11-26--integers-and-rationals-never-reals)).

- **binary64.** A positive finite value is m × 2^q, with integers m and q in the IEEE ranges, subnormals included. The usual encoding is 0 < m < 2^53 and −1074 ≤ q ≤ 971, with m ≥ 2^52 unless q = −1074. The owner fixes the exact form in `Spec.lean`.
- **Rounding.** We use our own round to nearest, ties to even: rnd₆₄ : ℚ → binary64. It is self-contained rather than taken from FloatSpec, which still has open `sorry`s ([D-02](DECISIONS.md#d-02--2026-11-26--own-binary64-model-not-floatspec)).
  - rnd₆₄ must also say what happens above the largest finite value. Shortest candidates near `DBL_MAX` can round to infinity.
  - Proving that rnd₆₄ agrees with Lean core's `Float.Model` is a stretch goal. It would make the spec harder to dispute.

Cox's unrounded form and the uscale primitive, for x ≥ 0:

$$\langle x \rangle = 2\lfloor 2x \rfloor + [\,2x \notin \mathbb{Z}\,], \qquad \operatorname{uscale}(x, e, p) = \langle x \cdot 2^{e} \cdot 10^{p} \rangle$$

## Main statements

These are the statements in prose. The authoritative versions are in `lean/Uscale/Spec.lean`.

**Shortest printing** returns digits d and an exponent k such that:

$$\operatorname{rnd}_{64}(d \cdot 10^{k}) = x, \qquad \operatorname{len}(d) \text{ minimal}, \qquad |d \cdot 10^{k} - x| \text{ minimal among those}$$

**Fixed printing** with n significant digits returns the correctly rounded value, ties to even:

$$d = \operatorname{round}_{\text{even}}\left(x \cdot 10^{\,n - 1 - j}\right), \qquad j = \lfloor \log_{10} x \rfloor$$

A carry to 10^n renormalizes the result.

## Writing Spec.lean

1. The owner writes every main statement in `lean/Uscale/Spec.lean`. Claude proves them, and never edits that file (CLAUDE.md rule 1).
2. Before anything is proven, each statement is tried on about 20 concrete floats, and the results are compared with Python's own output. This catches a statement that says less than intended.
   - It needs computable reference definitions next to the statements.
   - Shortest is a bounded search, since no binary64 needs more than 17 digits. The rest is decidable over ℚ. So `#eval` or `decide` can run them.
   - Pick floats that hit the edges: 0.1, 5e-324, `DBL_MAX`, 2^−1022, 1e23, integers near powers of ten, and exact ties for fixed printing, such as 0.125 to 2 places.
3. Open items, for the owner to settle while writing:
   1. **The mode 0 tie rule.** M0 answers it ([SPEC_01](SPEC.md#spec_01-mode-0)).
   2. **The router and the output encoding.** The theorem map proves the printers, but nothing in it proves the dispatch from `(x, mode, ndigits)` to `(digits, decpt)`. That dispatch covers:
      - computing j and n;
      - the n ≤ 0 case of mode 3;
      - the carry;
      - stripping trailing zeros.

      Without it, the headline claim about the fixed printers is not covered end to end. A suggested shape is one statement per mode, stated in the terms of SPEC_01 to SPEC_04 (`dtoa_mode0_correct`, `dtoa_mode2_correct` and `dtoa_mode3_correct`). Claude's estimate is 2 to 3 evenings.
   3. **rnd₆₄ above the largest finite value** (see Model above).

## Theorem map

The estimates are in evenings of about 3 hours. They are guesses until M1 calibrates them. Fill in *Actual* as each theorem closes.

| Lean theorem | Source in Cox | Kind | Estimate | Actual | Status |
|---|---|---|---|---|---|
| `scaleR_correct` | Lemma 1 | deductive, algebra | 2 | | not started |
| `scale_correct_of_fields` | Lemma 2 | deductive | 2 | | not started |
| `scale_exact` | Lemma 3 | deductive | 3 | | not started |
| `scale_inexact_mid` | Lemmas 4 to 6 (the carry is at most 1, the middle is at least 2) | deductive | 6 | | not started |
| `small_pos_pow` | Lemma 7: p from 0 to 27, uses 5^p < 2^63 | deductive | 3 | | not started |
| `small_neg_pow` | Lemma 8: p from −27 to −1 | deductive | 4 | | not started |
| `modfirst_correct` | Cox's Euclid-like search for the least x with x × c mod m in a range | number theory, the hardest lemma | 6 to 10 | | not started |
| `large_pow_print`, `large_pow_parse` | the per-entry check for p from 28 to 400 in absolute value | computation through modfirst | 3, plus kernel time | | not started |
| `short_correct` | Cox's prose argument only | a new proof, the novel part | 10 to 15 | | not started |
| `fixed_correct` | prose in Cox | deductive | 5 | | not started |
| `exact_path_correct` | none | close to the definition; includes the size bound in [ARCHITECTURE.md](ARCHITECTURE.md#the-three-paths) | 2 | | not started |
| `dtoa_mode*_correct` (router, proposed) | none | deductive | 2 to 3 | | for the owner to state |

**Totals:**
- The uscale theorems, the first eight rows, take 29 to 33 evenings. That is M2's work.
- Everything in the plan comes to 46 to 55 evenings, or 48 to 58 with the router theorem.

## Large powers

1. Prove `modfirst_correct` once.
2. Run modfirst on each table entry inside the kernel with `decide +kernel`. The kernel uses GMP-accelerated natural number arithmetic.
3. If that takes hours, there are two ways out:
   - **`native_decide`.** This adds the Lean compiler to the trusted base. It needs a DECISIONS entry first, and a disclosure in the README and the paper.
   - **A certificate** that the kernel checks quickly.

If M2 overruns, follow the rule in [ROADMAP.md](ROADMAP.md#the-m2-rule).

## The table

The 128-bit table of rounded-up powers of ten is defined in Lean. The large powers check proves it correct. How the table reaches C is in [ARCHITECTURE.md](ARCHITECTURE.md#powers-of-ten-table).

## Trust base

- `#print axioms` on every main theorem may show only `propext`, `Classical.choice` and `Quot.sound`.
  - If the `native_decide` route is approved, it may also show whatever axiom `native_decide` adds on the pinned toolchain, such as `Lean.ofReduceBool`. Read the names from `#print axioms` on that toolchain; don't assume them.
- No `sorry` remains in finished theorems.
- CI checks both.

The toolchain version, and whether to use Mathlib, are open until M1 ([DECISIONS.md](DECISIONS.md#open)).
