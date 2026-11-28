/-
Agreement with Lean core's own model of binary64 (docs/ROADMAP.md, stretch item: prove that
rnd₆₄ agrees with Lean core's `Float.Model`).

Spec.lean states every theorem against this project's own reading of a double, `magnitude`,
and its own rounding, `rnd64`. Rnd64.lean proves rnd64 is the midpoint interval, but both are
definitions the project wrote. This file compares them with one written independently: the
logical model of `Float` that Lean core v4.36.0 ships in `Init/Data/Float/Model*.lean`.

What core defines.
- `Float` is a structure around `Float.Model` (`Float.ofModel`, `Float.toModel`), and
  `Float.Model` is a `UInt64` whose NaNs are one canonical NaN. `Float.mul`, `Float.div`,
  `Float.ofBits`, `UInt64.toFloat` and `Float.ofScientific` are ordinary definitions through
  `Float.Model`. The compiler replaces most of them by C (`@[extern]`). No axiom ties `Float`
  to the model: for the kernel the model is the definition. `#print axioms` of
  `Float.ofScientific` and of `Float.Model.ofScientific` gives propext, Classical.choice and
  Quot.sound. Some other operations, such as `Float.toString` and `Float.frExp`, are `opaque`;
  none is used here.
- Inside, `UnpackedFloat` has a signed infinity, NaN, a signed zero and `finite s m e`, meaning
  ±m · 2^e, not unique. `unpack` and `pack` convert from and to bit vectors.
  `roundWithAccuracy` rounds to nearest, ties to even, from a mantissa with round and sticky
  bits. `round`, `mul`, `div` (through `divCore`) and `ofScientific` call it. `ofScientific m e`
  computes m · 10^e through `mul` or `div`, with two shortcuts for huge and tiny e.
- Core has no function from a float to ℚ and no rounding from ℚ. The rational value of
  `finite s m e` is read from core's docstrings (`coreValue` below). Rounding is compared at
  core's own entry points, and at its division of a numerator by a denominator.

What is proven, by section.
1. Reading bits. `unpack_eq_ourUnpacked`: for every 64-bit pattern, core's `unpack` gives
   Spec.lean's sign, `mant` and `expo`, and the same infinity and NaN split. Hence
   `coreValue_unpack`: core's value of a finite pattern b is ±`magnitude b`. `model_unpack`
   says the same for `Float.Model.unpack`.
2. Core's rounding. `roundWithAccuracy_canon`: for x > 0 described by a mantissa, an
   exponent and an `Accuracy`, with enough bits, `roundWithAccuracy` returns `rnd64Val x`, in
   canonical form.
3. Packing. `pack_canon`: `pack` writes the finite pattern of that sign and magnitude below
   2^1024, and infinity from 2^1024 up. `RoundsTo s y p` packages the agreement: when
   rnd64 y = some v, p is finite with sign s and magnitude v; when rnd64 y = none, p is the
   infinity of sign s. `model_ofBits_value`: `Float.Model.ofBits` keeps every finite value.
4. Multiplication and division. `model_mul_roundsTo` and `model_div_roundsTo`: for any two
   finite nonzero `Float.Model`s, the product and the quotient are rnd₆₄ of the exact product
   and quotient. `roundsTo_div_num_den`: for every rational y > 0, core's division of y.num by
   y.den is rnd₆₄ y.
5. Decimal to binary, in the model. `model_ofScientific_eq_rnd64`: for every d : ℕ and k : ℤ,
   `Float.Model.ofScientific d k` is the nonnegative finite pattern of magnitude v when
   rnd64 (d · 10^k) = some v, and `Float.Model.inf` when it is none.
   `model_ofScientific_toBits` says the same with the pattern named.
6. `Float` itself. `float_ofScientific_eq_rnd64`: the same for `Float.ofScientific m s e`, the
   function behind every `Float` literal, through both of its paths, the fast one by `Float`
   multiplication or division and the slow one by the model. `isShortest_model_ofScientific`:
   Lean core parses every mode 0 answer back to the original bits.

What this does not say.
- Nothing about the C that Lean's compiler runs in place of these definitions
  (`lean_float_mul`, `lean_float_div`, `lean_float_of_bits` and so on). The theorems are about
  the logical model, like everything core proves about `Float`. An `#eval` comparison with the
  compiled code is evidence, not proof.
- Only round to nearest, ties to even, on a magnitude, with the sign carried apart: rnd64 is
  not IEEE rounding on y < 0 (Spec.lean). Not addition, subtraction, fma or square root, which
  the project does not use.
- `coreValue` is this file's reading of core's docstring, ±m · 2^e. Core does not define it.

What it relies on: Spec.lean, Rnd64.lean, Mathlib and Lean core's model. One kernel
computation, `pow10_table` (`decide +kernel`), checks the 23 constants of
`Float.exactlyRepresentablePowersOfTen`. Over ℤ, ℕ and ℚ only. No `sorry`, no
`native_decide`, and no axiom beyond propext, Classical.choice and Quot.sound.
-/
import Uscale.Rnd64

namespace Uscale.CoreModel

open Float.Model Float.Model.UnpackedFloat

/-! ## 1. Reading bits -/

/-- The sign bit of pattern b, as core's `Sign`. -/
def coreSign (b : ℕ) : Sign := if signBit b then .negative else .positive

/-- Pattern b read with this project's definitions (Spec.lean), written as one of core's
`UnpackedFloat` values. -/
def ourUnpacked (b : ℕ) : UnpackedFloat :=
  if expField b = 2047 then (if fracField b = 0 then .infinity (coreSign b) else .notANumber)
  else if h : mant b = 0 then .zero (coreSign b)
  else .finite (coreSign b) (mant b) (expo b) (Nat.pos_of_ne_zero h)

theorem toNat_unpackMantissa (x : BitVec 64) :
    (unpackMantissa (spec := Format.binary64) x).toNat = fracField x.toNat := by
  simp [unpackMantissa, BitVec.extractLsb'_toNat, fracField]

theorem toNat_unpackExponent (x : BitVec 64) :
    (unpackExponent (spec := Format.binary64) x).toNat = expField x.toNat := by
  simp [unpackExponent, BitVec.extractLsb'_toNat, expField, Nat.shiftRight_eq_div_pow]

theorem toNat_unpackSign (x : BitVec 64) :
    (unpackSign (spec := Format.binary64) x).toNat = x.toNat / 2 ^ 63 % 2 := by
  simp [unpackSign, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem sign_ofBitVec_unpackSign (x : BitVec 64) :
    Sign.ofBitVec (unpackSign (spec := Format.binary64) x) = coreSign x.toNat := by
  have h := toNat_unpackSign x
  unfold Sign.ofBitVec coreSign signBit
  have h2 : x.toNat / 2 ^ 63 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h0 : x.toNat / 2 ^ 63 % 2 = 0
  · have : unpackSign (spec := Format.binary64) x = 0#1 := by
      apply BitVec.eq_of_toNat_eq; rw [h, h0]; rfl
    simpa [this] using h0
  · have h1 : x.toNat / 2 ^ 63 % 2 = 1 := by omega
    have : unpackSign (spec := Format.binary64) x ≠ 0#1 := by
      intro e; have := congrArg BitVec.toNat e; rw [h, h1] at this; exact absurd this (by decide)
    simpa [this] using h1

/-- **Bits to value.** Core's `UnpackedFloat.unpack` reads every 64-bit pattern exactly as
Spec.lean does: the same sign, and for a finite pattern the same significand `mant` and
exponent `expo`. -/
theorem unpack_eq_ourUnpacked (x : BitVec 64) :
    UnpackedFloat.unpack Format.binary64 x = ourUnpacked x.toNat := by
  have hM := toNat_unpackMantissa x
  have hE := toNat_unpackExponent x
  have hS := sign_ofBitVec_unpackSign x
  have hEl : expField x.toNat < 2 ^ 11 := Nat.mod_lt _ (by norm_num)
  have hFl : fracField x.toNat < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have e1 : (unpackExponent (spec := Format.binary64) x = -1#_) ↔ expField x.toNat = 2047 := by
    rw [BitVec.toNat_eq, hE]; simp
  have e0 : (unpackExponent (spec := Format.binary64) x = 0#_) ↔ expField x.toNat = 0 := by
    rw [BitVec.toNat_eq, hE]; simp
  have m0 : (unpackMantissa (spec := Format.binary64) x = 0#_) ↔ fracField x.toNat = 0 := by
    rw [BitVec.toNat_eq, hM]; simp
  unfold UnpackedFloat.unpack ourUnpacked
  simp only [hS]
  have hb : ((Format.binary64.exponentBias : ℕ) : ℤ) = 1023 := by decide
  by_cases hx : expField x.toNat = 2047
  · rw [ite_eq_left (e1.2 hx), ite_eq_left hx]
    by_cases hf : fracField x.toNat = 0
    · rw [ite_eq_left (m0.2 hf), ite_eq_left hf]
    · rw [ite_eq_right (mt m0.1 hf), ite_eq_right hf]
  · rw [ite_eq_right (mt e1.1 hx), ite_eq_right hx]
    by_cases hz : expField x.toNat = 0
    · have hmant : mant x.toNat = fracField x.toNat := by unfold mant; rw [ite_eq_left hz]
      have hexpo : expo x.toNat = -1074 := by unfold expo; rw [ite_eq_left hz]
      rw [ite_eq_left (e0.2 hz)]
      by_cases hf : fracField x.toNat = 0
      · rw [dite_eq_left (m0.2 hf), dite_eq_left (hmant.trans hf)]
      · rw [dite_eq_right (mt m0.1 hf), dite_eq_right (hmant ▸ hf)]
        congr 1
        · exact hM.trans hmant.symm
        · rw [hE, hz, hexpo, hb]; rfl
    · have hmant : mant x.toNat = 2 ^ 52 + fracField x.toNat := by unfold mant; rw [ite_eq_right hz]
      have hexpo : expo x.toNat = expField x.toNat - 1075 := by unfold expo; rw [ite_eq_right hz]
      rw [ite_eq_right (mt e0.1 hz), dite_eq_right (by omega)]
      congr 1
      · rw [BitVec.toNat_append, hM, hmant]
        simp only [BitVec.toNat_ofNat]
        rw [← Nat.shiftLeft_add_eq_or_of_lt hFl, Nat.shiftLeft_eq]
        norm_num
      · rw [hE, hexpo, hb]; push_cast; ring

/-- **Bits to value, for `Float.Model`.** `Float.Model.unpack` reads the bits of f exactly as
Spec.lean does (`unpack_eq_ourUnpacked`). -/
theorem model_unpack (f : Float.Model) : f.unpack = ourUnpacked f.toBits.toNat :=
  unpack_eq_ourUnpacked f.toBits.toBitVec

theorem ourUnpacked_of_finite {b : ℕ} (hE : expField b < 2047) (hm : mant b ≠ 0) :
    ourUnpacked b = .finite (coreSign b) (mant b) (expo b) (Nat.pos_of_ne_zero hm) := by
  unfold ourUnpacked
  rw [ite_eq_right (by omega), dite_eq_right hm]

/-- The value of a 64-bit pattern according to core's `UnpackedFloat`: ± mantissa · 2^exponent
for a finite float, 0 for a zero, nothing for infinity and NaN. Core has no such function;
this is the reading its docstrings give. -/
def coreValue : UnpackedFloat → Option ℚ
  | .finite s m e _ => some ((s.apply (m : ℤ) : ℚ) * 2 ^ e)
  | .zero _ => some 0
  | _ => none

/-- **Bits to value, as a rational.** For every finite pattern, core's value is Spec.lean's
`magnitude`, with the sign bit as the sign. -/
theorem coreValue_unpack (x : BitVec 64) (hE : expField x.toNat < 2047) :
    coreValue (UnpackedFloat.unpack Format.binary64 x) =
      some (if signBit x.toNat then -magnitude x.toNat else magnitude x.toNat) := by
  rw [unpack_eq_ourUnpacked]
  by_cases hm : mant x.toNat = 0
  · unfold ourUnpacked
    rw [ite_eq_right (by omega), dite_eq_left hm]
    have : magnitude x.toNat = 0 := by unfold magnitude; rw [hm]; simp
    simp [coreValue, this]
  · rw [ourUnpacked_of_finite hE hm]
    unfold coreValue coreSign magnitude
    cases signBit x.toNat <;> simp [Sign.apply]

/-! ## 2. Core's rounding

Core's `Accuracy` and `ExtendedMantissa` say where the exact value lies relative to a
truncated mantissa. `Describes` states that relation, and `roundWithAccuracy_canon` proves
that core's rounding of a described value is rnd₆₄. -/

/-- `em` describes the exact value r, counted in units of the mantissa's last place: r lies in
[mantissa, mantissa + 1), the round bit says whether r is at least halfway, and the sticky
bit whether r is neither the mantissa nor the midpoint. This is how core's docstrings
describe `Accuracy` and `ExtendedMantissa`. -/
structure Describes (r : ℚ) (em : ExtendedMantissa) : Prop where
  le : (em.mantissa : ℚ) ≤ r
  lt : r < em.mantissa + 1
  round : em.roundBit = true ↔ (em.mantissa : ℚ) + 1 / 2 ≤ r
  sticky : em.stickyBit = true ↔ (r ≠ em.mantissa ∧ r ≠ em.mantissa + 1 / 2)

theorem Describes.shiftRightOne {r : ℚ} {em : ExtendedMantissa} (h : Describes r em) :
    Describes (r / 2) em.shiftRightOne := by
  obtain ⟨hle, hlt, hr, hs⟩ := h
  have hM : (em.mantissa : ℚ) = 2 * ((em.mantissa / 2 : ℕ) : ℚ) + ((em.mantissa % 2 : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod em.mantissa 2).symm
  have hc : em.mantissa % 2 = 0 ∨ em.mantissa % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hLHS : (em.roundBit || em.stickyBit) = true ↔ r ≠ em.mantissa := by
    rw [Bool.or_eq_true, hr, hs]
    constructor
    · rintro (h | ⟨h, _⟩)
      · intro e; rw [e] at h; linarith
      · exact h
    · intro h
      by_cases h2 : (em.mantissa : ℚ) + 1 / 2 ≤ r
      · exact Or.inl h2
      · exact Or.inr ⟨h, fun e => h2 (le_of_eq e.symm)⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ExtendedMantissa.shiftRightOne]
  · rcases hc with hc | hc <;> rw [hc] at hM <;> push_cast at hM <;> linarith
  · rcases hc with hc | hc <;> rw [hc] at hM <;> push_cast at hM <;> linarith
  · rcases hc with hc | hc <;> rw [hc] at hM <;> push_cast at hM <;> simp [hc]
    · linarith
    · linarith
  · rw [hLHS]
    rcases hc with hc | hc <;> rw [hc] at hM <;> push_cast at hM
    · constructor
      · intro h
        refine ⟨fun e => h (by linarith), fun e => ?_⟩
        linarith
      · rintro ⟨h1, _⟩ e
        exact h1 (by linarith)
    · constructor
      · intro h
        refine ⟨fun e => ?_, fun e => h (by linarith)⟩
        linarith
      · rintro ⟨_, h2⟩ e
        exact h2 (by linarith)

theorem Describes.shiftRight {r : ℚ} {em : ExtendedMantissa} (h : Describes r em) (n : ℕ) :
    Describes (r / 2 ^ n) (em >>> n) := by
  induction n with
  | zero => change Describes (r / 2 ^ 0) em; simpa using h
  | succ n ih =>
    have := ih.shiftRightOne
    rw [pow_succ, ← div_div]
    exact this

theorem Describes.roundedMantissa {r : ℚ} {em : ExtendedMantissa} (h : Describes r em) :
    (em.roundedMantissa : ℤ) = roundHalfEven r := by
  obtain ⟨M, rb, sb⟩ := em
  obtain ⟨hle, hlt, hr, hs⟩ := h
  simp only at hle hlt hr hs
  cases rb <;> cases sb <;>
    simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
      Accuracy.roundToNearestEven] <;>
    simp only [Bool.false_eq_true, false_iff, true_iff, not_le] at hr hs
  · -- exact
    have : r = M := by
      by_contra hne
      exact hs ⟨hne, fun e => by rw [e] at hr; linarith⟩
    rw [this]
    simpa using (roundHalfEven_intCast (M : ℤ)).symm
  · -- below the midpoint
    symm
    apply roundHalfEven_eq_of_abs_lt
    rw [abs_lt]; push_cast; constructor <;> linarith
  · -- the midpoint
    have : r = (M : ℤ) + 1 / 2 := by
      push_cast
      by_contra hne
      exact hs ⟨fun e => by rw [e] at hr; linarith, hne⟩
    rw [this, roundHalfEven_add_half]
    split_ifs with h2 <;> omega
  · -- above the midpoint
    symm
    have h3 : r ≠ M + 1 / 2 := hs.2
    have h4 : (M : ℚ) + 1 / 2 < r := lt_of_le_of_ne hr (Ne.symm h3)
    push_cast
    apply roundHalfEven_eq_of_abs_lt
    rw [abs_lt]; push_cast; constructor <;> linarith


@[simp] theorem mantissa_ofMantissaAndAccuracy (m : ℕ) (acc : Accuracy) :
    (ExtendedMantissa.ofMantissaAndAccuracy m acc).mantissa = m := by
  rcases acc with _ | (_ | _ | _) <;> rfl

theorem describes_exact (m : ℕ) :
    Describes m (ExtendedMantissa.ofMantissaAndAccuracy m .exact) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ExtendedMantissa.ofMantissaAndAccuracy]

theorem describes_fraction (Q R D : ℕ) (hR : R < D) :
    Describes (Q + (R : ℚ) / D)
      (ExtendedMantissa.ofMantissaAndAccuracy Q (accuracyOfFraction R D)) := by
  have hD : (0 : ℚ) < D := by exact_mod_cast (Nat.zero_lt_of_lt hR)
  have hRD : (R : ℚ) / D < 1 := by rw [div_lt_one hD]; exact_mod_cast hR
  have hR0 : (0 : ℚ) ≤ (R : ℚ) / D := by positivity
  unfold accuracyOfFraction
  by_cases h0 : R = 0
  · rw [ite_eq_left h0]
    subst h0
    simpa using describes_exact Q
  rw [ite_eq_right h0]
  have hRpos : (0 : ℚ) < (R : ℚ) / D := by
    have : (0 : ℚ) < R := by exact_mod_cast Nat.pos_of_ne_zero h0
    positivity
  rcases lt_trichotomy (2 * R) D with hc | hc | hc
  · rw [Nat.compare_eq_lt.2 hc]
    have : (R : ℚ) / D < 1 / 2 := by
      rw [div_lt_iff₀ hD]; have : ((2 * R : ℕ) : ℚ) < D := by exact_mod_cast hc
      push_cast at this; linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ExtendedMantissa.ofMantissaAndAccuracy]
    · linarith
    · linarith
    · simp only [Bool.false_eq_true, false_iff, not_le]; linarith
    · simp only [true_iff]; exact ⟨fun e => by linarith, fun e => by linarith⟩
  · rw [Nat.compare_eq_eq.2 hc]
    have : (R : ℚ) / D = 1 / 2 := by
      rw [div_eq_iff hD.ne']; have : ((2 * R : ℕ) : ℚ) = D := by exact_mod_cast hc
      push_cast at this; linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ExtendedMantissa.ofMantissaAndAccuracy]
    · linarith
    · linarith
    · simp only [true_iff]; linarith
    · simp only [Bool.false_eq_true, false_iff, not_and, not_not]; intro _; linarith
  · rw [Nat.compare_eq_gt.2 hc]
    have : 1 / 2 < (R : ℚ) / D := by
      rw [lt_div_iff₀ hD]; have : (D : ℚ) < ((2 * R : ℕ) : ℚ) := by exact_mod_cast hc
      push_cast at this; linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ExtendedMantissa.ofMantissaAndAccuracy]
    · linarith
    · linarith
    · simp only [true_iff]; linarith
    · simp only [true_iff]; exact ⟨fun e => by linarith, fun e => by linarith⟩

/-- The result of a rounding in core's canonical binary64 form, sign s and magnitude v: zero,
or a positive significand below 2^53 with exponent at least −1074, normal (at least 2^52) or
at the subnormal exponent. The exponent may be too large for binary64; `pack` then
overflows to infinity. -/
inductive Canon (s : Sign) : ℚ → UnpackedFloat → Prop
  | zero : Canon s 0 (.zero s)
  | finite (M : ℕ) (E : ℤ) (h : 0 < M) (hE : -1074 ≤ E) (hM : M < 2 ^ 53)
      (hn : 2 ^ 52 ≤ M ∨ E = -1074) : Canon s (M * 2 ^ E) (.finite s M E h)

/-- Core's target exponent for binary64: 53 bits below the leading one, or −1074. -/
theorem targetExponent_binary64 (T : ℤ) :
    Format.binary64.targetExponent T = max (T - 53) (-1074) := by
  have h1 : Format.binary64.minExponent = -1074 := by decide
  have h2 : ((Format.binary64.mantissaBits : ℕ) : ℤ) = 53 := by decide
  unfold Format.targetExponent
  rw [h1, h2]

theorem targetExponent_eq (m : ℕ) (e : ℤ) :
    Format.binary64.targetExponent (totalExponent m e) = max ((m.log2 : ℤ) + e - 52) (-1074) := by
  have h1 : Format.binary64.minExponent = -1074 := by decide
  have h2 : ((Format.binary64.mantissaBits : ℕ) : ℤ) = 53 := by decide
  unfold Format.targetExponent totalExponent
  rw [h1, h2]
  omega

/-- If m ≤ x / 2^e < m + 1 with m ≥ 1, the binade of x is that of m · 2^e. -/
theorem log_eq_of_describes {m : ℕ} {e : ℤ} {x : ℚ} (hm : m ≠ 0) (h1 : (m : ℚ) ≤ x / 2 ^ e)
    (h2 : x / 2 ^ e < m + 1) : Int.log 2 x = m.log2 + e := by
  have hu : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) _
  have hL1 : 2 ^ m.log2 ≤ m := Nat.log2_self_le hm
  have hL2 : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  have hL1q : (2 : ℚ) ^ (m.log2 : ℤ) ≤ m := by rw [zpow_natCast]; exact_mod_cast hL1
  have hL2q : (m : ℚ) + 1 ≤ 2 ^ ((m.log2 : ℤ) + 1) := by
    have h : m + 1 ≤ 2 ^ (m.log2 + 1) := hL2
    have h' : ((m + 1 : ℕ) : ℚ) ≤ ((2 ^ (m.log2 + 1) : ℕ) : ℚ) := by exact_mod_cast h
    have e : ((m.log2 : ℤ) + 1) = ((m.log2 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, zpow_natCast]; push_cast at h'; exact h'
  rw [le_div_iff₀ hu] at h1
  rw [div_lt_iff₀ hu] at h2
  have hx : 0 < x := lt_of_lt_of_le (by
    have : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    positivity) h1
  have two : ((2 : ℕ) : ℚ) = 2 := by norm_num
  apply le_antisymm
  · have : x < (2 : ℚ) ^ ((m.log2 : ℤ) + e + 1) := by
      calc x < (m + 1) * 2 ^ e := h2
        _ ≤ 2 ^ ((m.log2 : ℤ) + 1) * 2 ^ e := by gcongr
        _ = 2 ^ ((m.log2 : ℤ) + e + 1) := by rw [← zpow_add₀ (by norm_num)]; ring_nf
    rw [← two, Int.lt_zpow_iff_log_lt (by norm_num) hx] at this
    omega
  · have : (2 : ℚ) ^ ((m.log2 : ℤ) + e) ≤ x := by
      calc (2 : ℚ) ^ ((m.log2 : ℤ) + e) = 2 ^ (m.log2 : ℤ) * 2 ^ e := zpow_add₀ (by norm_num) _ _
        _ ≤ m * 2 ^ e := by gcongr
        _ ≤ x := h1
    rw [← two, Int.zpow_le_iff_le_log (by norm_num) hx] at this
    exact this

theorem targetExponent_eq_quantumExp_of_ne_zero {m : ℕ} {e : ℤ} {x : ℚ} (hm : m ≠ 0)
    (h1 : (m : ℚ) ≤ x / 2 ^ e) (h2 : x / 2 ^ e < m + 1) :
    Format.binary64.targetExponent (totalExponent m e) = quantumExp x := by
  rw [targetExponent_eq, quantumExp, log_eq_of_describes hm h1 h2]
  omega

/-- Core's target exponent for a correctly described x with enough bits is the spacing of
doubles at x, `quantumExp x`. -/
theorem targetExponent_eq_quantumExp {m : ℕ} {e : ℤ} {x : ℚ} (hx : 0 < x)
    (h1 : (m : ℚ) ≤ x / 2 ^ e) (h2 : x / 2 ^ e < m + 1) (he : e ≤ quantumExp x) :
    Format.binary64.targetExponent (totalExponent m e) = quantumExp x := by
  rw [targetExponent_eq]
  by_cases hm : m = 0
  · subst hm
    have hu : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) _
    rw [div_lt_iff₀ hu] at h2
    simp only [Nat.cast_zero, zero_add, one_mul] at h2
    have hq : quantumExp x = -1074 := by
      by_contra hne
      have hlt : -1074 < quantumExp x := lt_of_le_of_ne (neg1074_le_quantumExp x) (Ne.symm hne)
      have h3 := two_zpow_le_of_quantumExp hx hlt
      have h4 : (2 : ℚ) ^ e ≤ 2 ^ quantumExp x := zpow_le_zpow_right₀ (by norm_num) he
      have h5 : (2 : ℚ) ^ quantumExp x < 2 ^ (quantumExp x + 52) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      linarith
    rw [hq] at he ⊢
    simp only [Nat.log2_zero, Nat.cast_zero, zero_add]
    omega
  · rw [quantumExp, log_eq_of_describes hm h1 h2]
    omega

/-- **Core's rounding is rnd₆₄.** Let (m, e, acc) describe x > 0 as core's `Accuracy`
docstring says: m ≤ x / 2^e < m + 1, with the accuracy placing x relative to m · 2^e and the
midpoint. If e is at most the spacing exponent of x (the input has enough bits: `round` and
`divCore` arrange it, and a product of two binary64 values has it), `roundWithAccuracy`
returns rnd₆₄'s value of x, unbounded (`rnd64Val`), in canonical form. -/
theorem roundWithAccuracy_canon (s : Sign) {m : ℕ} {e : ℤ} {acc : Accuracy} {x : ℚ}
    (hx : 0 < x) (hd : Describes (x / 2 ^ e) (ExtendedMantissa.ofMantissaAndAccuracy m acc))
    (he : e ≤ quantumExp x) :
    Canon s (rnd64Val x) (roundWithAccuracy Format.binary64 s m e acc) := by
  have hd1 := hd.le
  have hd2 := hd.lt
  simp only [mantissa_ofMantissaAndAccuracy] at hd1 hd2
  have ht := targetExponent_eq_quantumExp hx hd1 hd2 he
  set q := quantumExp x with hq
  unfold roundWithAccuracy
  have h1 : shiftToTargetExponent Format.binary64 m e acc =
      (ExtendedMantissa.ofMantissaAndAccuracy m acc >>> (q - e).toNat, q) := by
    unfold shiftToTargetExponent shiftToExponent
    dsimp only
    rw [ht]
    congr 1
    omega
  rw [h1]
  dsimp only
  set em₁ := ExtendedMantissa.ofMantissaAndAccuracy m acc >>> (q - e).toNat with hem₁
  have hdesc : Describes (x / 2 ^ q) em₁ := by
    have := hd.shiftRight (q - e).toNat
    have hpow : (2 : ℚ) ^ e * 2 ^ (q - e).toNat = 2 ^ q := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1
      omega
    rwa [div_div, hpow] at this
  have hN := hdesc.roundedMantissa
  set N := em₁.roundedMantissa with hNdef
  have hval : rnd64Val x = (N : ℚ) * 2 ^ q := by
    unfold rnd64Val
    rw [← hq, ← hN]
    push_cast
    rfl
  have hu : (0 : ℚ) < 2 ^ q := zpow_pos (by norm_num) _
  have hNle : N ≤ 2 ^ 53 := by
    have h53 : x / 2 ^ q < 2 ^ 53 := by
      rw [div_lt_iff₀ hu, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      have := lt_two_zpow_quantumExp x
      rw [← hq] at this
      simpa [add_comm] using this
    have := roundHalfEven_le_of_lt (r := x / 2 ^ q) (n := 2 ^ 53) (by push_cast; linarith)
    rw [← hN] at this
    exact_mod_cast this
  have hNge : -1074 < q → 2 ^ 52 ≤ N := by
    intro hlt
    have h52 : (2 : ℚ) ^ 52 ≤ x / 2 ^ q := by
      rw [le_div_iff₀ hu, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      have := two_zpow_le_of_quantumExp hx hlt
      rw [← hq] at this
      simpa [add_comm] using this
    have := le_roundHalfEven_of_lt (r := x / 2 ^ q) (n := 2 ^ 52) (by push_cast; linarith)
    rw [← hN] at this
    exact_mod_cast this
  have hq1074 : -1074 ≤ q := neg1074_le_quantumExp x
  rcases Nat.lt_or_eq_of_le hNle with hlt | heq
  · -- no carry into the next binade
    have hlog : N.log2 ≤ 52 := by
      by_cases h0 : N = 0
      · rw [h0, Nat.log2_zero]; omega
      · have := (Nat.log2_lt h0).2 hlt; omega
    have h2 : shiftToTargetExponent Format.binary64 N q .exact =
        (ExtendedMantissa.ofMantissaAndAccuracy N .exact, q) := by
      unfold shiftToTargetExponent shiftToExponent
      rw [targetExponent_eq]
      dsimp only
      have : (max ((N.log2 : ℤ) + q - 52) (-1074) - q).toNat = 0 := by omega
      rw [this]
      exact Prod.ext rfl (by simp)
    rw [h2]
    dsimp only
    simp only [mantissa_ofMantissaAndAccuracy]
    split
    · rename_i h0
      rw [hval, h0]
      simpa using Canon.zero
    · rename_i h0
      rw [hval]
      refine Canon.finite N q _ hq1074 hlt ?_
      by_cases hqe : q = -1074
      · exact Or.inr hqe
      · exact Or.inl (hNge (lt_of_le_of_ne hq1074 (Ne.symm hqe)))
  · -- the carry: N = 2^53 becomes 2^52 at the next exponent
    have hlog : N.log2 = 53 := by rw [heq]; exact Nat.log2_two_pow
    have h2 : shiftToTargetExponent Format.binary64 N q .exact =
        (ExtendedMantissa.ofMantissaAndAccuracy N .exact >>> (1 : ℕ), q + 1) := by
      unfold shiftToTargetExponent shiftToExponent
      rw [targetExponent_eq, hlog]
      dsimp only
      have : (max (((53 : ℕ) : ℤ) + q - 52) (-1074) - q).toNat = 1 := by omega
      rw [this]
      rfl
    rw [h2]
    dsimp only
    have hm2 : (ExtendedMantissa.ofMantissaAndAccuracy N .exact >>> (1 : ℕ)).mantissa = 2 ^ 52 := by
      show N / 2 = 2 ^ 52
      rw [heq]; norm_num
    simp only [hm2]
    rw [dite_eq_right (by norm_num)]
    have : rnd64Val x = ((2 ^ 52 : ℕ) : ℚ) * 2 ^ (q + 1) := by
      rw [hval, heq, zpow_add_one₀ (by norm_num)]
      push_cast
      ring
    rw [this]
    exact Canon.finite _ _ _ (by omega) (by norm_num) (Or.inl le_rfl)

/-! ## 3. Packing -/

theorem pack_finite (s : Sign) (M : ℕ) (E : ℤ) (h : 0 < M) :
    UnpackedFloat.pack Format.binary64 (.finite s M E h) =
      if 2 ^ 11 ≤ (E + 1075).toNat + 1 then packedInfinity Format.binary64 s
      else if M.log2 + 1 = 53 then
        packComponents Format.binary64 s (BitVec.ofNat 11 (E + 1075).toNat) (BitVec.ofNat 52 M)
      else packComponents Format.binary64 s 0#11 (BitVec.ofNat 52 M) := by
  have hb : ((Format.binary64.exponentBias : ℕ) : ℤ) = 1023 := by decide
  have hmb : Format.binary64.mantissaBits = 53 := by decide
  simp only [UnpackedFloat.pack, hb, hmb, Nat.cast_ofNat]
  have : E + 1023 + 52 = E + 1075 := by omega
  rw [this]

theorem toNat_packComponents (s : Sign) (E : BitVec 11) (F : BitVec 52) :
    (packComponents Format.binary64 s E F).toNat =
      s.toBitVec.toNat * 2 ^ 63 + E.toNat * 2 ^ 52 + F.toNat := by
  unfold packComponents
  rw [BitVec.toNat_append, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt E.isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt F.isLt, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  ring

theorem toNat_toBitVec_lt (s : Sign) : s.toBitVec.toNat < 2 := s.toBitVec.isLt

/-- The fields of a pattern assembled from a sign, an exponent field and a fraction field. -/
theorem fields_of_components {S E F : ℕ} (hS : S < 2) (hE : E < 2 ^ 11) (hF : F < 2 ^ 52) :
    expField (S * 2 ^ 63 + E * 2 ^ 52 + F) = E ∧ fracField (S * 2 ^ 63 + E * 2 ^ 52 + F) = F ∧
      (S * 2 ^ 63 + E * 2 ^ 52 + F) / 2 ^ 63 % 2 = S := by
  unfold expField fracField
  norm_num at hE hF ⊢
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem coreSign_of_components (s : Sign) {E F : ℕ} (hE : E < 2 ^ 11) (hF : F < 2 ^ 52) :
    coreSign (s.toBitVec.toNat * 2 ^ 63 + E * 2 ^ 52 + F) = s := by
  have := (fields_of_components (toNat_toBitVec_lt s) hE hF).2.2
  unfold coreSign signBit
  rw [this]
  cases s <;> rfl

theorem val_lt_of_le {M : ℕ} {E : ℤ} (hM : M < 2 ^ 53) (hE : E ≤ 971) :
    (M : ℚ) * 2 ^ E < 2 ^ 1024 := by
  have hu : (0 : ℚ) < 2 ^ E := zpow_pos (by norm_num) _
  have h1 : (M : ℚ) < 2 ^ 53 := by exact_mod_cast hM
  have h2 : (2 : ℚ) ^ E ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hE
  calc (M : ℚ) * 2 ^ E < 2 ^ 53 * 2 ^ E := by gcongr
    _ ≤ 2 ^ 53 * 2 ^ (971 : ℤ) := by gcongr
    _ = 2 ^ 1024 := by
      rw [show (971 : ℤ) = ((971 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_add]

theorem le_val_of_le {M : ℕ} {E : ℤ} (hM : 2 ^ 52 ≤ M) (hE : 972 ≤ E) :
    (2 : ℚ) ^ 1024 ≤ M * 2 ^ E := by
  have h1 : (2 : ℚ) ^ 52 ≤ M := by exact_mod_cast hM
  have h2 : (2 : ℚ) ^ (972 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) hE
  calc (2 : ℚ) ^ 1024 = (2 : ℚ) ^ 52 * (2 : ℚ) ^ (972 : ℤ) := by
        rw [show (972 : ℤ) = ((972 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_add]
    _ ≤ (M : ℚ) * 2 ^ E := by gcongr

/-- **Packing a canonical result.** Below 2^1024, core's `pack` writes the pattern that
Spec.lean reads back as the same sign and magnitude; from 2^1024 up, it writes infinity. -/
theorem pack_canon {s : Sign} {v : ℚ} {r : UnpackedFloat} (h : Canon s v r) :
    (v < 2 ^ 1024 → coreSign (UnpackedFloat.pack Format.binary64 r).toNat = s ∧
      expField (UnpackedFloat.pack Format.binary64 r).toNat < 2047 ∧
      magnitude (UnpackedFloat.pack Format.binary64 r).toNat = v) ∧
    (2 ^ 1024 ≤ v → UnpackedFloat.pack Format.binary64 r = packedInfinity Format.binary64 s) := by
  cases h with
  | zero =>
    refine ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩
    have hz : (UnpackedFloat.pack Format.binary64 (.zero s)).toNat =
        s.toBitVec.toNat * 2 ^ 63 + 0 * 2 ^ 52 + 0 := toNat_packComponents s 0 0
    obtain ⟨hE, hF, _⟩ := fields_of_components (toNat_toBitVec_lt s) (E := 0) (F := 0)
      (by norm_num) (by norm_num)
    rw [hz]
    refine ⟨coreSign_of_components s (by norm_num) (by norm_num), by omega, ?_⟩
    unfold magnitude mant
    rw [hE, hF]
    simp
  | finite M E hpos hE hM hn =>
    rw [pack_finite]
    by_cases h52 : 2 ^ 52 ≤ M
    · have hlog : M.log2 = 52 := (Nat.log2_eq_iff (by omega)).2 ⟨h52, hM⟩
      constructor
      · intro hv
        have hE971 : E ≤ 971 := by
          by_contra hc
          exact absurd (le_val_of_le h52 (by omega)) (not_le.2 hv)
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have hEb : (BitVec.ofNat 11 (E + 1075).toNat).toNat = (E + 1075).toNat := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hFb : (BitVec.ofNat 52 M).toNat = M - 2 ^ 52 := by
          rw [BitVec.toNat_ofNat]; omega
        rw [toNat_packComponents, hEb, hFb]
        have hE' : (E + 1075).toNat < 2 ^ 11 := by omega
        have hF' : M - 2 ^ 52 < 2 ^ 52 := by omega
        obtain ⟨fE, fF, _⟩ := fields_of_components (toNat_toBitVec_lt s) hE' hF'
        refine ⟨coreSign_of_components s hE' hF', by omega, ?_⟩
        unfold magnitude mant expo
        rw [fE, fF, ite_eq_right (by omega), ite_eq_right (by omega)]
        have e1 : 2 ^ 52 + (M - 2 ^ 52) = M := by omega
        have e2 : (((E + 1075).toNat : ℕ) : ℤ) - 1075 = E := by omega
        rw [e1, e2]
      · intro hv
        have hE972 : 972 ≤ E := by
          by_contra hc
          exact absurd (val_lt_of_le hM (by omega)) (not_lt.2 hv)
        rw [ite_eq_left (by omega)]
    · have hE1074 : E = -1074 := hn.resolve_left h52
      have hlog : M.log2 < 52 := (Nat.log2_lt (by omega)).2 (by omega)
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      constructor
      · intro _
        have hFb : (BitVec.ofNat 52 M).toNat = M := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [toNat_packComponents, hFb]
        have hE' : (0#11).toNat < 2 ^ 11 := by decide
        have hF' : M < 2 ^ 52 := by omega
        obtain ⟨fE, fF, _⟩ := fields_of_components (toNat_toBitVec_lt s) hE' hF'
        refine ⟨coreSign_of_components s hE' hF', by rw [fE]; decide, ?_⟩
        unfold magnitude mant expo
        rw [fE, fF, hE1074]
        simp
      · intro hv
        exact absurd (val_lt_of_le hM (by omega)) (not_lt.2 hv)

/-- The 64-bit pattern p is rnd₆₄ of y ≥ 0 with sign s, in the terms of Spec.lean: when
rnd64 y = some v, a finite pattern with sign s and magnitude v; when rnd64 y = none, the
infinity with sign s. -/
def RoundsTo (s : Sign) (y : ℚ) (p : BitVec 64) : Prop :=
  (∀ v, rnd64 y = some v →
    coreSign p.toNat = s ∧ expField p.toNat < 2047 ∧ magnitude p.toNat = v) ∧
  (rnd64 y = none → p = packedInfinity Format.binary64 s)

theorem roundsTo_of_canon {s : Sign} {y : ℚ} {r : UnpackedFloat} (h : Canon s (rnd64Val y) r) :
    RoundsTo s y (UnpackedFloat.pack Format.binary64 r) := by
  obtain ⟨h1, h2⟩ := pack_canon h
  constructor
  · intro v hv
    obtain ⟨hv1, hv2⟩ := rnd64_eq_some_iff_val.1 hv
    subst hv1
    exact h1 hv2
  · intro hv
    rw [rnd64_eq] at hv
    split_ifs at hv with hlt
    exact h2 (not_lt.1 hlt)

/-- Core's `roundWithAccuracy`, then `pack`, is rnd₆₄ (`roundWithAccuracy_canon`). -/
theorem roundsTo_roundWithAccuracy (s : Sign) {m : ℕ} {e : ℤ} {acc : Accuracy} {x : ℚ}
    (hx : 0 < x) (hd : Describes (x / 2 ^ e) (ExtendedMantissa.ofMantissaAndAccuracy m acc))
    (he : e ≤ quantumExp x) :
    RoundsTo s x
      (UnpackedFloat.pack Format.binary64 (roundWithAccuracy Format.binary64 s m e acc)) :=
  roundsTo_of_canon (roundWithAccuracy_canon s hx hd he)

/-- Every finite pattern, read by core, is a canonical value of its own sign and magnitude. -/
theorem canon_ourUnpacked {b : ℕ} (hE : expField b < 2047) :
    Canon (coreSign b) (magnitude b) (ourUnpacked b) := by
  by_cases hm : mant b = 0
  · have : magnitude b = 0 := by unfold magnitude; rw [hm]; simp
    rw [this]
    unfold ourUnpacked
    rw [ite_eq_right (by omega), dite_eq_left hm]
    exact Canon.zero
  · rw [ourUnpacked_of_finite hE hm]
    refine Canon.finite _ _ _ (neg1074_le_expo b) (mant_lt b) ?_
    by_cases hz : expField b = 0
    · right; unfold expo; rw [ite_eq_left hz]
    · left; exact two_pow_le_mant hz

/-- `Float.Model.ofBits` keeps the sign, finiteness and value of every finite pattern (it only
canonicalizes NaN). -/
theorem model_ofBits_value (u : UInt64) (hE : expField u.toNat < 2047) :
    coreSign (Float.Model.ofBits u).toBits.toNat = coreSign u.toNat ∧
      expField (Float.Model.ofBits u).toBits.toNat < 2047 ∧
      magnitude (Float.Model.ofBits u).toBits.toNat = magnitude u.toNat := by
  have h := (pack_canon (canon_ourUnpacked hE)).1 (magnitude_lt_two_pow_1024 hE)
  have e : (Float.Model.ofBits u).toBits.toNat =
      (UnpackedFloat.pack Format.binary64 (ourUnpacked u.toNat)).toNat := by
    rw [show u.toNat = u.toBitVec.toNat from rfl, ← unpack_eq_ourUnpacked]; rfl
  rw [e]
  exact h

/-! ## 4. Multiplication and division -/

/-- m · 2^e has enough bits for core's rounding when m has 53 bits or more, or e is at most
the subnormal exponent. -/
theorem le_quantumExp_of_bits {M : ℕ} {e : ℤ} (h : 2 ^ 52 ≤ M ∨ e ≤ -1074) :
    e ≤ quantumExp (M * 2 ^ e) := by
  rcases h with h | h
  · apply le_quantumExp_of_le
    rw [zpow_add₀ (by norm_num), mul_comm]
    have : (2 : ℚ) ^ 52 ≤ M := by exact_mod_cast h
    have hu : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) _
    rw [show ((52 : ℤ)) = ((52 : ℕ) : ℤ) from rfl, zpow_natCast]
    gcongr
  · exact h.trans (neg1074_le_quantumExp _)

/-- Core's multiplication of two finite floats is rnd₆₄ of the exact product, provided the
product of the significands has enough bits (true of any two binary64 operands, see
`model_mul_roundsTo`). -/
theorem mul_canon (s₁ s₂ : Sign) {m₁ m₂ : ℕ} {e₁ e₂ : ℤ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hb : 2 ^ 52 ≤ m₁ * m₂ ∨ e₁ + e₂ ≤ -1074) :
    Canon (s₁ * s₂) (rnd64Val ((m₁ * 2 ^ e₁) * (m₂ * 2 ^ e₂)))
      (UnpackedFloat.mul Format.binary64 (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂)) := by
  have hx : ((m₁ : ℚ) * 2 ^ e₁) * (m₂ * 2 ^ e₂) = ((m₁ * m₂ : ℕ) : ℚ) * 2 ^ (e₁ + e₂) := by
    rw [zpow_add₀ (by norm_num)]; push_cast; ring
  rw [hx]
  have hpos : (0 : ℚ) < ((m₁ * m₂ : ℕ) : ℚ) * 2 ^ (e₁ + e₂) := by
    have : (0 : ℚ) < ((m₁ * m₂ : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos h₁ h₂
    positivity
  apply roundWithAccuracy_canon (s₁ * s₂) hpos
  · rw [mul_div_cancel_right₀ _ (zpow_ne_zero _ (by norm_num))]
    exact describes_exact _
  · exact le_quantumExp_of_bits hb

/-- Core's division of two finite floats is rnd₆₄ of the exact quotient. No condition:
`divCore` itself makes enough bits. -/
theorem div_canon (s₁ s₂ : Sign) {m₁ m₂ : ℕ} {e₁ e₂ : ℤ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    Canon (s₁ / s₂) (rnd64Val ((m₁ * 2 ^ e₁) / (m₂ * 2 ^ e₂)))
      (UnpackedFloat.div Format.binary64 (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂)) := by
  simp only [UnpackedFloat.div, divCore]
  set t := min (e₁ - e₂)
    (Format.binary64.targetExponent (totalExponent m₁ e₁ - totalExponent m₂ e₂)) with ht
  set n := (e₁ - e₂ - t).toNat with hn
  have hn' : (n : ℤ) = e₁ - e₂ - t := by
    have : t ≤ e₁ - e₂ := min_le_left _ _
    omega
  set M := m₁ <<< n with hM
  have hu1 : (0 : ℚ) < 2 ^ e₁ := zpow_pos (by norm_num) _
  have hu2 : (0 : ℚ) < 2 ^ e₂ := zpow_pos (by norm_num) _
  have hut : (0 : ℚ) < 2 ^ t := zpow_pos (by norm_num) _
  have hm₁ : (0 : ℚ) < m₁ := by exact_mod_cast h₁
  have hm₂ : (0 : ℚ) < m₂ := by exact_mod_cast h₂
  have hx : (0 : ℚ) < (m₁ * 2 ^ e₁) / (m₂ * 2 ^ e₂) := by positivity
  apply roundWithAccuracy_canon (s₁ / s₂) hx
  · have hMq : (M : ℚ) = m₁ * 2 ^ (n : ℤ) := by
      rw [hM, Nat.shiftLeft_eq, zpow_natCast]; push_cast; ring
    have key : (m₁ * 2 ^ e₁) / (m₂ * 2 ^ e₂) / 2 ^ t =
        ((M / m₂ : ℕ) : ℚ) + ((M % m₂ : ℕ) : ℚ) / m₂ := by
      have hdm : ((M / m₂ : ℕ) : ℚ) * m₂ + ((M % m₂ : ℕ) : ℚ) = M := by
        exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod M m₂)
      have hz : (2 : ℚ) ^ e₁ = 2 ^ (n : ℤ) * 2 ^ e₂ * 2 ^ t := by
        rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), hn']; ring_nf
      rw [hz]
      field_simp
      rw [← hMq]
      linarith [hdm]
    rw [key]
    exact describes_fraction _ _ _ (Nat.mod_lt _ h₂)
  · -- t is at most the spacing at the quotient
    refine (min_le_right _ _).trans ?_
    rw [targetExponent_binary64]
    refine max_le ?_ (neg1074_le_quantumExp _)
    apply le_quantumExp_of_le
    unfold totalExponent
    have hL1 : 2 ^ m₁.log2 ≤ m₁ := Nat.log2_self_le (by omega)
    have hL2 : m₂ < 2 ^ (m₂.log2 + 1) := Nat.lt_log2_self
    have hL1q : (2 : ℚ) ^ (m₁.log2 : ℤ) ≤ m₁ := by rw [zpow_natCast]; exact_mod_cast hL1
    have hL2q : (m₂ : ℚ) < 2 ^ ((m₂.log2 : ℤ) + 1) := by
      have e : ((m₂.log2 : ℤ) + 1) = ((m₂.log2 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e, zpow_natCast]; exact_mod_cast hL2
    have hz : (2 : ℚ) ^ ((m₁.log2 : ℤ) + 1 + e₁ - ((m₂.log2 : ℤ) + 1 + e₂) - 53 + 52) =
        2 ^ (m₁.log2 : ℤ) * 2 ^ e₁ / (2 ^ ((m₂.log2 : ℤ) + 1) * 2 ^ e₂) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
      ring_nf
    rw [hz]
    have hp1 : (0 : ℚ) < 2 ^ ((m₂.log2 : ℤ) + 1) := zpow_pos (by norm_num) _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : (2 : ℚ) ^ (m₁.log2 : ℤ) * 2 ^ e₁ ≤ m₁ * 2 ^ e₁ :=
      mul_le_mul_of_nonneg_right hL1q hu1.le
    have a2 : (m₂ : ℚ) * 2 ^ e₂ ≤ 2 ^ ((m₂.log2 : ℤ) + 1) * 2 ^ e₂ :=
      mul_le_mul_of_nonneg_right hL2q.le hu2.le
    exact mul_le_mul a1 a2 (by positivity) (by positivity)

/-- **Multiplication.** For two finite nonzero doubles, core's `Float.Model.mul` returns
rnd₆₄ of the exact product of the magnitudes, with the product of the signs. -/
theorem model_mul_roundsTo (f g : Float.Model) (hf : expField f.toBits.toNat < 2047)
    (hf0 : mant f.toBits.toNat ≠ 0) (hg : expField g.toBits.toNat < 2047)
    (hg0 : mant g.toBits.toNat ≠ 0) :
    RoundsTo (coreSign f.toBits.toNat * coreSign g.toBits.toNat)
      (magnitude f.toBits.toNat * magnitude g.toBits.toNat) (f * g).toBits.toBitVec := by
  show RoundsTo _ _ (UnpackedFloat.pack Format.binary64
    (UnpackedFloat.mul Format.binary64 f.unpack g.unpack))
  rw [model_unpack, model_unpack, ourUnpacked_of_finite hf hf0, ourUnpacked_of_finite hg hg0]
  apply roundsTo_of_canon
  apply mul_canon
  by_cases h1 : expField f.toBits.toNat = 0
  · by_cases h2 : expField g.toBits.toNat = 0
    · right
      unfold expo; rw [ite_eq_left h1, ite_eq_left h2]; norm_num
    · left
      have := two_pow_le_mant h2
      calc 2 ^ 52 ≤ mant g.toBits.toNat := this
        _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hf0)
  · left
    have := two_pow_le_mant h1
    calc 2 ^ 52 ≤ mant f.toBits.toNat := this
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hg0)

/-- **Division.** For two finite nonzero doubles, core's `Float.Model.div` returns rnd₆₄ of
the exact quotient of the magnitudes, with the quotient of the signs. -/
theorem model_div_roundsTo (f g : Float.Model) (hf : expField f.toBits.toNat < 2047)
    (hf0 : mant f.toBits.toNat ≠ 0) (hg : expField g.toBits.toNat < 2047)
    (hg0 : mant g.toBits.toNat ≠ 0) :
    RoundsTo (coreSign f.toBits.toNat / coreSign g.toBits.toNat)
      (magnitude f.toBits.toNat / magnitude g.toBits.toNat) (f / g).toBits.toBitVec := by
  show RoundsTo _ _ (UnpackedFloat.pack Format.binary64
    (UnpackedFloat.div Format.binary64 f.unpack g.unpack))
  rw [model_unpack, model_unpack, ourUnpacked_of_finite hf hf0, ourUnpacked_of_finite hg hg0]
  exact roundsTo_of_canon (div_canon _ _ _ _)

/-- **Every positive rational.** Core has no rounding function from ℚ, but its division of
the exact numerator by the exact denominator is one, and it is rnd₆₄. -/
theorem roundsTo_div_num_den {y : ℚ} (hy : 0 < y) :
    RoundsTo .positive y (UnpackedFloat.pack Format.binary64
      (UnpackedFloat.div Format.binary64
        (.finite .positive y.num.toNat 0 (by have := Rat.num_pos.2 hy; omega))
        (.finite .positive y.den 0 y.den_pos))) := by
  have hc := div_canon .positive .positive (e₁ := 0) (e₂ := 0)
    (by have := Rat.num_pos.2 hy; omega : 0 < y.num.toNat) y.den_pos
  have hy' : ((y.num.toNat : ℕ) : ℚ) * 2 ^ (0 : ℤ) / ((y.den : ℚ) * 2 ^ (0 : ℤ)) = y := by
    have hn : ((y.num.toNat : ℕ) : ℚ) = (y.num : ℚ) := by
      have : (0 : ℤ) ≤ y.num := (Rat.num_pos.2 hy).le
      exact_mod_cast Int.toNat_of_nonneg this
    rw [zpow_zero, mul_one, mul_one, hn, Rat.num_div_den]
  rw [hy'] at hc
  exact roundsTo_of_canon hc

/-! ## 5. Decimal to binary, in the model -/

/-- Below 2^−1075, rnd₆₄ is 0. -/
theorem rnd64Val_of_lt {y : ℚ} (h0 : 0 < y) (h : y < 2 ^ (-1075 : ℤ)) : rnd64Val y = 0 := by
  have hq : quantumExp y = -1074 := by
    refine le_antisymm (quantumExp_le_of_lt h0 le_rfl (h.trans ?_)) (neg1074_le_quantumExp y)
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  unfold rnd64Val
  rw [hq]
  have hr : roundHalfEven (y / 2 ^ (-1074 : ℤ)) = 0 := by
    apply roundHalfEven_eq_of_abs_lt
    have hu : (0 : ℚ) < 2 ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
    have h2 : (2 : ℚ) ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) / 2 := by
      rw [show (-1075 : ℤ) = -1074 - 1 by norm_num, zpow_sub₀ (by norm_num), zpow_one]
    rw [abs_lt]
    constructor
    · have : 0 < y / 2 ^ (-1074 : ℤ) := div_pos h0 hu
      rw [Int.cast_zero, sub_zero]; linarith
    · rw [h2] at h
      have : y / 2 ^ (-1074 : ℤ) < 1 / 2 := by
        rw [div_lt_iff₀ hu]; linarith
      rw [Int.cast_zero, sub_zero]; linarith
  rw [hr]
  simp

/-- From 2^1024 up, rnd₆₄ is infinity. -/
theorem rnd64_of_le {y : ℚ} (h : 2 ^ 1024 ≤ y) : rnd64 y = none := by
  have hq : quantumExp ((2 : ℚ) ^ 1024) = 972 := by
    apply quantumExp_eq (by norm_num)
    · rw [show (972 + 52 : ℤ) = ((1024 : ℕ) : ℤ) from rfl, zpow_natCast]
    · rw [show (972 + 53 : ℤ) = ((1025 : ℕ) : ℤ) from rfl, zpow_natCast]
      exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
  have hv : rnd64Val ((2 : ℚ) ^ 1024) = 2 ^ 1024 := by
    unfold rnd64Val
    rw [hq]
    have : (2 : ℚ) ^ 1024 / 2 ^ (972 : ℤ) = ((2 ^ 52 : ℤ) : ℚ) := by
      rw [show (972 : ℤ) = ((972 : ℕ) : ℤ) from rfl, zpow_natCast, div_eq_iff (by positivity),
        Int.cast_pow, Int.cast_ofNat, ← pow_add]
    rw [this, roundHalfEven_intCast, show (972 : ℤ) = ((972 : ℕ) : ℤ) from rfl, zpow_natCast,
      Int.cast_pow, Int.cast_ofNat, ← pow_add]
  have := rnd64Val_mono (by positivity) h
  rw [hv] at this
  rw [rnd64_eq, ite_eq_right (not_lt.2 this)]

theorem pow_exponentBits : (2 : ℤ) ^ Format.binary64.exponentBits = 2048 := by decide

theorem mantissaBits_eq : Format.binary64.mantissaBits = 53 := by decide

/-- **Core's decimal to binary conversion is rnd₆₄.** For every natural m and integer e,
`UnpackedFloat.ofScientific`, the function behind `Float.Model.ofScientific`, rounds the exact
value m · 10^e as rnd₆₄ does, including its two shortcuts for huge and tiny exponents. -/
theorem ofScientific_roundsTo (m : ℕ) (e : ℤ) :
    RoundsTo .positive (m * 10 ^ e)
      (UnpackedFloat.pack Format.binary64 (UnpackedFloat.ofScientific Format.binary64 m e)) := by
  unfold UnpackedFloat.ofScientific
  by_cases hm : m = 0
  · rw [dite_eq_left hm]
    apply roundsTo_of_canon
    have : rnd64Val ((m : ℚ) * 10 ^ e) = 0 := by rw [hm]; simp [rnd64Val_zero]
    rw [this]
    exact Canon.zero
  rw [dite_eq_right hm]
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  have hy : (0 : ℚ) < m * 10 ^ e := by positivity
  rw [pow_exponentBits]
  by_cases hbig : e > 2048
  · rw [ite_eq_left hbig]
    have hnone : rnd64 (m * 10 ^ e) = none := by
      apply rnd64_of_le
      have h1 : (2 : ℚ) ^ 1024 ≤ 10 ^ (1024 : ℤ) := by
        rw [show (1024 : ℤ) = ((1024 : ℕ) : ℤ) from rfl, zpow_natCast]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h2 : (10 : ℚ) ^ (1024 : ℤ) ≤ 10 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h3 : (10 : ℚ) ^ e ≤ m * 10 ^ e := by
        have : (0 : ℚ) < 10 ^ e := zpow_pos (by norm_num) _
        exact le_mul_of_one_le_left this.le hm1
      exact h1.trans (h2.trans h3)
    refine ⟨fun v hv => ?_, fun _ => rfl⟩
    rw [hnone] at hv
    cases hv
  rw [ite_eq_right hbig]
  by_cases hsmall : e < -(2048 + (m.log2 : ℤ))
  · rw [ite_eq_left hsmall]
    apply roundsTo_of_canon
    have : rnd64Val ((m : ℚ) * 10 ^ e) = 0 := by
      apply rnd64Val_of_lt hy
      -- m < 2^(L+1) and 10^e ≤ 2^e ≤ 2^(−2049−L)
      have hL : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
      have hLq : (m : ℚ) < 2 ^ ((m.log2 : ℤ) + 1) := by
        have e' : ((m.log2 : ℤ) + 1) = ((m.log2 + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e', zpow_natCast]; exact_mod_cast hL
      have hneg : e ≤ 0 := by omega
      have h10 : (10 : ℚ) ^ e ≤ 2 ^ e := by
        obtain ⟨k, hk⟩ : ∃ k : ℕ, e = -(k : ℤ) := ⟨e.natAbs, by omega⟩
        rw [hk, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h2 : (2 : ℚ) ^ e ≤ 2 ^ (-(2049 : ℤ) - m.log2) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hu : (0 : ℚ) < 10 ^ e := zpow_pos (by norm_num) _
      calc (m : ℚ) * 10 ^ e < 2 ^ ((m.log2 : ℤ) + 1) * 10 ^ e := by gcongr
        _ ≤ 2 ^ ((m.log2 : ℤ) + 1) * 2 ^ (-(2049 : ℤ) - m.log2) := by gcongr; linarith
        _ = 2 ^ (-2048 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; ring_nf
        _ < 2 ^ (-1075 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    rw [this]
    exact Canon.zero
  rw [ite_eq_right hsmall]
  by_cases he : 0 ≤ e
  · rw [ite_eq_left he]
    apply roundsTo_of_canon
    have hpos : 0 < m <<< Format.binary64.mantissaBits := by
      rw [Nat.shiftLeft_eq]; positivity
    have h10 : 0 < 10 ^ e.toNat := Nat.pow_pos (by norm_num)
    have hb : 2 ^ 52 ≤ (m <<< Format.binary64.mantissaBits) * 10 ^ e.toNat ∨
        -(Format.binary64.mantissaBits : ℤ) + 0 ≤ -1074 := by
      left
      rw [mantissaBits_eq, Nat.shiftLeft_eq]
      have : 1 ≤ m * 10 ^ e.toNat := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc 2 ^ 52 ≤ 2 ^ 53 := by norm_num
        _ ≤ 2 ^ 53 * (m * 10 ^ e.toNat) := Nat.le_mul_of_pos_right _ this
        _ = m * 2 ^ 53 * 10 ^ e.toNat := by ring
    have := mul_canon .positive .positive hpos h10 hb
    convert this using 2
    rw [mantissaBits_eq, Nat.shiftLeft_eq]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_zero, mul_one, zpow_neg]
    have : (10 : ℚ) ^ e = 10 ^ e.toNat := by
      rw [← zpow_natCast]; congr 1; omega
    rw [this]
    field_simp
  · rw [ite_eq_right he]
    apply roundsTo_of_canon
    have h10 : 0 < 10 ^ (-e).toNat := Nat.pow_pos (by norm_num)
    have := div_canon .positive .positive (e₁ := 0) (e₂ := 0) (Nat.pos_of_ne_zero hm) h10
    convert this using 2
    push_cast
    have : (10 : ℚ) ^ e = ((10 : ℚ) ^ (-e).toNat)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]; congr 1; omega
    rw [this, mul_one, mul_one, div_eq_mul_inv]

/-- **Decimal to binary, `Float.Model`.** For every natural d and integer k,
`Float.Model.ofScientific d k` is rnd₆₄ of d · 10^k (`ofScientific_roundsTo`). -/
theorem model_ofScientific_roundsTo (d : ℕ) (k : ℤ) :
    RoundsTo .positive (d * 10 ^ k) (Float.Model.ofScientific d k).toBits.toBitVec :=
  ofScientific_roundsTo d k

theorem lt_two_pow_63_of_coreSign {b : ℕ} (hb : b < 2 ^ 64) (h : coreSign b = .positive) :
    b < 2 ^ 63 := by
  unfold coreSign signBit at h
  by_contra hc
  have : b / 2 ^ 63 % 2 = 1 := by omega
  rw [this] at h
  exact absurd h (by decide)

theorem model_eq_of_toBitVec {f g : Float.Model} (h : f.toBits.toBitVec = g.toBits.toBitVec) :
    f = g := by
  obtain ⟨⟨a⟩, ha⟩ := f
  obtain ⟨⟨b⟩, hb⟩ := g
  simp only at h
  subst h
  rfl

/-- **The headline, in Spec.lean's own terms.** `Float.Model.ofScientific d k` is the
nonnegative finite pattern of magnitude v when rnd64 (d · 10^k) = some v, and
`Float.Model.inf` when rnd64 (d · 10^k) = none. (By `magnitude_injective`, the pattern is
the only one with that magnitude.) -/
theorem model_ofScientific_eq_rnd64 (d : ℕ) (k : ℤ) :
    (∀ v, rnd64 (d * 10 ^ k) = some v →
      (Float.Model.ofScientific d k).toBits.toNat < 2 ^ 63 ∧
      expField (Float.Model.ofScientific d k).toBits.toNat < 2047 ∧
      magnitude (Float.Model.ofScientific d k).toBits.toNat = v) ∧
    (rnd64 (d * 10 ^ k) = none → Float.Model.ofScientific d k = Float.Model.inf) := by
  obtain ⟨h1, h2⟩ := model_ofScientific_roundsTo d k
  refine ⟨fun v hv => ?_, fun hv => model_eq_of_toBitVec (h2 hv)⟩
  obtain ⟨hs, hE, hmag⟩ := h1 v hv
  exact ⟨lt_two_pow_63_of_coreSign (Float.Model.ofScientific d k).toBits.toBitVec.isLt hs, hE, hmag⟩

/-- With the bits named: if rnd64 (d · 10^k) is the magnitude of the nonnegative finite pattern
b, then `Float.Model.ofScientific d k` is exactly b. -/
theorem model_ofScientific_toBits {d : ℕ} {k : ℤ} {b : ℕ} (hb : b < 2 ^ 63)
    (hE : expField b < 2047) (h : rnd64 (d * 10 ^ k) = some (magnitude b)) :
    (Float.Model.ofScientific d k).toBits.toNat = b := by
  obtain ⟨h1, h2, h3⟩ := (model_ofScientific_eq_rnd64 d k).1 _ h
  exact magnitude_injective h1 h2 hb hE h3

/-! ## 6. `Float` itself: `Float.ofScientific`, behind every `Float` literal -/

/-- Core's `round` (exact input, any exponent) is rnd₆₄. -/
theorem round_canon (s : Sign) {m : ℕ} (e : ℤ) (hm : m ≠ 0) :
    Canon s (rnd64Val (m * 2 ^ e)) (UnpackedFloat.round Format.binary64 s m e) := by
  have hu : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) _
  have hx : (0 : ℚ) < m * 2 ^ e := by
    have : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    positivity
  have hxe : (m : ℚ) * 2 ^ e / 2 ^ e = m := mul_div_cancel_right₀ _ hu.ne'
  have ht := targetExponent_eq_quantumExp_of_ne_zero hm (x := m * 2 ^ e) (e := e)
    (by rw [hxe]) (by rw [hxe]; linarith)
  unfold UnpackedFloat.round decreaseExponent
  dsimp only
  rw [ht]
  apply roundWithAccuracy_canon s hx
  · have : (m : ℚ) * 2 ^ e / 2 ^ (e - ((e - quantumExp ((m : ℚ) * 2 ^ e)).toNat : ℕ)) =
        ((m <<< (e - quantumExp ((m : ℚ) * 2 ^ e)).toNat : ℕ) : ℚ) := by
      rw [Nat.shiftLeft_eq, zpow_sub₀ (by norm_num), zpow_natCast]
      push_cast
      field_simp
    rw [this]
    exact describes_exact _
  · omega

/-- Core's conversion of a positive natural is rnd₆₄. -/
theorem ofNat_canon {n : ℕ} (hn : n ≠ 0) :
    Canon .positive (rnd64Val n) (UnpackedFloat.ofNat Format.binary64 n) := by
  have hc : compare (n : ℤ) 0 = .gt := compare_gt_iff_gt.2 (by omega)
  simp only [UnpackedFloat.ofNat, UnpackedFloat.ofInt, UnpackedFloat.normalize, hc,
    Int.toNat_natCast]
  simpa using round_canon .positive 0 hn

/-- An integer below 2^53 is a double. -/
theorem rnd64Val_natCast {n : ℕ} (hn : n < 2 ^ 53) : rnd64Val n = n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simpa using rnd64Val_zero
  have hpos : (0 : ℚ) < n := by exact_mod_cast h0
  have hq : quantumExp (n : ℚ) ≤ 0 :=
    quantumExp_le_of_lt hpos (by norm_num) (by
      rw [zero_add, show (53 : ℤ) = ((53 : ℕ) : ℤ) from rfl, zpow_natCast]; exact_mod_cast hn)
  set q := quantumExp (n : ℚ)
  have hint : (n : ℚ) / 2 ^ q = ((n * 2 ^ (-q).toNat : ℕ) : ℤ) := by
    have : (2 : ℚ) ^ q = ((2 : ℚ) ^ (-q).toNat)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]; congr 1; omega
    rw [this]
    push_cast
    rw [div_inv_eq_mul]
  unfold rnd64Val
  rw [hint, roundHalfEven_intCast]
  have : (2 : ℚ) ^ q * 2 ^ (-q).toNat = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    rw [show q + (((-q).toNat : ℕ) : ℤ) = 0 by omega, zpow_zero]
  push_cast
  rw [mul_assoc, mul_comm _ (2 ^ q), this, mul_one]

/-- The pattern b is positive and normal, with value 10^e, checked over ℕ. -/
def isPow10Pattern (b e : ℕ) : Bool :=
  decide (b < 2 ^ 63) && decide (expField b ≠ 0) && decide (expField b < 2047) &&
    (if 0 ≤ expo b then decide (mant b * 2 ^ (expo b).toNat = 10 ^ e)
     else decide (mant b = 10 ^ e * 2 ^ (-expo b).toNat))

theorem of_isPow10Pattern {b e : ℕ} (h : isPow10Pattern b e = true) :
    b < 2 ^ 63 ∧ expField b ≠ 0 ∧ expField b < 2047 ∧ magnitude b = 10 ^ e := by
  unfold isPow10Pattern at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  unfold magnitude
  split at h4
  · rename_i hz
    simp only [decide_eq_true_eq] at h4
    rw [show expo b = (((expo b).toNat : ℕ) : ℤ) by omega, zpow_natCast]
    exact_mod_cast h4
  · rename_i hz
    simp only [decide_eq_true_eq] at h4
    obtain ⟨k, hk⟩ : ∃ k, (-expo b).toNat = k := ⟨_, rfl⟩
    have hk2 : expo b = -(k : ℤ) := by omega
    rw [h4, hk, hk2, zpow_neg, zpow_natCast]
    push_cast
    field_simp

/-- The 23 constants of `Float.exactlyRepresentablePowersOfTen` are 10^0 to 10^22, checked
by the kernel (`decide +kernel`, no `native_decide`). -/
theorem pow10_table : ∀ i : Fin 23,
    isPow10Pattern (Float.exactlyRepresentablePowersOfTen[i.val]'(by
      simp [Float.exactlyRepresentablePowersOfTen])).toBits.toNat i.val = true := by
  decide +kernel

theorem mant_ne_zero_of_magnitude {b : ℕ} (h : magnitude b ≠ 0) : mant b ≠ 0 := by
  intro h0; apply h; unfold magnitude; rw [h0]; simp

/-- **Decimal to binary, `Float`.** For every natural m, sign flag s and natural e,
`Float.ofScientific m s e` (what the literal `m.ddd` or `mEe` means, through the
`OfScientific Float` instance) is rnd₆₄ of m · 10^(±e). This covers both branches of its
definition: the fast path through `Float` multiplication or division by an exact power of
ten, and the slow path through `Float.Model.ofScientific`. It is a statement about the
logical definition; at run time those operations are compiled to C (see the module doc). -/
theorem float_ofScientific_roundsTo (m : ℕ) (s : Bool) (e : ℕ) :
    RoundsTo .positive (m * 10 ^ (if s then -(e : ℤ) else (e : ℤ)))
      (Float.ofScientific m s e).toBits.toBitVec := by
  by_cases h : m < 2 ^ 53 ∧ e ≤ 22
  · have hfast : Float.ofScientific m s e =
        (if s then m.toUInt64.toFloat / Float.exactlyRepresentablePowersOfTen[e]'(by
            simp [Float.exactlyRepresentablePowersOfTen]; omega)
         else m.toUInt64.toFloat * Float.exactlyRepresentablePowersOfTen[e]'(by
            simp [Float.exactlyRepresentablePowersOfTen]; omega)) := by
      unfold Float.ofScientific
      rw [dite_eq_left h]
    have hp := of_isPow10Pattern (pow10_table ⟨e, by omega⟩)
    simp only at hp
    rw [hfast]
    -- the power of ten, as a `Float`
    generalize Float.exactlyRepresentablePowersOfTen[e]'_ = P at hp ⊢
    simp only [Float.toBits] at hp
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
    have hP0 : mant P.toModel.toBits.toNat ≠ 0 :=
      mant_ne_zero_of_magnitude (by rw [hp4]; positivity)
    have hPs : coreSign P.toModel.toBits.toNat = .positive := by
      unfold coreSign signBit
      have : P.toModel.toBits.toNat / 2 ^ 63 % 2 = 0 := by omega
      rw [this]; rfl
    have hPu : P.toModel.unpack = .finite .positive (mant P.toModel.toBits.toNat)
        (expo P.toModel.toBits.toNat) (Nat.pos_of_ne_zero hP0) := by
      rw [model_unpack, ourUnpacked_of_finite hp3 hP0, hPs]
    by_cases hm : m = 0
    · -- 0 · 10^(±e) = 0
      subst hm
      have hz : ((0 : ℕ).toUInt64.toFloat).toModel.unpack = .zero .positive := rfl
      have h0 : rnd64Val ((((0 : ℕ) : ℚ)) * 10 ^ (if s then -(e : ℤ) else (e : ℤ))) = 0 := by
        simpa using rnd64Val_zero
      cases s
      · show RoundsTo _ _ (UnpackedFloat.pack Format.binary64
          (UnpackedFloat.mul Format.binary64 _ P.toModel.unpack))
        rw [hz, hPu]
        apply roundsTo_of_canon
        rw [h0]
        exact Canon.zero
      · show RoundsTo _ _ (UnpackedFloat.pack Format.binary64
          (UnpackedFloat.div Format.binary64 _ P.toModel.unpack))
        rw [hz, hPu]
        apply roundsTo_of_canon
        rw [h0]
        exact Canon.zero
    · -- m as a `Float` is exact
      have hm64 : m.toUInt64.toNat = m := by simp; omega
      have hM := ofNat_canon (n := m) hm
      rw [rnd64Val_natCast h.1] at hM
      obtain ⟨hM1, _⟩ := pack_canon hM
      obtain ⟨hMs, hME, hMmag⟩ := hM1 (by
        have : (m : ℚ) < 2 ^ 53 := by exact_mod_cast h.1
        exact this.trans (pow_lt_pow_right₀ (by norm_num) (by norm_num)))
      have hMbits : (m.toUInt64.toFloat).toModel.toBits.toBitVec =
          UnpackedFloat.pack Format.binary64 (UnpackedFloat.ofNat Format.binary64 m) := by
        show UnpackedFloat.pack _ (UnpackedFloat.ofNat _ m.toUInt64.toNat) = _
        rw [hm64]
      have hbits : (m.toUInt64.toFloat).toModel.toBits.toNat =
          (UnpackedFloat.pack Format.binary64 (UnpackedFloat.ofNat Format.binary64 m)).toNat := by
        rw [← hMbits]; rfl
      rw [← hbits] at hMs hME hMmag
      have hM0 : mant (m.toUInt64.toFloat).toModel.toBits.toNat ≠ 0 :=
        mant_ne_zero_of_magnitude (by rw [hMmag]; exact_mod_cast hm)
      cases s
      · have := model_mul_roundsTo _ P.toModel hME hM0 hp3 hP0
        rw [hMs, hMmag, hPs, hp4, show Sign.positive * Sign.positive = .positive from rfl] at this
        show RoundsTo _ _ ((m.toUInt64.toFloat).toModel * P.toModel).toBits.toBitVec
        simpa using this
      · have := model_div_roundsTo _ P.toModel hME hM0 hp3 hP0
        rw [hMs, hMmag, hPs, hp4, show Sign.positive / Sign.positive = .positive from rfl] at this
        show RoundsTo _ _ ((m.toUInt64.toFloat).toModel / P.toModel).toBits.toBitVec
        simpa [div_eq_mul_inv] using this
  · have hslow : Float.ofScientific m s e =
        Float.ofModel (Float.Model.ofScientific m (if s then -(e : ℤ) else (e : ℤ))) := by
      unfold Float.ofScientific
      rw [dite_eq_right h]
      cases s <;> simp [Int.negOfNat_eq]
    rw [hslow]
    exact model_ofScientific_roundsTo m _

/-- **The headline for `Float`, in Spec.lean's own terms.** -/
theorem float_ofScientific_eq_rnd64 (m : ℕ) (s : Bool) (e : ℕ) :
    let y : ℚ := m * 10 ^ (if s then -(e : ℤ) else (e : ℤ))
    (∀ v, rnd64 y = some v →
      (Float.ofScientific m s e).toBits.toNat < 2 ^ 63 ∧
      expField (Float.ofScientific m s e).toBits.toNat < 2047 ∧
      magnitude (Float.ofScientific m s e).toBits.toNat = v) ∧
    (rnd64 y = none → Float.ofScientific m s e = Float.inf) := by
  intro y
  obtain ⟨h1, h2⟩ := float_ofScientific_roundsTo m s e
  refine ⟨fun v hv => ?_, fun hv => ?_⟩
  · obtain ⟨hs, hE, hmag⟩ := h1 v hv
    exact ⟨lt_two_pow_63_of_coreSign (Float.ofScientific m s e).toBits.toBitVec.isLt hs, hE, hmag⟩
  · have := model_eq_of_toBitVec (f := (Float.ofScientific m s e).toModel) (g := Float.Model.inf)
      (h2 hv)
    calc Float.ofScientific m s e = Float.ofModel (Float.ofScientific m s e).toModel := rfl
      _ = Float.ofModel Float.Model.inf := by rw [this]
      _ = Float.inf := rfl

/-- The sign and exponent that `Float.ofScientific` takes for d · 10^k. -/
theorem zpow_ofScientific_args (k : ℤ) :
    (if decide (k < 0) then -(k.natAbs : ℤ) else (k.natAbs : ℤ)) = k := by
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

/-- The same for `Float.ofScientific d (k < 0) |k|`, what the literal for d · 10^k means. -/
theorem float_ofScientific_toBits {d : ℕ} {k : ℤ} {b : ℕ} (hb : b < 2 ^ 63)
    (hE : expField b < 2047) (h : rnd64 (d * 10 ^ k) = some (magnitude b)) :
    (Float.ofScientific d (decide (k < 0)) k.natAbs).toBits.toNat = b := by
  have h' := h
  rw [← zpow_ofScientific_args k] at h'
  obtain ⟨h1, h2, h3⟩ := (float_ofScientific_eq_rnd64 d (decide (k < 0)) k.natAbs).1 _ h'
  exact magnitude_injective h1 h2 hb hE h3

/-- **Core reads our shortest output back.** If (d, k) is mode 0's answer for the positive
finite double b (`IsShortest`, which `short_correct` proves of Cox's Short), then Lean core's
own decimal to binary conversion, in the model and for `Float` literals, returns exactly the
bits b. -/
theorem isShortest_model_ofScientific {b d : ℕ} {k : ℤ} (hb : b < 2 ^ 63)
    (hE : expField b < 2047) (h : IsShortest (magnitude b) d k) :
    (Float.Model.ofScientific d k).toBits.toNat = b ∧
      (Float.ofScientific d (decide (k < 0)) k.natAbs).toBits.toNat = b :=
  ⟨model_ofScientific_toBits hb hE h.round_trips, float_ofScientific_toBits hb hE h.round_trips⟩

end Uscale.CoreModel
