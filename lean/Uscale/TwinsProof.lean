/-
The word-level twins meet the specs (docs/PROOF.md, theorem map).

`short_digits` and `fixed_width` (Twins.lean) are what the C computes, line by line. They are
`short_q` (Short.lean) and `fixed_width_q` (Fixed.lean) with each exact `(uscaleQ x e p).toNat`
replaced by the optimized 64-bit `uscale x (prescale e p (log2_pow10 p))`, and, in FixedWidth,
Int.log 10 (2^(e+63)) replaced by its fixed-point twin `log10_pow2 (e + 63)`.

What this file proves:
* `short_digits_eq`: on a positive finite pattern, short_digits b = short_q (unpack64 b);
* `short_correct : ShortCorrect short_digits`;
* `fixed_width_eq`: on a positive finite pattern and 1 ≤ n ≤ 18,
  fixed_width b n = fixed_width_q (unpack64 b) n;
* `fixed_correct : FixedCorrect fixed_width`;
* `dtoa_mode0_correct`, `dtoa_mode2_correct`, `dtoa_mode3_correct`: the router twin `dtoa`
  meets SPEC_01 to SPEC_04 (`DtoaMode0Correct` and so on, Spec.lean). Mode 3 is
  `dtoa_mode3_fast_correct` (Mode3Fast.lean), which makes its own uscale call exact the same
  way, with `shiftOk` tested by the router itself.

How. Every uscale call is exact (`uscale_correct_of_shiftOk`, FastRange.lean) once its input
x is a 63- or 64-bit multiple of 2^9 and the shift is in range:
* the inputs: unpack64 returns 2^63 ≤ m < 2^64 with 2^z ∣ m, z = short_z m e ≥ 11
  (`short_unpack`, `short_z_eq`); then Fast.lean's `fast_input_*` lemmas cover m, max and min,
  and min = 2^63 − 2^9 for a skewed power of two;
* the shift: unpack64's e lies in [−1137, 960] (`unpack64_exp_range`), and on that range each of
  Short's three ways of choosing p, and FixedWidth's p for 1 ≤ n ≤ 18, passes `shiftOk`
  (FastRange.lean's kernel-checked tables).
Logs.lean's `log10_pow2_eq` covers e + 63 ∈ [−1074, 1023].

What this does not say: anything about the C itself. The C follows these twins line by line;
that correspondence is checked by structure and testing, not by proof (README.md).
-/
import Uscale.Twins
import Uscale.Short
import Uscale.Fixed
import Uscale.FastRange

namespace Uscale

/-! ## The fast uscale, as a natural number -/

/-- `uscale_correct_of_shiftOk` read in ℕ: the word-level uscale is (uscaleQ x e p).toNat. -/
theorem uscale_eq_toNat {x : ℕ} {e p : ℤ} (hx1 : 2 ^ 62 ≤ x) (hx2 : x < 2 ^ 64)
    (hx9 : 2 ^ 9 ∣ x) (h : shiftOk e p = true) :
    uscale x (prescale e p (log2_pow10 p)) = (uscaleQ x e p).toNat := by
  have := uscale_correct_of_shiftOk x e p hx1 hx2 hx9 h
  omega

/-! ## What unpack64 returns -/

/-- unpack64's exponent on a positive finite pattern: e ∈ [−1085, 960] for a normal,
e = −1074 − (64 − size (mant b)) ∈ [−1137, −1086] for a subnormal. -/
theorem unpack64_exp_range {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) :
    -1137 ≤ (unpack64 b).2 ∧ (unpack64 b).2 ≤ 960 := by
  by_cases h : expField b = 0
  · rw [unpack64_subnormal h hm]
    have h1 := size_mant_le h
    have h2 : 0 < Nat.size (mant b) := Nat.size_pos.mpr hm
    dsimp only
    omega
  · rw [unpack64_normal h]
    have h1 := neg1074_le_expo b
    have h2 := expo_le hE
    dsimp only
    omega

theorem unpack64_normal' {b : ℕ} :
    expField b ≠ 0 → (unpack64 b).1 = mant b * 2 ^ 11 ∧ (unpack64 b).2 = expo b - 11 := by
  intro h; rw [unpack64_normal h]; exact ⟨rfl, rfl⟩

theorem unpack64_subnormal' {b : ℕ} (hm : 0 < mant b) :
    expField b = 0 → (unpack64 b).1 = mant b * 2 ^ (64 - Nat.size (mant b)) ∧
      (unpack64 b).2 = -1074 - ((64 - Nat.size (mant b) : ℕ) : ℤ) := by
  intro h; rw [unpack64_subnormal h hm]; exact ⟨rfl, rfl⟩

/-- m has z = short_z m e zero bits at the bottom. -/
theorem unpack64_dvd {b : ℕ} (hm : 0 < mant b) :
    2 ^ short_z (unpack64 b).1 (unpack64 b).2 ∣ (unpack64 b).1 := by
  obtain ⟨s, hms, he, _, hsn, hss⟩ := short_unpack hm unpack64_normal' (unpack64_subnormal' hm)
  rw [short_z_eq hm unpack64_normal' (unpack64_subnormal' hm) he hsn hss, hms]
  exact Dvd.intro_left _ rfl

/-! ## Short -/

section Short

variable {m : ℕ} {e : ℤ}

theorem short_z_ge : 11 ≤ short_z m e := by
  unfold short_z; split_ifs <;> omega

theorem short_skew_true (h : short_skew m e = true) : m = 2 ^ 63 ∧ -1085 < e := by
  simpa only [short_skew, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using h

/-- Short's p passes `shiftOk` for every e that unpack64 returns: the skewed, normal and
subnormal choices of p are FastRange.lean's three tables. -/
theorem short_p_shiftOk (he1 : -1137 ≤ e) (he2 : e ≤ 960) : shiftOk e (short_p m e) = true := by
  unfold short_p short_z
  cases hk : short_skew m e
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hlt : e < -1085
    · rw [ite_eq_left hlt]
      have hz : ((11 + (-1085 - e).toNat : ℕ) : ℤ) = 11 + (-1085 - e) := by omega
      rw [hz]
      exact short_shiftOk_subnormal he1 (by omega)
    · rw [ite_eq_right hlt]
      exact short_shiftOk_normal (by omega) he2
  · simp only [ite_true]
    have := (short_skew_true hk).2
    exact short_shiftOk_skewed (by omega) he2

/-- Short's three uscale calls are exact. -/
theorem short_uscale_eq (hm1 : 2 ^ 63 ≤ m) (hm2 : m < 2 ^ 64) (hd : 2 ^ short_z m e ∣ m)
    (he1 : -1137 ≤ e) (he2 : e ≤ 960) :
    uscale (short_min m e) (prescale e (short_p m e) (log2_pow10 (short_p m e))) =
        (uscaleQ (short_min m e) e (short_p m e)).toNat ∧
      uscale (short_max m e) (prescale e (short_p m e) (log2_pow10 (short_p m e))) =
        (uscaleQ (short_max m e) e (short_p m e)).toNat ∧
      uscale m (prescale e (short_p m e) (log2_pow10 (short_p m e))) =
        (uscaleQ m e (short_p m e)).toNat := by
  have hs := short_p_shiftOk (m := m) he1 he2
  have hz : 11 ≤ short_z m e := short_z_ge
  obtain ⟨a1, a2, a3⟩ := fast_input_mant hm1 hm2 (by omega) hd
  obtain ⟨c1, c2, c3⟩ := fast_input_add_half hm1 hm2 (by omega) hd
  refine ⟨?_, uscale_eq_toNat c1 c2 c3 hs, uscale_eq_toNat a1 a2 a3 hs⟩
  cases hk : short_skew m e
  · have hmin : short_min m e = m - 2 ^ (short_z m e - 1) := by
      unfold short_min; rw [hk]; rfl
    obtain ⟨b1, b2, b3⟩ := fast_input_sub_half hm1 hm2 (by omega) hd
    rw [hmin]
    exact uscale_eq_toNat b1 b2 b3 hs
  · have hmin : short_min m e = 2 ^ 63 - 2 ^ 9 := by
      have hz11 : short_z m e = 11 := by unfold short_z; rw [hk]; rfl
      unfold short_min; rw [hk, hz11, (short_skew_true hk).1]; rfl
    obtain ⟨b1, b2, b3⟩ := fast_input_skewed
    rw [hmin]
    exact uscale_eq_toNat b1 b2 b3 hs

end Short

/-- short_digits in the terms of Short.lean: `short_pick` on the word-level dmin, dmax and
round(X). -/
theorem short_digits_eq_pick (b : ℕ) :
    short_digits b =
      let m := (unpack64 b).1
      let e := (unpack64 b).2
      let pre := prescale e (short_p m e) (log2_pow10 (short_p m e))
      short_pick (u_ceil (u_nudge (uscale (short_min m e) pre) (short_odd m e)))
        (u_floor (u_nudge (uscale (short_max m e) pre) (-(short_odd m e : ℤ))))
        (u_round (uscale m pre)) (short_p m e) := rfl

/-- **The word-level Short is the exact one**, on every positive finite pattern. -/
theorem short_digits_eq {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) :
    short_digits b = short_q (unpack64 b).1 (unpack64 b).2 := by
  obtain ⟨hm1, hm2⟩ := unpack64_bounds hm
  obtain ⟨he1, he2⟩ := unpack64_exp_range hE hm
  obtain ⟨h1, h2, h3⟩ := short_uscale_eq hm1 hm2 (unpack64_dvd hm) he1 he2
  rw [short_digits_eq_pick, short_q_eq]
  dsimp only
  rw [h1, h2, h3]
  rfl

/-- **`short_correct`**: the word-level Short meets `ShortCorrect` (Spec.lean). -/
theorem short_correct : ShortCorrect short_digits := by
  intro b hb hE hm
  rw [short_digits_eq hE hm]
  exact short_q_unpack_correct b hb hE hm

/-! ## FixedWidth -/

/-- **The word-level FixedWidth is the exact one**, on every positive finite pattern and
1 ≤ n ≤ 18. -/
theorem fixed_width_eq {b n : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 18) : fixed_width b n = fixed_width_q (unpack64 b).1 (unpack64 b).2 n := by
  obtain ⟨hm1, hm2⟩ := unpack64_bounds hm
  obtain ⟨he1, he2⟩ := unpack64_exp_range hE hm
  have hd : 2 ^ 11 ∣ (unpack64 b).1 :=
    (pow_dvd_pow 2 short_z_ge).trans (unpack64_dvd hm)
  obtain ⟨a1, a2, a3⟩ := fast_input_mant hm1 hm2 (by norm_num) hd
  have hlog : log10_pow2 ((unpack64 b).2 + 63) = Int.log 10 ((2 : ℚ) ^ ((unpack64 b).2 + 63)) :=
    log10_pow2_eq (by omega) (by omega)
  have hs := fixed_shiftOk (n := (n : ℤ)) he1 he2 (by omega) (by omega)
  rw [hlog] at hs
  have hu := uscale_eq_toNat a1 a2 a3 hs
  unfold fixed_width fixed_width_q
  dsimp only
  rw [hlog, hu]

/-- **`fixed_correct`**: the word-level FixedWidth meets `FixedCorrect` (Spec.lean). -/
theorem fixed_correct : FixedCorrect fixed_width :=
  fixed_correct_of_eq fixed_width fun _ _ hE hm _ hn1 hn2 => fixed_width_eq hE hm hn1 hn2

/-! ## The router twin -/

/-- **The router meets SPEC_01 in mode 0**, for every 64-bit pattern. -/
theorem dtoa_mode0_correct : DtoaMode0Correct dtoa :=
  dtoa_mode0_correct_of_short short_digits short_correct

/-- **The router meets SPEC_02 in mode 2**, for every pattern and every C `int` ndigits. -/
theorem dtoa_mode2_correct : DtoaMode2Correct dtoa :=
  dtoa_mode2_correct_of fixed_width fixed_correct

/-- **The router meets SPEC_03 and SPEC_04 in mode 3**, for every pattern and every C `int`
ndigits: mode 3 is `dtoa_mode3_fast` (Mode3Fast.lean). -/
theorem dtoa_mode3_correct : DtoaMode3Correct dtoa :=
  dtoa_mode3_fast_correct

end Uscale
