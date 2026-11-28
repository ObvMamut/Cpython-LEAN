/-
Mode 3 without the decimal exponent: the twin of `dtoa_mode3` in c/uscale.c.

The first mode 3 router, `dtoa_mode3` (Router23.lean), computes j = ⌊log₁₀ |x|⌋ exactly
(`decimal_exponent`, one comparison of integers of up to 2,100 bits) to count the digits
n = j + 1 − k, then sends n ≤ 18 to FixedWidth and n > 18 to the exact path. Mode 3 does not
need j. With (m, e) = unpack64 a, so v = |x| = m · 2^e and 2^63 ≤ m < 2^64, the place
k = −p after the clamp (p = clampNdigits nd), lp = log2_pow10 p and the shift
s = −(e + lp + 3):
1. p < −309: v < 2^1024 < 10^309, so v rounds to 0 at 10^k, k ≥ 310 (`roundAt_eq_zero`).
2. p ≤ 341 and 1 ≤ s ≤ 63, which is `shiftOk e p`: one uscale call gives
   ⟨v · 10^p⟩, and Cox's round of it is roundAt v k (`fast_round_eq`). d = 0 is the empty
   result; otherwise d · 10^k with its trailing zeros stripped. shiftOk also needs p ≥ −308,
   the C table's lower end: at p = −309, s = 1024 − e ≥ 64 since e ≤ 960
   (`unpack64_exp_range`), so case 3 takes it.
3. p ≤ 341 and s ≥ 64: v · 10^p < 2^(e+64) · 2^(lp+1) = 2^(62 − s) ≤ 1/4, so v rounds to 0
   (`roundAt_zero_of_shift`).
4. Otherwise the exact path at k. Its result is nonzero: for s ≤ 0,
   v · 10^p ≥ 2^(e+63) · 2^lp = 2^(60 − s) ≥ 2^60 (`roundAt_pos_of_shift`); for p > 341,
   v · 10^p ≥ 2^−1074 · 10^342 > 1 (`roundAt_pos_of_gt`). The bound 341 is the C table's
   upper end (PackedTable.lean): above it, s ≤ −2 for every e ≥ −1137, so the fast path
   could never run there.
Case 2 is FixedWidth's single uscale call with p chosen by the caller instead of by the
digit count; it replaces both FixedWidth and the n = 0 rounding of the first router.

What it proves:
* `dtoa_mode3_fast_correct`: `dtoa_mode3_fast` meets Mode3Spec for every 64-bit pattern and
  every 32-bit C `int` ndigits. TwinsProof.lean turns it into `dtoa_mode3_correct`.
* `mode3_fast_exact_fits`: the exact path is called only at k ≤ 309, where its numerator and
  denominator, after the clamp, are below 2^2560 (Exact.lean's bounds).
* `div_round_even_one`: div_round_even num 1 = num, which lets the C skip the long division
  when the clamped place makes the denominator 1. That is k ≤ min 0 q for x = mant · 2^q
  (`exact_den_eq_one`), so every normal x ≥ 2^(52 + k) at k ≤ 0: x ≥ 2^48 at k = −4.

Relies on: Spec.lean; Router23.lean (`of_specialOut_none`, `roundAt_eq_zero`,
`encodes_digits`, `decimal_exponent_bounds`); Exact.lean (`exact_path_correct`,
`strip_zeros_spec`, the size bounds); FastRange.lean (`uscale_correct_of_shiftOk`);
UnroundedOps.lean (`u_round_unrounded`); Unpack.lean; Logs.lean (`log2_pow10_eq`).

Where it departs from Cox: Cox has no mode 3. The fast case is his FixedWidth with p given.
-/
import Uscale.Router23
import Uscale.FastRange
import Uscale.Unpack
import Uscale.UnroundedOps

namespace Uscale

/-- Lean twin of `dtoa_mode3` (c/uscale.c): mode 3, rounded at 10^k with k = −ndigits after
the clamp, without the decimal exponent. -/
def dtoa_mode3_fast (b : ℕ) (nd : ℤ) : DtoaOut :=
  match specialOut b with
  | some o => o
  | none =>
    let a := b % 2 ^ 63
    let p := clampNdigits nd
    let k := -p
    if p < -309 then ⟨"", k, signBit b⟩
    else if p ≤ 341 then
      let m := (unpack64 a).1
      let e := (unpack64 a).2
      let lp := log2_pow10 p
      let s := -(e + lp + 3)
      if 63 < s then ⟨"", k, signBit b⟩
      else if 1 ≤ s then
        let d := u_round (uscale m (prescale e p lp))
        if d = 0 then ⟨"", k, signBit b⟩ else dtoa_digits (strip_zeros d k) (signBit b)
      else dtoa_digits (exact_path a k) (signBit b)
    else dtoa_digits (exact_path a k) (signBit b)

/-! ## Facts about unpack64 and the scaled value -/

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

/-- unpack64's m has at least 11 zero bits at the bottom: mant · 2^11 for a normal, and
mant · 2^(64 − size mant) with size mant ≤ 52 for a subnormal. -/
theorem unpack64_two_pow_dvd {b : ℕ} (hm : 0 < mant b) : 2 ^ 11 ∣ (unpack64 b).1 := by
  by_cases h : expField b = 0
  · rw [unpack64_subnormal h hm]
    have := size_mant_le h
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) _
  · rw [unpack64_normal h]
    exact Dvd.intro_left _ rfl

/-- v / 10^(−p) = m · 2^e · 10^p. -/
theorem div_zpow_neg_eq (b : ℕ) (p : ℤ) :
    magnitude b / 10 ^ (-p) = ((unpack64 b).1 : ℚ) * 2 ^ (unpack64 b).2 * 10 ^ p := by
  rw [← unpack64_value b, zpow_neg, div_inv_eq_mul]

/-- 2^lp ≤ 10^p < 2^(lp + 1) for lp = log2_pow10 p, |p| ≤ 642. -/
theorem log2_pow10_bounds {p : ℤ} (h1 : -642 ≤ p) (h2 : p ≤ 642) :
    (2 : ℚ) ^ log2_pow10 p ≤ 10 ^ p ∧ (10 : ℚ) ^ p < 2 ^ (log2_pow10 p + 1) := by
  rw [log2_pow10_eq h1 h2]
  exact ⟨Int.zpow_log_le_self (b := 2) (by norm_num) (zpow_pos (by norm_num) _),
    Int.lt_zpow_succ_log_self (b := 2) (by norm_num) _⟩

/-- Rounding at 10^k gives 0 when v / 10^k is below ½. -/
theorem roundAt_eq_zero_of_lt {v : ℚ} {k : ℤ} (h0 : 0 ≤ v / 10 ^ k) (h : v / 10 ^ k < 1 / 2) :
    roundAt v k = 0 := by
  unfold roundAt
  have a := le_roundHalfEven_of_lt (r := v / 10 ^ k) (n := 0) (by push_cast; linarith)
  have b := roundHalfEven_le_of_lt (r := v / 10 ^ k) (n := 0) (by push_cast; linarith)
  omega

/-- Rounding at 10^k gives at least 1 when v / 10^k is at least 1. -/
theorem roundAt_pos_of_le {v : ℚ} {k : ℤ} (h : 1 ≤ v / 10 ^ k) : 0 < roundAt v k := by
  unfold roundAt
  have := le_roundHalfEven_of_lt (r := v / 10 ^ k) (n := 1) (by push_cast; linarith)
  omega

/-! ## The four cases -/

/-- Case 1: below 10^−309 · 10^0, that is, at k ≥ 310, every double rounds to 0. -/
theorem roundAt_zero_of_lt {a : ℕ} (hE : expField a < 2047) (hm : 0 < mant a) {p : ℤ}
    (h : p < -309) : roundAt (magnitude a) (-p) = 0 := by
  have hj := (decimal_exponent_bounds hE hm).1
  rw [decimal_exponent_eq hE hm] at hj
  exact roundAt_eq_zero (magnitude_pos hm) (by omega)

/-- Case 2: when `shiftOk e p`, Cox's round of the one uscale call is roundAt v (−p). -/
theorem fast_round_eq {a : ℕ} (hm : 0 < mant a) {p : ℤ}
    (h : shiftOk (unpack64 a).2 p = true) :
    (u_round (uscale (unpack64 a).1 (prescale (unpack64 a).2 p (log2_pow10 p))) : ℤ) =
      roundAt (magnitude a) (-p) := by
  obtain ⟨hm1, hm2⟩ := unpack64_bounds hm
  have hd9 : 2 ^ 9 ∣ (unpack64 a).1 :=
    (pow_dvd_pow 2 (by norm_num)).trans (unpack64_two_pow_dvd hm)
  have hu := uscale_correct_of_shiftOk _ _ _ (by omega) hm2 hd9 h
  have hval : uscale (unpack64 a).1 (prescale (unpack64 a).2 p (log2_pow10 p)) =
      (unrounded (((unpack64 a).1 : ℚ) * 2 ^ (unpack64 a).2 * 10 ^ p)).toNat := by
    unfold uscaleQ at hu; omega
  have hz : (0 : ℚ) ≤ ((unpack64 a).1 : ℚ) * 2 ^ (unpack64 a).2 * 10 ^ p := by positivity
  rw [hval, u_round_unrounded hz]
  unfold roundAt
  rw [div_zpow_neg_eq]

/-- Case 3: for |p| ≤ 642 and s = −(e + lp + 3) ≥ 64, v · 10^p < 1/4 rounds to 0. -/
theorem roundAt_zero_of_shift {a : ℕ} (hm : 0 < mant a) {p : ℤ} (h1 : -642 ≤ p)
    (h2 : p ≤ 642) (hs : 63 < -((unpack64 a).2 + log2_pow10 p + 3)) :
    roundAt (magnitude a) (-p) = 0 := by
  apply roundAt_eq_zero_of_lt <;> rw [div_zpow_neg_eq]
  · positivity
  obtain ⟨-, hm2⟩ := unpack64_bounds hm
  obtain ⟨-, hlp⟩ := log2_pow10_bounds h1 h2
  set m := (unpack64 a).1
  set e := (unpack64 a).2
  set lp := log2_pow10 p
  have h2e : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) _
  have h10 : (0 : ℚ) < 10 ^ p := zpow_pos (by norm_num) _
  have hm' : (m : ℚ) < 2 ^ (64 : ℤ) := by exact_mod_cast hm2
  -- m · 2^e · 10^p < 2^64 · 2^e · 2^(lp + 1) = 2^(e + lp + 65) ≤ 2^−2
  have hlt : (m : ℚ) * 2 ^ e * 10 ^ p < 2 ^ (64 : ℤ) * 2 ^ e * 2 ^ (lp + 1) := by
    have a1 : (m : ℚ) * 2 ^ e < 2 ^ (64 : ℤ) * 2 ^ e := mul_lt_mul_of_pos_right hm' h2e
    have a2 : (0 : ℚ) ≤ m * 2 ^ e := by positivity
    calc (m : ℚ) * 2 ^ e * 10 ^ p ≤ m * 2 ^ e * 2 ^ (lp + 1) :=
          mul_le_mul_of_nonneg_left hlp.le a2
      _ < 2 ^ (64 : ℤ) * 2 ^ e * 2 ^ (lp + 1) :=
          mul_lt_mul_of_pos_right a1 (zpow_pos (by norm_num) _)
  have he : (2 : ℚ) ^ (64 : ℤ) * 2 ^ e * 2 ^ (lp + 1) = 2 ^ (e + lp + 65) := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; ring_nf
  have hq : (2 : ℚ) ^ (e + lp + 65) ≤ 2 ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hq' : (2 : ℚ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
  have hfin : (m : ℚ) * 2 ^ e * 10 ^ p < 1 / 4 := by
    rw [← hq']; exact lt_of_lt_of_le (he ▸ hlt) hq
  linarith

/-- Case 4, s ≤ 0: v · 10^p ≥ 2^(e + 63) · 2^lp ≥ 2^60, so v rounds to at least 1. -/
theorem roundAt_pos_of_shift {a : ℕ} (hm : 0 < mant a) {p : ℤ} (h1 : -642 ≤ p)
    (h2 : p ≤ 642) (hs : -((unpack64 a).2 + log2_pow10 p + 3) ≤ 0) :
    0 < roundAt (magnitude a) (-p) := by
  apply roundAt_pos_of_le
  rw [div_zpow_neg_eq]
  obtain ⟨hm1, -⟩ := unpack64_bounds hm
  obtain ⟨hlp, -⟩ := log2_pow10_bounds h1 h2
  set m := (unpack64 a).1
  set e := (unpack64 a).2
  set lp := log2_pow10 p
  have h2e : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) _
  have hm' : (2 : ℚ) ^ (63 : ℤ) ≤ m := by exact_mod_cast hm1
  have hge : (2 : ℚ) ^ (63 : ℤ) * 2 ^ e * 2 ^ lp ≤ (m : ℚ) * 2 ^ e * 10 ^ p := by
    have a1 : (2 : ℚ) ^ (63 : ℤ) * 2 ^ e ≤ m * 2 ^ e := mul_le_mul_of_nonneg_right hm' h2e.le
    have a2 : (0 : ℚ) ≤ m * 2 ^ e := by positivity
    calc (2 : ℚ) ^ (63 : ℤ) * 2 ^ e * 2 ^ lp ≤ m * 2 ^ e * 2 ^ lp :=
          mul_le_mul_of_nonneg_right a1 (zpow_pos (by norm_num) _).le
      _ ≤ m * 2 ^ e * 10 ^ p := mul_le_mul_of_nonneg_left hlp a2
  have he : (2 : ℚ) ^ (63 : ℤ) * 2 ^ e * 2 ^ lp = 2 ^ (e + lp + 63) := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; ring_nf
  have hq : (1 : ℚ) ≤ 2 ^ (e + lp + 63) := one_le_zpow₀ (by norm_num) (by omega)
  linarith

/-- Case 4, p > 341: v · 10^p ≥ 2^−1074 · 10^342 > 1, so v rounds to at least 1. -/
theorem roundAt_pos_of_gt {a : ℕ} (hm : 0 < mant a) {p : ℤ} (h : 341 < p) :
    0 < roundAt (magnitude a) (-p) := by
  apply roundAt_pos_of_le
  rw [zpow_neg, div_inv_eq_mul]
  have hq := neg1074_le_expo a
  have h1 : (2 : ℚ) ^ (-1074 : ℤ) ≤ magnitude a := by
    unfold magnitude
    have : (1 : ℚ) ≤ mant a := by exact_mod_cast hm
    have : (2 : ℚ) ^ (-1074 : ℤ) ≤ 2 ^ expo a := zpow_le_zpow_right₀ (by norm_num) hq
    have : (0 : ℚ) < 2 ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
    nlinarith
  have h2 : (10 : ℚ) ^ (342 : ℤ) ≤ 10 ^ p := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : (1 : ℚ) ≤ 2 ^ (-1074 : ℤ) * 10 ^ (342 : ℤ) := by
    rw [zpow_neg, ← div_eq_inv_mul, le_div_iff₀ (zpow_pos (by norm_num) _), one_mul]
    exact_mod_cast (by decide +kernel : (2 : ℕ) ^ 1074 ≤ 10 ^ 342)
  have h5 : (0 : ℚ) ≤ 10 ^ (342 : ℤ) := (zpow_pos (by norm_num) _).le
  have h6 := mul_le_mul h1 h2 h5 (magnitude_pos hm).le
  linarith

/-! ## The router -/

/-- **`dtoa_mode3_fast` meets SPEC_03 and SPEC_04** for every pattern and every 32-bit C
`int` ndigits. -/
theorem dtoa_mode3_fast_correct : ∀ b, b < 2 ^ 64 → ∀ nd : ℤ, -2 ^ 31 ≤ nd → nd < 2 ^ 31 →
    Mode3Spec b nd (dtoa_mode3_fast b nd) := by
  intro b _ nd _ _
  unfold Mode3Spec dtoa_mode3_fast
  cases hs : specialOut b with
  | some o => rfl
  | none =>
    simp only
    obtain ⟨ha, hE, hm⟩ := of_specialOut_none hs
    rw [← magnitude_mod b]
    set a := b % 2 ^ 63
    set p := clampNdigits nd
    -- the exact path, when its result is nonzero
    have hexact : 0 < roundAt (magnitude a) (-p) →
        Encodes (signBit b) (roundAt (magnitude a) (-p) * 10 ^ (-p))
          (dtoa_digits (exact_path a (-p)) (signBit b)) := fun hpos =>
      encodes_digits (exact_path_correct a _ hpos).1 (exact_path_correct a _ hpos).2
    by_cases h1 : p < -309
    · rw [ite_eq_left h1, ite_eq_left (roundAt_zero_of_lt hE hm h1)]
    · rw [ite_eq_right h1]
      by_cases h2 : p ≤ 341
      · rw [ite_eq_left h2]
        by_cases h3 : 63 < -((unpack64 a).2 + log2_pow10 p + 3)
        · rw [ite_eq_left h3, ite_eq_left (roundAt_zero_of_shift hm (by omega) (by omega) h3)]
        · rw [ite_eq_right h3]
          by_cases h4 : 1 ≤ -((unpack64 a).2 + log2_pow10 p + 3)
          · rw [ite_eq_left h4]
            -- p ≥ −308: at p = −309, lp = −1027 and s = 1024 − e ≥ 64, as e ≤ 960.
            have he := (unpack64_exp_range hE hm).2
            have hl : log2_pow10 p = p * 108853 / 32768 := by unfold log2_pow10; norm_num
            have hsh : shiftOk (unpack64 a).2 p = true := by
              simp only [shiftOk, Bool.and_eq_true, decide_eq_true_eq]; omega
            have hd := fast_round_eq hm hsh
            set d := u_round (uscale (unpack64 a).1 (prescale (unpack64 a).2 p (log2_pow10 p)))
            by_cases h5 : d = 0
            · rw [ite_eq_left h5, ite_eq_left (by rw [← hd, h5]; rfl)]
            · rw [ite_eq_right h5,
                ite_eq_right (show ¬ roundAt (magnitude a) (-p) = 0 by rw [← hd]; omega)]
              obtain ⟨r1, r2⟩ := strip_zeros_spec d (-p) (by omega)
              refine encodes_digits r1 ?_
              rw [r2, ← hd]
              push_cast
              rfl
          · rw [ite_eq_right h4]
            have hpos := roundAt_pos_of_shift (p := p) hm (by omega) (by omega) (by omega)
            rw [ite_eq_right (show ¬ roundAt (magnitude a) (-p) = 0 by omega)]
            exact hexact hpos
      · rw [ite_eq_right h2]
        have hpos := roundAt_pos_of_gt hm (by omega : 341 < p)
        rw [ite_eq_right (show ¬ roundAt (magnitude a) (-p) = 0 by omega)]
        exact hexact hpos

/-! ## What the C relies on -/

/-- **The exact path's integers fit in 2560 bits**: `dtoa_mode3_fast` calls it only at
k = −p ≤ 309, and after the clamp the numerator and denominator are below 2^2560. -/
theorem mode3_fast_exact_fits {a : ℕ} (hE : expField a < 2047) {k : ℤ} (hk : k ≤ 309) :
    exact_num (mant a) (expo a) (exact_place (expo a) k) < 2 ^ 2560 ∧
      exact_den (expo a) (exact_place (expo a) k) < 2 ^ 2560 :=
  ⟨exact_num_lt (mant_lt a) (neg1074_le_expo a) (expo_le hE),
    exact_den_lt (neg1074_le_expo a) (by omega)⟩

/-- Dividing by 1 rounds to num itself: when the clamped place makes the denominator 1, the
C copies the numerator instead of dividing. -/
theorem div_round_even_one (num : ℕ) : div_round_even num 1 = num := by
  unfold div_round_even
  simp only [Nat.mod_one, Nat.div_one, mul_zero, Nat.zero_lt_one, ite_true]

end Uscale
