/-
Facts about the exact table value pmℝ = 10^p / 2^pe (docs/PROOF.md#the-table).

pe = −127 − ⌈log₂ 10^−p⌉ puts pmℝ in [2^127, 2^128) for every p (`pmR_ge`, `pmR_lt`).
Writing 10^p = 5^p · 2^p gives pmℝ = 5^p · 2^(p − pe) (`pmR_eq_five`), and the shift p − pe
is large: at least 65 for p ≤ 27 and at least 130 for p < 0. Lemmas 7 and 8 use these.
-/
import Uscale.Scale

namespace Uscale

/-- pmℝ = 10^p · 2^c · 2^127, with c = ⌈log₂ 10^−p⌉. -/
theorem pmR_eq_clog (p : ℤ) :
    pmR p = 10 ^ p * 2 ^ Int.clog 2 ((10 : ℚ) ^ (-p)) * 2 ^ (127 : ℤ) := by
  set c := Int.clog 2 ((10 : ℚ) ^ (-p))
  have key : (2 : ℚ) ^ (-127 - c) * (2 ^ c * 2 ^ (127 : ℤ)) = 1 := by
    rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero,
      show -127 - c + (c + 127) = (0 : ℤ) by ring, zpow_zero]
  rw [pmR, pe, div_eq_iff (by positivity)]
  linear_combination (-(10 : ℚ) ^ p) * key

/-- pmℝ ≥ 2^127. -/
theorem pmR_ge (p : ℤ) : (2 : ℚ) ^ (127 : ℤ) ≤ pmR p := by
  rw [pmR_eq_clog]
  have h := Int.self_le_zpow_clog (R := ℚ) (b := 2) (by norm_num) ((10 : ℚ) ^ (-p))
  push_cast at h
  have h10 : (0 : ℚ) < 10 ^ p := by positivity
  have h1 : 1 ≤ (10 : ℚ) ^ p * 2 ^ Int.clog 2 ((10 : ℚ) ^ (-p)) := by
    calc (1 : ℚ) = 10 ^ p * 10 ^ (-p) := by rw [zpow_neg, mul_inv_cancel₀ h10.ne']
      _ ≤ _ := by gcongr
  have h127 : (0 : ℚ) < 2 ^ (127 : ℤ) := by positivity
  nlinarith

/-- pmℝ < 2^128. -/
theorem pmR_lt (p : ℤ) : pmR p < 2 ^ (128 : ℤ) := by
  rw [pmR_eq_clog]
  set c := Int.clog 2 ((10 : ℚ) ^ (-p))
  have h := Int.zpow_pred_clog_lt_self (R := ℚ) (b := 2) (by norm_num)
    (show (0 : ℚ) < 10 ^ (-p) by positivity)
  push_cast at h
  have h10 : (0 : ℚ) < 10 ^ p := by positivity
  have h1 : (10 : ℚ) ^ p * 2 ^ (c - 1) < 1 := by
    calc (10 : ℚ) ^ p * 2 ^ (c - 1) < 10 ^ p * 10 ^ (-p) := by gcongr
      _ = 1 := by rw [zpow_neg, mul_inv_cancel₀ h10.ne']
  have h2 : (2 : ℚ) ^ c * 2 ^ (127 : ℤ) = 2 ^ (c - 1) * 2 ^ (128 : ℤ) := by
    rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    ring_nf
  have h128 : (0 : ℚ) < 2 ^ (128 : ℤ) := by positivity
  calc (10 : ℚ) ^ p * 2 ^ c * 2 ^ (127 : ℤ) = 10 ^ p * 2 ^ (c - 1) * 2 ^ (128 : ℤ) := by
        rw [mul_assoc, h2, ← mul_assoc]
    _ < 1 * 2 ^ (128 : ℤ) := mul_lt_mul_of_pos_right h1 h128
    _ = 2 ^ (128 : ℤ) := one_mul _

/-- pmℝ = 5^p · 2^(p − pe). -/
theorem pmR_eq_five (p : ℤ) : pmR p = 5 ^ p * 2 ^ (p - pe p) := by
  rw [pmR, show (10 : ℚ) = 2 * 5 by norm_num, mul_zpow, zpow_sub₀ two_ne_zero]
  ring

/-- For p ≤ 27, the shift p − pe is at least 65, since 5^p < 2^63. -/
theorem shift_ge_of_le (p : ℤ) (hp : p ≤ 27) : 65 ≤ p - pe p := by
  have h1 := pmR_ge p
  rw [pmR_eq_five] at h1
  have h5 : (5 : ℚ) ^ p < 2 ^ (63 : ℤ) := by
    calc (5 : ℚ) ^ p ≤ 5 ^ (27 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp
      _ < 2 ^ (63 : ℤ) := by norm_num
  have h2 : (2 : ℚ) ^ (127 : ℤ) < 2 ^ ((63 : ℤ) + (p - pe p)) := by
    rw [zpow_add₀ two_ne_zero]
    calc _ ≤ _ := h1
      _ < _ := by gcongr
  rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at h2
  omega

/-- For p < 0, the shift p − pe is at least 130, since 5^p ≤ 1/5 < 2^−2. -/
theorem shift_ge_of_neg (p : ℤ) (hp : p < 0) : 130 ≤ p - pe p := by
  have h1 := pmR_ge p
  rw [pmR_eq_five] at h1
  have h5 : (5 : ℚ) ^ p < 2 ^ (-2 : ℤ) := by
    calc (5 : ℚ) ^ p ≤ 5 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ < 2 ^ (-2 : ℤ) := by norm_num
  have h2 : (2 : ℚ) ^ (127 : ℤ) < 2 ^ ((-2 : ℤ) + (p - pe p)) := by
    rw [zpow_add₀ two_ne_zero]
    calc _ ≤ _ := h1
      _ < _ := by gcongr
  rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at h2
  omega

end Uscale
