/-
The router, `_Py_dg_dtoa`: mode 0.

`dtoa_mode0 short b` is the Lean twin of the mode 0 branch that the router patch adds to
dtoa.c: Infinity, NaN and zero are dtoa.c's own quick returns (`specialOut`); every other
pattern goes to the shortest printer on |x|, whose (d, k) becomes the digit string and
decpt = k + ndigits d.

`dtoa_mode0_correct_of_short` proves that this meets SPEC_01 (`DtoaMode0Correct`) for any
printer that meets `ShortCorrect`. With `short_correct`, that closes the mode 0 router theorem.
-/
import Uscale.Spec

namespace Uscale

/-- The mode 0 router, given a shortest printer for nonnegative patterns. Clearing the sign
bit is `b % 2^63`. -/
def dtoa_mode0 (short : ℕ → ℕ × ℤ) (b : ℕ) : DtoaOut :=
  match specialOut b with
  | some o => o
  | none =>
    ⟨digitString (short (b % 2 ^ 63)).1,
      (short (b % 2 ^ 63)).2 + ndigits (short (b % 2 ^ 63)).1, signBit b⟩

/-! ### Clearing the sign bit keeps the fields -/

theorem expField_mod (b : ℕ) : expField (b % 2 ^ 63) = expField b := by
  unfold expField
  rw [show (2 : ℕ) ^ 63 = 2 ^ 52 * 2 ^ 11 by norm_num, Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem fracField_mod (b : ℕ) : fracField (b % 2 ^ 63) = fracField b := by
  unfold fracField
  exact Nat.mod_mod_of_dvd b (pow_dvd_pow 2 (by norm_num))

theorem mant_mod (b : ℕ) : mant (b % 2 ^ 63) = mant b := by
  unfold mant; rw [expField_mod, fracField_mod]

theorem expo_mod (b : ℕ) : expo (b % 2 ^ 63) = expo b := by
  unfold expo; rw [expField_mod]

theorem magnitude_mod (b : ℕ) : magnitude (b % 2 ^ 63) = magnitude b := by
  unfold magnitude; rw [mant_mod, expo_mod]

theorem expField_lt (b : ℕ) : expField b < 2 ^ 11 := Nat.mod_lt _ (by norm_num)

/-! ### Mode 0 -/

/-- The mode 0 router meets SPEC_01 for every 64-bit pattern, given a correct shortest
printer. -/
theorem dtoa_mode0_correct_of_short (short : ℕ → ℕ × ℤ) (h : ShortCorrect short) :
    DtoaMode0Correct (fun b _ _ => dtoa_mode0 short b) := by
  intro b _ _
  unfold Mode0Spec
  show Mode0Spec b (dtoa_mode0 short b)
  unfold Mode0Spec dtoa_mode0
  cases hs : specialOut b with
  | some o => rfl
  | none =>
    simp only
    have hexp : expField b ≠ 2047 := by
      intro h'; unfold specialOut at hs; simp [h'] at hs
    have hmant : mant b ≠ 0 := by
      intro h'; unfold specialOut at hs; simp [hexp, h'] at hs
    have hlt := expField_lt b
    have hS := h (b % 2 ^ 63) (Nat.mod_lt _ (by norm_num))
      (by rw [expField_mod]; omega) (by rw [mant_mod]; omega)
    rw [magnitude_mod] at hS
    exact ⟨_, _, hS, rfl⟩

end Uscale
