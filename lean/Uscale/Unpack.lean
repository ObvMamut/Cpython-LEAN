/-
The twin of Cox's unpack64, and what it returns.

Source: Russ Cox, "Floating-Point Printing and Parsing Can Be Simple And Fast", `unpack64`:

    func unpack64(f float64) (uint64, int) {
        const shift = 64 - 53
        const minExp = -(1074 + shift)
        b := math.Float64bits(f)
        m := 1<<63 | (b&(1<<52-1))<<shift
        e := int((b >> 52) & (1<<shift - 1))
        if e == 0 {
            m &^= 1 << 63
            e = minExp
            s := 64 - bits.Len64(m)
            return m << s, e - s
        }
        return m, (e - 1) + minExp
    }

It reads the 64-bit pattern b of a double as m · 2^e with m normalized to 64 bits. The twin
works on b as a natural number, with `Nat.size` for bits.Len64. No uint64 wraps: the masked
fraction shifted left by 11 is below 2^63, and in the subnormal case m << s is below 2^64. The
sign bit is masked out, so the twin reads |x|.

What this file proves, about Spec.lean's `mant`, `expo` and `magnitude`:
* `unpack64_normal`: for expField b ≠ 0, unpack64 b = (mant b · 2^11, expo b − 11);
* `unpack64_subnormal`: for expField b = 0, with s = 64 − size (mant b),
  unpack64 b = (mant b · 2^s, −1074 − s);
* `unpack64_value`: m · 2^e = magnitude b, for every b;
* `unpack64_bounds`: 2^63 ≤ m < 2^64 when mant b > 0, that is, for every nonzero b.
None of them needs b < 2^64 or expField b < 2047: the masks ignore the bits above 63, and for
infinity and NaN patterns the formulas still hold, though they mean nothing there.

Relies on: Spec.lean's definitions; core's Nat bitwise lemmas (`Nat.and_two_pow_sub_one_eq_mod`,
`Nat.two_pow_add_eq_or_of_lt`, `Nat.shiftLeft_eq`, `Nat.shiftRight_eq_div_pow`); Mathlib's
`Nat.size` lemmas.
-/
import Uscale.Spec

namespace Uscale

/-- Cox's unpack64 on the 64-bit pattern b: m · 2^e = |x|, with 2^63 ≤ m < 2^64 for x ≠ 0.
`m &^= 1 << 63` clears bit 63, which is m AND its 64-bit complement 2^63 − 1. -/
def unpack64 (b : ℕ) : ℕ × ℤ :=
  let shift : ℕ := 64 - 53
  let minExp : ℤ := -(1074 + (shift : ℤ))
  let m := (1 <<< 63) ||| ((b &&& ((1 <<< 52) - 1)) <<< shift)
  let e := (b >>> 52) &&& ((1 <<< shift) - 1)
  if e = 0 then
    let m := m &&& ((1 <<< 63) - 1)
    let s := 64 - Nat.size m
    (m <<< s, minExp - s)
  else
    (m, ((e : ℤ) - 1) + minExp)

/-- The fraction field, shifted to the top of 64 bits, is below 2^63. -/
theorem fracField_mul_lt (b : ℕ) : fracField b * 2 ^ 11 < 2 ^ 63 := by
  have : fracField b < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  calc fracField b * 2 ^ 11 < 2 ^ 52 * 2 ^ 11 := by
        exact Nat.mul_lt_mul_of_pos_right this (by positivity)
    _ = 2 ^ 63 := by norm_num

/-- unpack64 with the bit operations read as arithmetic. -/
theorem unpack64_eq (b : ℕ) : unpack64 b =
    if expField b = 0 then
      (fracField b * 2 ^ 11 * 2 ^ (64 - Nat.size (fracField b * 2 ^ 11)),
        -1085 - ((64 - Nat.size (fracField b * 2 ^ 11) : ℕ) : ℤ))
    else (2 ^ 63 + fracField b * 2 ^ 11, (expField b : ℤ) - 1086) := by
  have hor : 2 ^ 63 ||| fracField b * 2 ^ 11 = 2 ^ 63 + fracField b * 2 ^ 11 := by
    have h := Nat.two_pow_add_eq_or_of_lt (fracField_mul_lt b) 1
    rw [Nat.mul_one] at h
    exact h.symm
  have hclr : (2 ^ 63 + fracField b * 2 ^ 11) % 2 ^ 63 = fracField b * 2 ^ 11 := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (fracField_mul_lt b)]
  have h2 : (b &&& (1 <<< 52) - 1) <<< 11 = fracField b * 2 ^ 11 := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]; rfl
  have h3 : (b >>> 52) &&& (1 <<< 11) - 1 = expField b := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; rfl
  -- Unfold without evaluating the constants, so that the rewrites below see Cox's terms.
  set_option simprocs false in simp only [unpack64]
  rw [show (64 - 53 : ℕ) = 11 from rfl, h2, h3, Nat.one_shiftLeft, hor,
    Nat.and_two_pow_sub_one_eq_mod, hclr, Nat.shiftLeft_eq]
  split_ifs
  · rw [Prod.mk.injEq]; omega
  · rw [Prod.mk.injEq]; omega

/-- **Normal doubles**: unpack64 b = (mant b · 2^11, expo b − 11). -/
theorem unpack64_normal {b : ℕ} (h : expField b ≠ 0) :
    unpack64 b = (mant b * 2 ^ 11, expo b - 11) := by
  rw [unpack64_eq, ite_eq_right h, mant, expo, ite_eq_right h, ite_eq_right h]
  simp only [Prod.mk.injEq]
  constructor
  · ring
  · ring

/-- **Subnormal doubles**: for expField b = 0 and mant b > 0, with s = 64 − size (mant b),
unpack64 b = (mant b · 2^s, −1074 − s). (At zero, s = 64 and e = −1149 instead.) -/
theorem unpack64_subnormal {b : ℕ} (h : expField b = 0) (hm : 0 < mant b) :
    unpack64 b = (mant b * 2 ^ (64 - Nat.size (mant b)),
      -1074 - ((64 - Nat.size (mant b) : ℕ) : ℤ)) := by
  rw [mant, ite_eq_left h] at hm ⊢
  rw [unpack64_eq, ite_eq_left h]
  have hle : Nat.size (fracField b) ≤ 52 := Nat.size_le.mpr (Nat.mod_lt _ (by positivity))
  have hsz : Nat.size (fracField b * 2 ^ 11) = Nat.size (fracField b) + 11 := by
    rw [← Nat.shiftLeft_eq, Nat.size_shiftLeft (by omega)]
  rw [hsz, Prod.mk.injEq]
  constructor
  · rw [mul_assoc, ← pow_add]
    congr 2
    omega
  · omega

/-- The size of a subnormal significand: at most 52 bits. -/
theorem size_mant_le {b : ℕ} (h : expField b = 0) : Nat.size (mant b) ≤ 52 := by
  rw [mant, ite_eq_left h]
  exact Nat.size_le.mpr (Nat.mod_lt _ (by positivity))

theorem cast_mul_two_pow_mul_zpow (x k : ℕ) (z : ℤ) :
    ((x * 2 ^ k : ℕ) : ℚ) * 2 ^ z = x * 2 ^ (z + k) := by
  rw [zpow_add₀ two_ne_zero, zpow_natCast]
  push_cast
  ring

/-- **The value**: m · 2^e is the magnitude of b, for every pattern b. -/
theorem unpack64_value (b : ℕ) :
    ((unpack64 b).1 : ℚ) * 2 ^ (unpack64 b).2 = magnitude b := by
  rw [magnitude]
  rcases Nat.eq_zero_or_pos (mant b) with h0 | hm
  · -- Zero: m = 0.
    have he : expField b = 0 := by
      by_contra h
      rw [mant, ite_eq_right h] at h0
      omega
    have hf : fracField b = 0 := by rwa [mant, ite_eq_left he] at h0
    rw [h0, unpack64_eq, ite_eq_left he, hf]
    simp
  · by_cases h : expField b = 0
    · have hle := size_mant_le h
      rw [unpack64_subnormal h hm, expo, ite_eq_left h]
      dsimp only
      rw [cast_mul_two_pow_mul_zpow]
      congr 2
      omega
    · rw [unpack64_normal h]
      dsimp only
      rw [cast_mul_two_pow_mul_zpow]
      congr 2
      push_cast
      ring

/-- **Normalized**: 2^63 ≤ m < 2^64 whenever mant b > 0, that is, for every nonzero double. -/
theorem unpack64_bounds {b : ℕ} (hm : 0 < mant b) :
    2 ^ 63 ≤ (unpack64 b).1 ∧ (unpack64 b).1 < 2 ^ 64 := by
  by_cases h : expField b = 0
  · rw [unpack64_subnormal h hm]
    have hle := size_mant_le h
    have hpos : 0 < Nat.size (mant b) := Nat.size_pos.mpr hm
    set n := Nat.size (mant b)
    -- 2^(n−1) ≤ mant b < 2^n.
    have hlo : 2 ^ (n - 1) ≤ mant b := Nat.lt_size.mp (by omega)
    have hhi : mant b < 2 ^ n := Nat.lt_size_self _
    have e1 : (2 : ℕ) ^ 63 = 2 ^ (n - 1) * 2 ^ (64 - n) := by rw [← pow_add]; congr 1; omega
    have e2 : (2 : ℕ) ^ 64 = 2 ^ n * 2 ^ (64 - n) := by rw [← pow_add]; congr 1; omega
    constructor
    · rw [e1]; exact Nat.mul_le_mul_right _ hlo
    · rw [e2]; exact Nat.mul_lt_mul_of_pos_right hhi (by positivity)
  · rw [unpack64_normal h]
    have hf : fracField b < 2 ^ 52 := Nat.mod_lt _ (by positivity)
    dsimp only
    rw [mant, ite_eq_right h]
    constructor <;> omega

/-- unpack64 on a finite nonzero pattern: m is normalized to 64 bits and m · 2^e = |x|. -/
theorem unpack64_correct {b : ℕ} (hm : 0 < mant b) :
    2 ^ 63 ≤ (unpack64 b).1 ∧ (unpack64 b).1 < 2 ^ 64 ∧
      ((unpack64 b).1 : ℚ) * 2 ^ (unpack64 b).2 = magnitude b :=
  ⟨(unpack64_bounds hm).1, (unpack64_bounds hm).2, unpack64_value b⟩

end Uscale
