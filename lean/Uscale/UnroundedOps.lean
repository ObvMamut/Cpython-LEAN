/-
Cox's operations on unrounded numbers, and what they mean; Cox's trimZeros.

Source: Russ Cox, "Floating-Point Printing and Parsing Can Be Simple And Fast", section
"Unrounded Numbers" (fpfmt/fpfmt.go:62–76) and "Trimming Zeros" (fpfmt/unopt/fpfmt.go:227–254).

An unrounded number is a natural number u = ⟨z⟩ (a uint64 in the C), with Unrounded.lean's
⟨z⟩ = 2⌊2z⌋ + [2z ∉ ℤ]: the integer part of z, the ½ bit, and the sticky bit. The twins
below are Cox's methods on u, with ℕ arithmetic in place of uint64 arithmetic.

What this file proves, for z ≥ 0 and u = ⟨z⟩:
* `unrounded_cases`: ⟨z⟩ is 4⌊z⌋ + 0, 1, 2 or 3 as the fractional part of z is 0, in (0, ½),
  ½, or in (½, 1);
* `u_floor_unrounded`, `u_ceil_unrounded`, `u_round_unrounded`, `u_round_half_down_unrounded`,
  `u_round_half_up_unrounded`: floor is ⌊z⌋, ceil is ⌈z⌉, round is Spec.lean's
  `roundHalfEven z`, and the two other roundings are ⌈z − ½⌉ and ⌊z + ½⌋;
* `u_ceil_nudge_unrounded`, `u_floor_nudge_unrounded`: nudge(+1).ceil() is ⌊z⌋ + 1, the least
  integer strictly above z, and for z > 0 nudge(−1).floor() is ⌈z⌉ − 1, the greatest integer
  strictly below z (`lt_iff_floor_add_one_le`, `lt_iff_le_ceil_sub_one`). This is how Short
  leaves out a midpoint when the significand is odd;
* `u_div_unrounded`: for d ≥ 1, div gives ⟨z / d⟩; `u_rsh_eq_u_div`: rsh by s is div by 2^s;
* `trim_zeros_spec`: for 0 < x with fewer than 17 trailing zeros, trim_zeros returns a value
  with no trailing zero and the same x · 10^p.

Relies on: Unrounded.lean's `unrounded`, Spec.lean's `roundHalfEven`; Mathlib's floor and
ceiling lemmas and core's Nat bitwise lemmas.

Departures from Cox: nudge takes ⟨z⟩ + δ in ℤ and truncates at 0 (`Int.toNat`) where the Go
wraps around; Short only nudges ⟨z⟩ ≥ 1 down, so the two agree there. trim_zeros is the
unoptimized version (four division checks after the first), not the one with multiplicative
inverses; both remove the same zeros.
-/
import Uscale.Unrounded
import Uscale.Spec

namespace Uscale

/-! ## The twins -/

/-- Cox's `floor`: (u + 0) >> 2. -/
def u_floor (u : ℕ) : ℕ := (u + 0) >>> 2

/-- Cox's `roundHalfDown`: (u + 1) >> 2. -/
def u_round_half_down (u : ℕ) : ℕ := (u + 1) >>> 2

/-- Cox's `round`, half to even: (u + 1 + (u >> 2) & 1) >> 2. -/
def u_round (u : ℕ) : ℕ := (u + 1 + ((u >>> 2) &&& 1)) >>> 2

/-- Cox's `roundHalfUp`: (u + 2) >> 2. -/
def u_round_half_up (u : ℕ) : ℕ := (u + 2) >>> 2

/-- Cox's `ceil`: (u + 3) >> 2. -/
def u_ceil (u : ℕ) : ℕ := (u + 3) >>> 2

/-- Cox's `nudge(δ)`: u + δ, as if a tiny amount were added or subtracted. -/
def u_nudge (u : ℕ) (δ : ℤ) : ℕ := ((u : ℤ) + δ).toNat

/-- Cox's `div(d)`: x / d | u & 1 | (x % d ≠ 0), where x = u. -/
def u_div (u d : ℕ) : ℕ := (u / d) ||| (u &&& 1) ||| (if u % d ≠ 0 then 1 else 0)

/-- Cox's `rsh(s)`: u >> s | u & 1 | (u & (1 << s − 1) ≠ 0). -/
def u_rsh (u s : ℕ) : ℕ :=
  (u >>> s) ||| (u &&& 1) ||| (if u &&& ((1 <<< s) - 1) ≠ 0 then 1 else 0)

/-! ## The bit operations as arithmetic -/

theorem u_floor_eq (u : ℕ) : u_floor u = u / 4 := by
  simp [u_floor, Nat.shiftRight_eq_div_pow]

theorem u_round_half_down_eq (u : ℕ) : u_round_half_down u = (u + 1) / 4 := by
  simp [u_round_half_down, Nat.shiftRight_eq_div_pow]

theorem u_round_eq (u : ℕ) : u_round u = (u + 1 + u / 4 % 2) / 4 := by
  simp [u_round, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

theorem u_round_half_up_eq (u : ℕ) : u_round_half_up u = (u + 2) / 4 := by
  simp [u_round_half_up, Nat.shiftRight_eq_div_pow]

theorem u_ceil_eq (u : ℕ) : u_ceil u = (u + 3) / 4 := by
  simp [u_ceil, Nat.shiftRight_eq_div_pow]

/-! ## ⟨z⟩ by the fractional part of z -/

/-- ⟨z⟩ is 4⌊z⌋ plus 0, 1, 2 or 3, as the fractional part of z is 0, in (0, ½), ½, or in
(½, 1). -/
theorem unrounded_cases (z : ℚ) :
    (z - ⌊z⌋ = 0 ∧ unrounded z = 4 * ⌊z⌋) ∨
    (0 < z - ⌊z⌋ ∧ z - ⌊z⌋ < 1 / 2 ∧ unrounded z = 4 * ⌊z⌋ + 1) ∨
    (z - ⌊z⌋ = 1 / 2 ∧ unrounded z = 4 * ⌊z⌋ + 2) ∨
    (1 / 2 < z - ⌊z⌋ ∧ unrounded z = 4 * ⌊z⌋ + 3) := by
  have h1 := Int.floor_le z
  have h2 := Int.lt_floor_add_one z
  unfold unrounded
  rcases lt_trichotomy (z - ⌊z⌋) (1 / 2) with h | h | h
  · have hA : ⌊2 * z⌋ = 2 * ⌊z⌋ := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hA]
    rcases eq_or_lt_of_le (sub_nonneg.mpr h1) with h0 | h0
    · left
      refine ⟨h0.symm, ?_⟩
      have : ((2 * ⌊z⌋ : ℤ) : ℚ) = 2 * z := by push_cast; linarith
      rw [ite_eq_left this]; ring
    · right; left
      refine ⟨h0, h, ?_⟩
      have : ¬ ((2 * ⌊z⌋ : ℤ) : ℚ) = 2 * z := by push_cast; intro h'; linarith
      rw [ite_eq_right this]; ring
  · have hA : ⌊2 * z⌋ = 2 * ⌊z⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hA]
    right; right; left
    refine ⟨h, ?_⟩
    have : ((2 * ⌊z⌋ + 1 : ℤ) : ℚ) = 2 * z := by push_cast; linarith
    rw [ite_eq_left this]; ring
  · have hA : ⌊2 * z⌋ = 2 * ⌊z⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hA]
    right; right; right
    refine ⟨h, ?_⟩
    have : ¬ ((2 * ⌊z⌋ + 1 : ℤ) : ℚ) = 2 * z := by push_cast; intro h'; linarith
    rw [ite_eq_right this]; ring


/-- ⟨z⟩ ≥ 0 for z ≥ 0. -/
theorem unrounded_nonneg {z : ℚ} (hz : 0 ≤ z) : 0 ≤ unrounded z := by
  have hf : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz
  rcases unrounded_cases z with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega

/-- ⌈z⌉ from the fractional part: ⌊z⌋ when it is 0, ⌊z⌋ + 1 otherwise. -/
theorem ceil_of_frac_eq_zero {z : ℚ} (h : z - ⌊z⌋ = 0) : ⌈z⌉ = ⌊z⌋ := by
  rw [Int.ceil_eq_iff]; constructor <;> linarith

theorem ceil_of_frac_pos {z : ℚ} (h : 0 < z - ⌊z⌋) : ⌈z⌉ = ⌊z⌋ + 1 := by
  have h2 := Int.lt_floor_add_one z
  rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith

/-! ## What the methods mean, for z ≥ 0 -/

/-- floor(⟨z⟩) = ⌊z⌋. -/
theorem u_floor_unrounded {z : ℚ} (hz : 0 ≤ z) : (u_floor (unrounded z).toNat : ℤ) = ⌊z⌋ := by
  have hf : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz
  rw [u_floor_eq]
  rcases unrounded_cases z with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega

/-- ceil(⟨z⟩) = ⌈z⌉. -/
theorem u_ceil_unrounded {z : ℚ} (hz : 0 ≤ z) : (u_ceil (unrounded z).toNat : ℤ) = ⌈z⌉ := by
  have hf : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz
  rw [u_ceil_eq]
  rcases unrounded_cases z with ⟨h0, h⟩ | ⟨h0, _, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩
  · rw [h, ceil_of_frac_eq_zero h0]; omega
  · rw [h, ceil_of_frac_pos h0]; omega
  · rw [h, ceil_of_frac_pos (by rw [h0]; norm_num)]; omega
  · rw [h, ceil_of_frac_pos (by linarith)]; omega

/-- round(⟨z⟩) = roundHalfEven z: to nearest, ties to even. -/
theorem u_round_unrounded {z : ℚ} (hz : 0 ≤ z) :
    (u_round (unrounded z).toNat : ℤ) = roundHalfEven z := by
  have hf : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz
  rw [u_round_eq, roundHalfEven]
  rcases unrounded_cases z with ⟨h0, h⟩ | ⟨h0, h1, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩
  · rw [h, ite_eq_left (by rw [h0]; norm_num)]; omega
  · rw [h, ite_eq_left h1]; omega
  · rw [h, ite_eq_right (by rw [h0]; norm_num), ite_eq_right (by rw [h0]; norm_num)]
    split_ifs <;> omega
  · rw [h, ite_eq_right (by linarith), ite_eq_left h0]; omega

/-- roundHalfDown(⟨z⟩) = ⌈z − ½⌉. -/
theorem u_round_half_down_unrounded {z : ℚ} (hz : 0 ≤ z) :
    (u_round_half_down (unrounded z).toNat : ℤ) = ⌈z - 1 / 2⌉ := by
  have hf : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz
  have h2 := Int.lt_floor_add_one z
  rw [u_round_half_down_eq]
  rcases unrounded_cases z with ⟨h0, h⟩ | ⟨h0, h1, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩
  · rw [h, show ⌈z - 1 / 2⌉ = ⌊z⌋ by rw [Int.ceil_eq_iff]; constructor <;> linarith]; omega
  · rw [h, show ⌈z - 1 / 2⌉ = ⌊z⌋ by rw [Int.ceil_eq_iff]; constructor <;> linarith]; omega
  · rw [h, show ⌈z - 1 / 2⌉ = ⌊z⌋ by rw [Int.ceil_eq_iff]; constructor <;> linarith]; omega
  · rw [h, show ⌈z - 1 / 2⌉ = ⌊z⌋ + 1 by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith]; omega

/-- roundHalfUp(⟨z⟩) = ⌊z + ½⌋. -/
theorem u_round_half_up_unrounded {z : ℚ} (hz : 0 ≤ z) :
    (u_round_half_up (unrounded z).toNat : ℤ) = ⌊z + 1 / 2⌋ := by
  have hf : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz
  have h1 := Int.floor_le z
  have h2 := Int.lt_floor_add_one z
  rw [u_round_half_up_eq]
  rcases unrounded_cases z with ⟨h0, h⟩ | ⟨h0, h3, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩
  · rw [h, show ⌊z + 1 / 2⌋ = ⌊z⌋ by rw [Int.floor_eq_iff]; constructor <;> linarith]; omega
  · rw [h, show ⌊z + 1 / 2⌋ = ⌊z⌋ by rw [Int.floor_eq_iff]; constructor <;> linarith]; omega
  · rw [h, show ⌊z + 1 / 2⌋ = ⌊z⌋ + 1 by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith]; omega
  · rw [h, show ⌊z + 1 / 2⌋ = ⌊z⌋ + 1 by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith]; omega

/-- nudge(+1).ceil() of ⟨z⟩ is ⌊z⌋ + 1, the least integer strictly above z
(`lt_iff_floor_add_one_le`). -/
theorem u_ceil_nudge_unrounded {z : ℚ} (hz : 0 ≤ z) :
    (u_ceil (u_nudge (unrounded z).toNat 1) : ℤ) = ⌊z⌋ + 1 := by
  have hf : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz
  rw [u_ceil_eq, u_nudge]
  rcases unrounded_cases z with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega

/-- nudge(−1).floor() of ⟨z⟩ is ⌈z⌉ − 1 for z > 0, the greatest integer strictly below z
(`lt_iff_le_ceil_sub_one`). -/
theorem u_floor_nudge_unrounded {z : ℚ} (hz : 0 < z) :
    (u_floor (u_nudge (unrounded z).toNat (-1)) : ℤ) = ⌈z⌉ - 1 := by
  have hf : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz.le
  rw [u_floor_eq, u_nudge]
  rcases unrounded_cases z with ⟨h0, h⟩ | ⟨h0, _, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩
  · have : 0 < ⌊z⌋ := by
      have : (0 : ℚ) < ⌊z⌋ := by linarith
      exact_mod_cast this
    rw [h, ceil_of_frac_eq_zero h0]; omega
  · rw [h, ceil_of_frac_pos h0]; omega
  · rw [h, ceil_of_frac_pos (by rw [h0]; norm_num)]; omega
  · rw [h, ceil_of_frac_pos (by linarith)]; omega

/-- With no nudge, ceil and floor are ⌈z⌉ and ⌊z⌋. -/
theorem u_nudge_zero (u : ℕ) : u_nudge u 0 = u := by simp [u_nudge]

/-- An integer is strictly above z iff it is at least ⌊z⌋ + 1. -/
theorem lt_iff_floor_add_one_le (z : ℚ) (n : ℤ) : z < n ↔ ⌊z⌋ + 1 ≤ n := by
  rw [← Int.floor_lt]; omega

/-- An integer is strictly below z iff it is at most ⌈z⌉ − 1. -/
theorem lt_iff_le_ceil_sub_one (z : ℚ) (n : ℤ) : (n : ℚ) < z ↔ n ≤ ⌈z⌉ - 1 := by
  rw [← Int.lt_ceil]; omega

/-! ## Division and right shift -/

/-- x ||| b for a bit b: the bits of x above the lowest, then the OR of the two low bits. -/
theorem or_bit (x b : ℕ) (hb : b < 2) :
    x ||| b = 2 * (x / 2) + (if x % 2 = 1 ∨ b = 1 then 1 else 0) := by
  have h1 : (x ||| b) / 2 = x / 2 := by
    rw [Nat.or_div_two, Nat.div_eq_of_lt hb, Nat.or_zero]
  have h2 : (x ||| b) % 2 = 1 ↔ x % 2 = 1 ∨ b % 2 = 1 := Nat.or_mod_two_eq_one
  have h3 := Nat.div_add_mod (x ||| b) 2
  rw [Nat.mod_eq_of_lt hb] at h2
  split_ifs with h <;> omega

/-- The sticky bit of ⟨z / d⟩: 2 · (z / d) is the integer ⌊2z⌋ / d iff 2z is the integer
⌊2z⌋ and d divides it. -/
theorem floor_div_eq_iff {z : ℚ} {d : ℕ} (hd : 1 ≤ d) :
    ((⌊2 * z⌋ / (d : ℤ) : ℤ) : ℚ) = 2 * (z / d) ↔
      ((⌊2 * z⌋ : ℚ) = 2 * z ∧ (d : ℤ) ∣ ⌊2 * z⌋) := by
  have hd0 : (d : ℚ) ≠ 0 := by positivity
  constructor
  · intro h
    have h2 : 2 * z = (((d : ℤ) * (⌊2 * z⌋ / (d : ℤ)) : ℤ) : ℚ) := by
      push_cast; rw [h]; field_simp
    have hA : ⌊2 * z⌋ = (d : ℤ) * (⌊2 * z⌋ / (d : ℤ)) := by
      conv_lhs => rw [h2]
      rw [Int.floor_intCast]
    refine ⟨?_, ⟨_, hA⟩⟩
    rw [h2, Int.floor_intCast]
  · rintro ⟨h1, ⟨k, hk⟩⟩
    have hk' : ⌊2 * z⌋ / (d : ℤ) = k := by
      rw [hk]; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (by omega : d ≠ 0))
    rw [hk', mul_div_assoc', ← h1, hk]; push_cast; field_simp

/-- The ℕ core of `u_div_unrounded`: with u = 2a + s, Cox's div is 2(a / d) plus the sticky
bit, which is 0 only when s = 0 and d divides a. -/
theorem u_div_two_mul_add (a s d : ℕ) (hs : s < 2) (hd : 1 ≤ d) :
    u_div (2 * a + s) d = 2 * (a / d) + (if s = 0 ∧ d ∣ a then 0 else 1) := by
  unfold u_div
  rw [Nat.and_one_is_mod]
  have hmod : (2 * a + s) % 2 = s := by omega
  rw [hmod]
  have hq := Nat.div_add_mod a d
  have hr := Nat.mod_lt a (by omega : 0 < d)
  have hx2 : (2 * a + s) / d / 2 = a / d := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_eq_of_lt_le
    · have e1 : a / d * (d * 2) = 2 * (d * (a / d)) := by ring
      rw [e1]; omega
    · have e2 : (a / d + 1) * (d * 2) = 2 * (d * (a / d)) + 2 * d := by ring
      rw [e2]; omega
  set x := (2 * a + s) / d with hx
  have hc : (if (2 * a + s) % d ≠ 0 then 1 else 0) < 2 := by split_ifs <;> omega
  rw [or_bit x s hs]
  have hy : (if x % 2 = 1 ∨ s = 1 then 1 else 0) < 2 := by split_ifs <;> omega
  rw [or_bit _ _ hc]
  have hy2 : (2 * (x / 2) + (if x % 2 = 1 ∨ s = 1 then 1 else 0)) / 2 = x / 2 := by omega
  have hy3 : (2 * (x / 2) + (if x % 2 = 1 ∨ s = 1 then 1 else 0)) % 2 =
      (if x % 2 = 1 ∨ s = 1 then 1 else 0) := by omega
  rw [hy2, hy3, hx2]
  congr 1
  -- the sticky bit
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · by_cases hda : d ∣ a
    · obtain ⟨k, rfl⟩ := hda
      have h1 : (2 * (d * k) + 0) / d = 2 * k := by
        rw [Nat.add_zero, show 2 * (d * k) = d * (2 * k) by ring]
        exact Nat.mul_div_cancel_left _ (by omega)
      have h2 : (2 * (d * k) + 0) % d = 0 := by
        rw [Nat.add_zero, show 2 * (d * k) = d * (2 * k) by ring]
        exact Nat.mul_mod_right _ _
      rw [hx, h1, h2]
      simp
    · have hn : ¬ (0 = 0 ∧ d ∣ a) := fun h => hda h.2
      rw [if_neg hn]
      by_cases h2 : (2 * a + 0) % d = 0
      · have hx' : x % 2 = 1 := by
          by_contra hne
          apply hda
          have h3 := Nat.div_add_mod (2 * a + 0) d
          rw [h2, ← hx] at h3
          refine ⟨x / 2, ?_⟩
          have : x = 2 * (x / 2) := by omega
          rw [this] at h3
          linarith
        simp [hx']
      · have h2' : ¬ 2 * a % d = 0 := by simpa using h2
        simp [h2']
  · simp

/-- div(d) of ⟨z⟩ is ⟨z / d⟩ for d ≥ 1. -/
theorem u_div_unrounded {z : ℚ} (hz : 0 ≤ z) {d : ℕ} (hd : 1 ≤ d) :
    u_div (unrounded z).toNat d = (unrounded (z / d)).toNat := by
  have hA : 0 ≤ ⌊2 * z⌋ := Int.floor_nonneg.mpr (by linarith)
  have hfl : ⌊2 * (z / d)⌋ = ⌊2 * z⌋ / (d : ℤ) := by
    rw [← Int.floor_div_natCast, mul_div_assoc]
  unfold unrounded
  rw [hfl]
  set A := ⌊2 * z⌋ with hAdef
  obtain ⟨a, ha⟩ : ∃ a : ℕ, A = a := ⟨A.toNat, (Int.toNat_of_nonneg hA).symm⟩
  have hdA : A / (d : ℤ) = ((a / d : ℕ) : ℤ) := by rw [ha]; push_cast; rfl
  have key := floor_div_eq_iff (z := z) hd
  rw [← hAdef] at key
  by_cases hs : (A : ℚ) = 2 * z
  · rw [if_pos hs]
    have e1 : (2 * A + 0).toNat = 2 * a + 0 := by rw [ha]; omega
    rw [e1, u_div_two_mul_add a 0 d (by norm_num) hd]
    by_cases hda : d ∣ a
    · have : ((A / (d : ℤ) : ℤ) : ℚ) = 2 * (z / d) :=
        key.mpr ⟨hs, by rw [ha]; exact_mod_cast hda⟩
      rw [if_pos this, if_pos ⟨rfl, hda⟩, hdA]; omega
    · have : ¬ ((A / (d : ℤ) : ℤ) : ℚ) = 2 * (z / d) := by
        rw [key]; rintro ⟨_, h⟩; apply hda; rw [ha] at h; exact_mod_cast h
      rw [if_neg this, if_neg (by tauto), hdA]; omega
  · rw [if_neg hs]
    have e1 : (2 * A + 1).toNat = 2 * a + 1 := by rw [ha]; omega
    rw [e1, u_div_two_mul_add a 1 d (by norm_num) hd]
    have : ¬ ((A / (d : ℤ) : ℤ) : ℚ) = 2 * (z / d) := by
      rw [key]; rintro ⟨h, _⟩; exact hs h
    rw [if_neg this, if_neg (by omega), hdA]; omega

/-- rsh(s) is div(2^s). -/
theorem u_rsh_eq_u_div (u s : ℕ) : u_rsh u s = u_div u (2 ^ s) := by
  simp [u_rsh, u_div, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

/-- rsh(s) of ⟨z⟩ is ⟨z / 2^s⟩. -/
theorem u_rsh_unrounded {z : ℚ} (hz : 0 ≤ z) (s : ℕ) :
    u_rsh (unrounded z).toNat s = (unrounded (z / 2 ^ s)).toNat := by
  rw [u_rsh_eq_u_div, u_div_unrounded hz (Nat.one_le_two_pow)]
  push_cast; rfl

/-! ## trimZeros -/

/-- One check of Cox's unoptimized trimZeros: if 10^n divides x, divide it out and add n to
the exponent. -/
def trim_step (n : ℕ) (xp : ℕ × ℤ) : ℕ × ℤ :=
  if xp.1 % 10 ^ n = 0 then (xp.1 / 10 ^ n, xp.2 + n) else xp

/-- Cox's trimZeros, unoptimized (fpfmt/unopt/fpfmt.go:227–254): x · 10^p with its trailing
zeros removed. Cut one zero or else return, then cut 8, 4, 2 and 1. It assumes x ends in at
most 16 zeros. -/
def trim_zeros (x : ℕ) (p : ℤ) : ℕ × ℤ :=
  if x % 10 ≠ 0 then (x, p)
  else trim_step 1 (trim_step 2 (trim_step 4 (trim_step 8 (x / 10, p + 1))))

/-- A check keeps the value x · 10^p, keeps x positive, and does not lower p. -/
theorem trim_step_spec (n : ℕ) (xp : ℕ × ℤ) (hx : 0 < xp.1) :
    ((trim_step n xp).1 : ℚ) * 10 ^ (trim_step n xp).2 = (xp.1 : ℚ) * 10 ^ xp.2 ∧
      0 < (trim_step n xp).1 ∧ xp.2 ≤ (trim_step n xp).2 := by
  unfold trim_step
  split_ifs with h
  · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    have hp : 0 < 10 ^ n := by positivity
    have hk' : xp.1 / 10 ^ n = k := by rw [hk]; exact Nat.mul_div_cancel_left _ hp
    simp only [hk']
    refine ⟨?_, ?_, by omega⟩
    · rw [hk, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [hk, h0] at hx; simp at hx
      · exact h0
  · exact ⟨rfl, hx, le_rfl⟩

/-- If 10^(2n) does not divide x, then after the check 10^n does not divide it. -/
theorem trim_step_not_dvd (n : ℕ) (xp : ℕ × ℤ) (h : ¬ 10 ^ (2 * n) ∣ xp.1) :
    ¬ 10 ^ n ∣ (trim_step n xp).1 := by
  unfold trim_step
  split_ifs with h1
  · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h1
    have hp : 0 < 10 ^ n := by positivity
    have hk' : xp.1 / 10 ^ n = k := by rw [hk]; exact Nat.mul_div_cancel_left _ hp
    simp only [hk']
    rintro ⟨j, rfl⟩
    apply h
    exact ⟨j, by rw [hk, two_mul, pow_add]; ring⟩
  · exact fun h2 => h1 (Nat.mod_eq_zero_of_dvd h2)

/-- **trimZeros**: for 0 < x with fewer than 17 trailing zeros, the result has no trailing
zero and the same value x · 10^p, and its exponent is at least p. -/
theorem trim_zeros_spec (x : ℕ) (p : ℤ) (hx : 0 < x) (h17 : ¬ 10 ^ 17 ∣ x) :
    (trim_zeros x p).1 % 10 ≠ 0 ∧
      ((trim_zeros x p).1 : ℚ) * 10 ^ (trim_zeros x p).2 = (x : ℚ) * 10 ^ p ∧
      0 < (trim_zeros x p).1 ∧ p ≤ (trim_zeros x p).2 := by
  unfold trim_zeros
  split_ifs with h
  · exact ⟨h, rfl, hx, le_rfl⟩
  · have h10 : x % 10 = 0 := by omega
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h10
    have hk' : x / 10 = k := by rw [hk]; omega
    have hkpos : 0 < k := by omega
    set x0 : ℕ × ℤ := (x / 10, p + 1) with hx0
    have h0v : (x0.1 : ℚ) * 10 ^ x0.2 = (x : ℚ) * 10 ^ p := by
      rw [hx0]; simp only; rw [hk', hk, zpow_add₀ (by norm_num)]; push_cast; ring
    have h0p : 0 < x0.1 := by rw [hx0]; simp only; omega
    have h16 : ¬ 10 ^ (2 * 8) ∣ x0.1 := by
      rw [hx0]; simp only; rw [hk']
      rintro ⟨j, hj⟩; apply h17; exact ⟨j, by rw [hk, hj]; ring⟩
    obtain ⟨h1v, h1p, h1e⟩ := trim_step_spec 8 x0 h0p
    have h1d := trim_step_not_dvd 8 x0 h16
    obtain ⟨h2v, h2p, h2e⟩ := trim_step_spec 4 _ h1p
    have h2d := trim_step_not_dvd 4 _ h1d
    obtain ⟨h3v, h3p, h3e⟩ := trim_step_spec 2 _ h2p
    have h3d := trim_step_not_dvd 2 _ h2d
    obtain ⟨h4v, h4p, h4e⟩ := trim_step_spec 1 _ h3p
    have h4d := trim_step_not_dvd 1 _ h3d
    refine ⟨fun h' => h4d (by simpa using Nat.dvd_of_mod_eq_zero h'), ?_, h4p, ?_⟩
    · rw [h4v, h3v, h2v, h1v, h0v]
    · have : x0.2 = p + 1 := by rw [hx0]
      omega

end Uscale
