/-
Cox's Scale and Scaleℝ, and his Lemmas 1 and 2 (docs/PROOF.md#theorem-map).

Source: Russ Cox, "Fast Unrounded Scaling: Proof by Ivy", 19 January 2026,
<https://research.swtch.com/fp-proof>, sections up to "Exact Results".

Two corrections to the text, both forced by Cox's own proof of Lemma 1:
* Scale defines m = e + pe + b − 1, but Scaleℝ and the proof use m = −e − pe − b − 1.
  Only the latter makes x · pmℝ / 2^(m+b) equal 2 · x · 2^e · 10^p. We use it for both.
* Scaleℝ defines middleℝ and bottomℝ from x · pm. They must use x · pmℝ, since bottomℝ
  "may not be an integer", and the proof of Lemma 1 expands them with pmℝ.
-/
import Uscale.Unrounded

namespace Uscale

/-- The binary exponent of the table entry for 10^p: pe = −127 − ⌈log₂ 10^−p⌉, so that
10^p / 2^pe lies in [2^127, 2^128). -/
def pe (p : ℤ) : ℤ := -127 - Int.clog 2 ((10 : ℚ) ^ (-p))

/-- The exact table value pmℝ = 10^p / 2^pe. -/
def pmR (p : ℤ) : ℚ := 10 ^ p / 2 ^ pe p

/-- The table entry pm = ⌈pmℝ⌉. -/
def pm (p : ℤ) : ℕ := ⌈pmR p⌉₊

/-- bits(x), the number of bits in the binary representation of x. -/
def bits (x : ℕ) : ℕ := Nat.size x

/-- The number of middle bits, m = −e − pe − b − 1 (see the note at the top). -/
def middleBits (x : ℕ) (e p : ℤ) : ℤ := -e - pe p - bits x - 1

/-! ### Scale: the integer algorithm

The product x · pm splits into top ‖ middle ‖ bottom, with b = bits x bottom bits and
m = middleBits middle bits. -/

/-- top = ⌊x · pm / 2^m / 2^b⌋. -/
def top (x : ℕ) (e p : ℤ) : ℕ :=
  x * pm p / 2 ^ (middleBits x e p).toNat / 2 ^ bits x

/-- middle = ⌊x · pm / 2^b⌋ mod 2^m. -/
def middle (x : ℕ) (e p : ℤ) : ℕ :=
  x * pm p / 2 ^ bits x % 2 ^ (middleBits x e p).toNat

/-- Scale(x, e, p) = top ‖ (middle ≠ 0). -/
def scale (x : ℕ) (e p : ℤ) : ℤ :=
  2 * top x e p + if middle x e p ≠ 0 then 1 else 0

/-! ### Scaleℝ: the same with exact rationals

Here y = x · pmℝ is an exact rational, so bottomℝ may be fractional. -/

/-- topℝ = ⌊x · pmℝ / 2^m / 2^b⌋. -/
def topR (x : ℕ) (e p : ℤ) : ℤ :=
  ⌊(x : ℚ) * pmR p / 2 ^ (middleBits x e p).toNat / 2 ^ bits x⌋

/-- middleℝ = ⌊x · pmℝ / 2^b⌋ mod 2^m. -/
def middleR (x : ℕ) (e p : ℤ) : ℤ :=
  ⌊(x : ℚ) * pmR p / 2 ^ bits x⌋ % 2 ^ (middleBits x e p).toNat

/-- bottomℝ = x · pmℝ mod 2^b, a rational in [0, 2^b). It does not depend on e. -/
def bottomR (x : ℕ) (p : ℤ) : ℚ :=
  (x : ℚ) * pmR p - 2 ^ bits x * ⌊(x : ℚ) * pmR p / 2 ^ bits x⌋

/-- middleℝ ‖ bottomℝ, the value of the low m + b bits. -/
def lowR (x : ℕ) (e p : ℤ) : ℚ :=
  (middleR x e p : ℚ) * 2 ^ bits x + bottomR x p

/-- Scaleℝ(x, e, p) = topℝ ‖ (middleℝ ‖ bottomℝ ≠ 0). -/
def scaleR (x : ℕ) (e p : ℤ) : ℤ :=
  2 * topR x e p + if lowR x e p ≠ 0 then 1 else 0

/-! ### Lemma 1 -/

/-- The scaled product is twice the value being unrounded:
x · pmℝ / 2^m / 2^b = 2 · x · 2^e · 10^p. -/
theorem scaled_eq (x : ℕ) (e p : ℤ) (hm : 0 ≤ middleBits x e p) :
    (x : ℚ) * pmR p / 2 ^ (middleBits x e p).toNat / 2 ^ bits x
      = 2 * ((x : ℚ) * 2 ^ e * 10 ^ p) := by
  have hM : ((middleBits x e p).toNat : ℤ) = -e - pe p - bits x - 1 := Int.toNat_of_nonneg hm
  -- 2^pe · 2^m · 2^b · 2 · 2^e = 2^(pe + m + b + 1 + e) = 2^0.
  have key : (2 : ℚ) ^ pe p * (2 ^ (middleBits x e p).toNat * 2 ^ bits x) * (2 * 2 ^ e) = 1 := by
    have h0 : pe p + (((middleBits x e p).toNat : ℤ) + (bits x : ℤ)) + (1 + e) = 0 := by
      rw [hM]; ring
    calc (2 : ℚ) ^ pe p * (2 ^ (middleBits x e p).toNat * 2 ^ bits x) * (2 * 2 ^ e)
        = (2 : ℚ) ^ (pe p + (((middleBits x e p).toNat : ℤ) + (bits x : ℤ)) + (1 + e)) := by
          simp only [zpow_add₀ (two_ne_zero' ℚ), zpow_natCast, zpow_one]
      _ = 1 := by rw [h0, zpow_zero]
  rw [pmR, mul_div_assoc', div_div, div_div, div_eq_iff (by positivity)]
  linear_combination (-(x : ℚ) * 10 ^ p) * key

/-- topℝ = ⌊x · pmℝ / 2^b⌋ / 2^m, an integer division. -/
theorem topR_eq_ediv (x : ℕ) (e p : ℤ) :
    topR x e p = ⌊(x : ℚ) * pmR p / 2 ^ bits x⌋ / 2 ^ (middleBits x e p).toNat := by
  have h := Int.floor_div_natCast ((x : ℚ) * pmR p / 2 ^ bits x)
    (2 ^ (middleBits x e p).toNat)
  push_cast at h
  rw [topR, div_right_comm, h]

/-- middleℝ ‖ bottomℝ = x · pmℝ − 2^(m+b) · topℝ: the low bits are what the floor drops. -/
theorem lowR_eq (x : ℕ) (e p : ℤ) :
    lowR x e p = (x : ℚ) * pmR p
      - 2 ^ (middleBits x e p).toNat * 2 ^ bits x * topR x e p := by
  -- w = 2^m · (w / 2^m) + w mod 2^m, read in ℚ, with w = ⌊x · pmℝ / 2^b⌋.
  have hdiv : ((2 ^ (middleBits x e p).toNat
        * (⌊(x : ℚ) * pmR p / 2 ^ bits x⌋ / 2 ^ (middleBits x e p).toNat)
        + ⌊(x : ℚ) * pmR p / 2 ^ bits x⌋ % 2 ^ (middleBits x e p).toNat : ℤ) : ℚ)
      = (⌊(x : ℚ) * pmR p / 2 ^ bits x⌋ : ℚ) := by
    rw [Int.mul_ediv_add_emod]
  push_cast at hdiv
  rw [lowR, middleR, bottomR, topR_eq_ediv]
  linear_combination (2 : ℚ) ^ bits x * hdiv

/-- **Lemma 1** (Cox). Scaleℝ computes uscale. The hypothesis says the middle has a
nonnegative number of bits; every use has m ≥ 66. -/
theorem scaleR_correct (x : ℕ) (e p : ℤ) (hm : 0 ≤ middleBits x e p) :
    scaleR x e p = uscaleQ x e p := by
  have hs := scaled_eq x e p hm
  have hc : (2 : ℚ) ^ (middleBits x e p).toNat * 2 ^ bits x ≠ 0 := by positivity
  have htop : topR x e p = ⌊2 * ((x : ℚ) * 2 ^ e * 10 ^ p)⌋ := by rw [topR, hs]
  have hy : (x : ℚ) * pmR p = 2 ^ (middleBits x e p).toNat * 2 ^ bits x
      * (2 * ((x : ℚ) * 2 ^ e * 10 ^ p)) := by
    rw [← hs]; field_simp
  -- The low bits are nonzero exactly when the floor of 2z drops something.
  have hlow : lowR x e p ≠ 0
      ↔ (⌊2 * ((x : ℚ) * 2 ^ e * 10 ^ p)⌋ : ℚ) ≠ 2 * ((x : ℚ) * 2 ^ e * 10 ^ p) := by
    rw [lowR_eq, hy, htop, ← mul_sub, mul_ne_zero_iff, sub_ne_zero]
    exact ⟨fun h => h.2.symm, fun h => ⟨hc, h.symm⟩⟩
  rw [scaleR, uscaleQ, unrounded, htop]
  by_cases h : (⌊2 * ((x : ℚ) * 2 ^ e * 10 ^ p)⌋ : ℚ) = 2 * ((x : ℚ) * 2 ^ e * 10 ^ p)
  · have h' : ¬ lowR x e p ≠ 0 := fun hl => hlow.mp hl h
    rw [ite_eq_right h', ite_eq_left h]
  · rw [ite_eq_left (hlow.mpr h), ite_eq_right h]

/-! ### Lemma 2 -/

/-- **Lemma 2** (Cox). If top = topℝ and (middle ≠ 0) ≡ (middleℝ ‖ bottomℝ ≠ 0), then
Scale computes uscale. -/
theorem scale_correct_of_fields (x : ℕ) (e p : ℤ) (hm : 0 ≤ middleBits x e p)
    (htop : (top x e p : ℤ) = topR x e p)
    (hmid : middle x e p ≠ 0 ↔ lowR x e p ≠ 0) :
    scale x e p = uscaleQ x e p := by
  rw [← scaleR_correct x e p hm, scale, scaleR, htop]
  by_cases h : middle x e p ≠ 0
  · rw [ite_eq_left h, ite_eq_left (hmid.mp h)]
  · have h' : ¬ lowR x e p ≠ 0 := fun hl => h (hmid.mpr hl)
    rw [ite_eq_right h, ite_eq_right h']

end Uscale
