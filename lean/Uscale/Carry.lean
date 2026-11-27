/-
Cox's Lemmas 3 to 6: when Scale, which uses the rounded-up table entry pm, agrees with
Scaleℝ (docs/PROOF.md#theorem-map).

Source: Russ Cox, "Fast Unrounded Scaling: Proof by Ivy", 19 January 2026,
<https://research.swtch.com/fp-proof>, sections "Exact Results" and "Inexact Results".

The error analysis. pm = ⌈pmℝ⌉, so x · pm = x · pmℝ + ε₁ with 0 ≤ ε₁ ≤ x < 2^b. Hence
U = ⌊x · pm / 2^b⌋ is W = ⌊x · pmℝ / 2^b⌋ plus a carry of 0 or 1 (`carry_bounds`), and the
carry is 0 when bottomℝ = 0 (`carry_zero_of_bottomR`). top and middle are U div and mod 2^m;
topℝ and middleℝ are W div and mod 2^m.
-/
import Uscale.Scale

namespace Uscale

/-! ### The two integers U and W -/

/-- U = ⌊x · pm / 2^b⌋: top ‖ middle. -/
def prodHi (x : ℕ) (p : ℤ) : ℕ := x * pm p / 2 ^ bits x

/-- W = ⌊x · pmℝ / 2^b⌋: topℝ ‖ middleℝ. -/
def prodHiR (x : ℕ) (p : ℤ) : ℤ := ⌊(x : ℚ) * pmR p / 2 ^ bits x⌋

theorem top_eq (x : ℕ) (e p : ℤ) :
    top x e p = prodHi x p / 2 ^ (middleBits x e p).toNat := by
  rw [top, prodHi, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    Nat.mul_comm (2 ^ (middleBits x e p).toNat)]

theorem middle_eq (x : ℕ) (e p : ℤ) :
    middle x e p = prodHi x p % 2 ^ (middleBits x e p).toNat := rfl

theorem topR_eq (x : ℕ) (e p : ℤ) :
    topR x e p = prodHiR x p / 2 ^ (middleBits x e p).toNat := topR_eq_ediv x e p

theorem middleR_eq (x : ℕ) (e p : ℤ) :
    middleR x e p = prodHiR x p % 2 ^ (middleBits x e p).toNat := rfl

/-! ### Bounds on the table entry and the product -/

theorem pmR_pos (p : ℤ) : 0 < pmR p := by unfold pmR; positivity

/-- pmℝ ≤ pm < pmℝ + 1. -/
theorem pm_bounds (p : ℤ) : pmR p ≤ pm p ∧ (pm p : ℚ) < pmR p + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (pmR_pos p).le⟩

/-- x · pmℝ ≤ x · pm < x · pmℝ + 2^b: the product error ε₁ is less than 2^b. -/
theorem prod_bounds (x : ℕ) (p : ℤ) :
    (x : ℚ) * pmR p ≤ (x : ℚ) * pm p ∧ (x : ℚ) * pm p < (x : ℚ) * pmR p + 2 ^ bits x := by
  obtain ⟨h1, h2⟩ := pm_bounds p
  have hx : (x : ℚ) < 2 ^ bits x := by exact_mod_cast Nat.lt_size_self x
  have hx0 : (0 : ℚ) ≤ x := Nat.cast_nonneg x
  refine ⟨mul_le_mul_of_nonneg_left h1 hx0, ?_⟩
  nlinarith

theorem prodHi_eq_floor (x : ℕ) (p : ℤ) :
    (prodHi x p : ℤ) = ⌊(x : ℚ) * pm p / 2 ^ bits x⌋ := by
  have h := Rat.floor_natCast_div_natCast (x * pm p) (2 ^ bits x)
  push_cast at h
  rw [prodHi, h]
  push_cast
  rfl

/-- The carry from bottom into middle is 0 or 1: W ≤ U ≤ W + 1. -/
theorem carry_bounds (x : ℕ) (p : ℤ) :
    prodHiR x p ≤ prodHi x p ∧ (prodHi x p : ℤ) ≤ prodHiR x p + 1 := by
  obtain ⟨h1, h2⟩ := prod_bounds x p
  have hb : (0 : ℚ) < 2 ^ bits x := by positivity
  rw [prodHi_eq_floor, prodHiR]
  constructor
  · exact Int.floor_mono (div_le_div_of_nonneg_right h1 hb.le)
  · have hfl := Int.lt_floor_add_one ((x : ℚ) * pmR p / 2 ^ bits x)
    have hlt : (x : ℚ) * pm p / 2 ^ bits x < (x : ℚ) * pmR p / 2 ^ bits x + 1 := by
      rw [div_add_one hb.ne', div_lt_div_iff_of_pos_right hb]
      linarith
    have : ⌊(x : ℚ) * pm p / 2 ^ bits x⌋ < ⌊(x : ℚ) * pmR p / 2 ^ bits x⌋ + 2 := by
      rw [Int.floor_lt]
      push_cast
      linarith
    omega

/-- 0 ≤ bottomℝ < 2^b. -/
theorem bottomR_bounds (x : ℕ) (p : ℤ) : 0 ≤ bottomR x p ∧ bottomR x p < 2 ^ bits x := by
  have hb : (0 : ℚ) < 2 ^ bits x := by positivity
  have h1 := Int.floor_le ((x : ℚ) * pmR p / 2 ^ bits x)
  have h2 := Int.lt_floor_add_one ((x : ℚ) * pmR p / 2 ^ bits x)
  rw [le_div_iff₀ hb] at h1
  rw [div_lt_iff₀ hb] at h2
  unfold bottomR
  constructor <;> nlinarith

/-- With no fractional bottom bits there is no carry: U = W. -/
theorem carry_zero_of_bottomR (x : ℕ) (p : ℤ) (h : bottomR x p = 0) :
    (prodHi x p : ℤ) = prodHiR x p := by
  obtain ⟨hlo, -⟩ := carry_bounds x p
  obtain ⟨-, h2⟩ := prod_bounds x p
  have hb : (0 : ℚ) < 2 ^ bits x := by positivity
  have hy : (x : ℚ) * pmR p = 2 ^ bits x * prodHiR x p := by
    rw [bottomR] at h
    rw [prodHiR]
    linarith
  have : (prodHi x p : ℤ) < prodHiR x p + 1 := by
    rw [prodHi_eq_floor, Int.floor_lt, div_lt_iff₀ hb]
    push_cast
    linarith
  omega

/-- 0 ≤ middleℝ < 2^m. -/
theorem middleR_bounds (x : ℕ) (e p : ℤ) :
    0 ≤ middleR x e p ∧ middleR x e p < 2 ^ (middleBits x e p).toNat := by
  have hK : (0 : ℤ) < 2 ^ (middleBits x e p).toNat := by positivity
  rw [middleR_eq]
  exact ⟨Int.emod_nonneg _ hK.ne', Int.emod_lt_of_pos _ hK⟩

/-- lowR = middleℝ · 2^b + bottomℝ lies in [0, 2^(m+b)). -/
theorem lowR_bounds (x : ℕ) (e p : ℤ) :
    0 ≤ lowR x e p ∧ lowR x e p < 2 ^ (middleBits x e p).toNat * 2 ^ bits x := by
  obtain ⟨hm0, hm1⟩ := middleR_bounds x e p
  obtain ⟨hb0, hb1⟩ := bottomR_bounds x p
  have hm0' : (0 : ℚ) ≤ middleR x e p := by exact_mod_cast hm0
  have hm1' : (middleR x e p : ℚ) + 1 ≤ 2 ^ (middleBits x e p).toNat := by
    exact_mod_cast hm1
  have hb : (0 : ℚ) < 2 ^ bits x := by positivity
  unfold lowR
  constructor <;> nlinarith

/-- (W + c) div and mod K, when the low part does not wrap. -/
theorem ediv_emod_add_of_lt {W c K : ℤ} (hK : 0 < K) (hc : 0 ≤ c) (h : W % K + c < K) :
    (W + c) / K = W / K ∧ (W + c) % K = W % K + c := by
  rw [Int.ediv_emod_unique hK]
  have h1 := Int.emod_add_mul_ediv W K
  have h2 := Int.emod_nonneg W hK.ne'
  refine ⟨?_, ?_, h⟩ <;> linarith

/-! ### Lemma 3 -/

/-- **Lemma 3** (Cox). For exact results, Scale computes uscale, and middle = 0 (so
middle ≠ 1). -/
theorem scale_exact (x : ℕ) (e p : ℤ) (hm : 0 ≤ middleBits x e p) (hex : lowR x e p = 0) :
    scale x e p = uscaleQ x e p ∧ middle x e p = 0 := by
  obtain ⟨hm0, -⟩ := middleR_bounds x e p
  obtain ⟨hb0, -⟩ := bottomR_bounds x p
  have hb : (0 : ℚ) < 2 ^ bits x := by positivity
  have hmb : (0 : ℚ) ≤ (middleR x e p : ℚ) * 2 ^ bits x :=
    mul_nonneg (by exact_mod_cast hm0) hb.le
  rw [lowR] at hex
  have hbz : bottomR x p = 0 := by linarith
  have hmz : middleR x e p = 0 := by
    have : (middleR x e p : ℚ) * 2 ^ bits x = 0 := by linarith
    exact_mod_cast (mul_eq_zero.mp this).resolve_right hb.ne'
  have hU := carry_zero_of_bottomR x p hbz
  have hmid : middle x e p = 0 := by
    have : (middle x e p : ℤ) = middleR x e p := by
      rw [middle_eq, middleR_eq]
      push_cast
      rw [hU]
    exact_mod_cast this.trans hmz
  refine ⟨scale_correct_of_fields x e p hm ?_ ?_, hmid⟩
  · rw [top_eq, topR_eq]
    push_cast
    rw [hU]
  · rw [hmid, lowR, hmz, hbz]
    simp

/-! ### Lemmas 4 to 6 -/

/-- **Lemma 4** (Cox). For inexact results, if middle ≠ 0, then Scale computes uscale. -/
theorem scale_of_middle_ne_zero (x : ℕ) (e p : ℤ) (hm : 0 ≤ middleBits x e p)
    (hinex : lowR x e p ≠ 0) (hmid : middle x e p ≠ 0) :
    scale x e p = uscaleQ x e p := by
  refine scale_correct_of_fields x e p hm ?_ ⟨fun _ => hinex, fun _ => hmid⟩
  have hK : (0 : ℤ) < 2 ^ (middleBits x e p).toNat := by positivity
  obtain ⟨h1, h2⟩ := carry_bounds x p
  rw [top_eq, topR_eq]
  push_cast
  rcases (show (prodHi x p : ℤ) = prodHiR x p ∨ (prodHi x p : ℤ) = prodHiR x p + 1 by omega)
    with h | h
  · rw [h]
  · rw [h]
    have hlt : prodHiR x p % 2 ^ (middleBits x e p).toNat + 1
        < 2 ^ (middleBits x e p).toNat := by
      have h3 := Int.emod_lt_of_pos (prodHiR x p) hK
      rcases lt_or_eq_of_le (show prodHiR x p % 2 ^ (middleBits x e p).toNat + 1
          ≤ 2 ^ (middleBits x e p).toNat by omega) with h' | h'
      · exact h'
      · -- The carry wraps middle to 0, which hmid rules out.
        exfalso
        apply hmid
        have h4 := Int.emod_add_mul_ediv (prodHiR x p) (2 ^ (middleBits x e p).toNat)
        have hw : prodHiR x p + 1 = 2 ^ (middleBits x e p).toNat
            * (prodHiR x p / 2 ^ (middleBits x e p).toNat + 1) := by linarith
        have h0 : (middle x e p : ℤ) = 0 := by
          rw [middle_eq]
          push_cast
          rw [h, hw, Int.mul_emod_right]
        exact_mod_cast h0
    exact (ediv_emod_add_of_lt hK (by norm_num) hlt).1

/-- **Lemmas 5 and 6** (Cox). If middleℝ ∈ [1, 2^m − 2], then Scale computes uscale and
middle ≥ middleℝ. So middleℝ ≥ 2 gives middle ≥ 2 (Lemma 6). The result is inexact, since
middleℝ ≠ 0. -/
theorem scale_inexact_mid (x : ℕ) (e p : ℤ) (hm : 0 ≤ middleBits x e p)
    (h1 : 1 ≤ middleR x e p) (h2 : middleR x e p + 2 ≤ 2 ^ (middleBits x e p).toNat) :
    scale x e p = uscaleQ x e p ∧ middleR x e p ≤ middle x e p := by
  have hK : (0 : ℤ) < 2 ^ (middleBits x e p).toNat := by positivity
  obtain ⟨hc0, hc1⟩ := carry_bounds x p
  -- middle = middleℝ + carry, with no wrap.
  have hmid : (middle x e p : ℤ) = middleR x e p + ((prodHi x p : ℤ) - prodHiR x p) := by
    have hlt : prodHiR x p % 2 ^ (middleBits x e p).toNat + ((prodHi x p : ℤ) - prodHiR x p)
        < 2 ^ (middleBits x e p).toNat := by
      rw [middleR_eq] at h2
      omega
    have := (ediv_emod_add_of_lt hK (by omega) hlt).2
    rw [add_sub_cancel] at this
    rw [middle_eq, middleR_eq]
    push_cast
    exact this
  have hge : middleR x e p ≤ middle x e p := by omega
  have hinex : lowR x e p ≠ 0 := by
    obtain ⟨hb0, -⟩ := bottomR_bounds x p
    have hb : (0 : ℚ) < 2 ^ bits x := by positivity
    have : (1 : ℚ) ≤ middleR x e p := by exact_mod_cast h1
    rw [lowR]
    nlinarith
  have hne : middle x e p ≠ 0 := by
    intro h0
    rw [h0] at hge
    push_cast at hge
    omega
  exact ⟨scale_of_middle_ne_zero x e p hm hinex hne, hge⟩

/-- From bounds on lowR to bounds on middleℝ: lowR ≥ 2^(b+1) gives middleℝ ≥ 2, and
lowR ≤ 2^(m+b) − 2^(b+1) gives middleℝ ≤ 2^m − 2. -/
theorem middleR_range_of_lowR (x : ℕ) (e p : ℤ)
    (hlo : 2 ^ (bits x + 1) ≤ lowR x e p)
    (hhi : lowR x e p + 2 ^ (bits x + 1) ≤ 2 ^ (middleBits x e p).toNat * 2 ^ bits x) :
    2 ≤ middleR x e p ∧ middleR x e p + 2 ≤ 2 ^ (middleBits x e p).toNat := by
  obtain ⟨hb0, hb1⟩ := bottomR_bounds x p
  have hb : (0 : ℚ) < 2 ^ bits x := by positivity
  rw [lowR, pow_succ] at hlo hhi
  constructor
  · have : (1 : ℚ) < middleR x e p := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith
    have : (1 : ℤ) < middleR x e p := by exact_mod_cast this
    omega
  · have : (middleR x e p : ℚ) + 2 ≤ 2 ^ (middleBits x e p).toNat := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    exact_mod_cast this

end Uscale
