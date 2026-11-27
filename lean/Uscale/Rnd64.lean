/-
The basic theory of rnd₆₄ (lean/Uscale/Spec.lean) and of the round trip interval
(lean/Uscale/Interval.lean).

What it proves, by section:
1. `roundHalfEven` is within 1/2 of its argument (`roundHalfEven_bounds`), monotone
   (`roundHalfEven_mono`), the identity on integers (`roundHalfEven_intCast`), and
   `roundHalfEven_eq_iff` says exactly which r round to n: [n − 1/2, n + 1/2] for even n,
   the open interval for odd n.
2. `rnd64Val`, rnd₆₄ with an unbounded exponent. `rnd64_eq`: rnd64 is rnd64Val, with a result
   of 2^1024 or more read as infinity. `rnd64Val_mono`: monotone on y ≥ 0.
3. `rnd64_convex`: the y ≥ 0 that read back as a given v form an interval.
4. Doubles: `magnitude_pos`, `quantumExp_magnitude` (the spacing at b is 2^(expo b)),
   `rnd64_magnitude` (every finite double reads back as itself).
5. `rnd64_eq_some_iff`: for a positive finite pattern b and every y,
   rnd64 y = some (magnitude b) ↔ InRoundTrip b y. Also the position and width of the
   interval (`lowerMid_pos`, `lowerMid_lt_magnitude`, `magnitude_lt_upperMid`,
   `upperMid_sub_lowerMid_le`).
6. Neighbouring patterns: `magnitude_strictMono` and `magnitude_injective` on b < 2^63, and
   `upperMid_eq`, `lowerMid_eq`: the two midpoints of Interval.lean really are halfway to the
   magnitudes of the patterns b + 1 and b − 1.
7. `isShortest_unique`: `IsShortest v` determines d and k, for every v.

What it relies on: the definitions in Spec.lean and Interval.lean, and Mathlib. Over ℤ, ℕ and
ℚ only. No `sorry`, no `native_decide`, and no axiom beyond propext, Classical.choice and
Quot.sound.
-/
import Uscale.Interval

namespace Uscale

/-! ## 1. roundHalfEven -/

/-- roundHalfEven r is within 1/2 of r. -/
theorem roundHalfEven_bounds (r : ℚ) :
    r - 1 / 2 ≤ roundHalfEven r ∧ (roundHalfEven r : ℚ) ≤ r + 1 / 2 := by
  have h1 := Int.floor_le r
  have h2 := Int.lt_floor_add_one r
  unfold roundHalfEven
  split_ifs with ha hb hc <;> push_cast <;> constructor <;> linarith

theorem abs_sub_roundHalfEven_le (r : ℚ) : |r - roundHalfEven r| ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := roundHalfEven_bounds r
  rw [abs_le]
  constructor <;> linarith

/-- An integer closer than 1/2 to r is roundHalfEven r. -/
theorem roundHalfEven_eq_of_abs_lt {r : ℚ} {n : ℤ} (h : |r - n| < 1 / 2) :
    roundHalfEven r = n := by
  obtain ⟨h1, h2⟩ := roundHalfEven_bounds r
  rw [abs_lt] at h
  have a : ((roundHalfEven r : ℤ) : ℚ) < n + 1 := by linarith [h.1]
  have b : (n : ℚ) < roundHalfEven r + 1 := by linarith [h.2]
  have a' : roundHalfEven r < n + 1 := by exact_mod_cast a
  have b' : n < roundHalfEven r + 1 := by exact_mod_cast b
  omega

theorem roundHalfEven_intCast (n : ℤ) : roundHalfEven (n : ℚ) = n :=
  roundHalfEven_eq_of_abs_lt (by simp)

theorem roundHalfEven_zero : roundHalfEven 0 = 0 := by
  simpa using roundHalfEven_intCast 0

/-- A tie goes to the even neighbour. -/
theorem roundHalfEven_add_half (n : ℤ) :
    roundHalfEven ((n : ℚ) + 1 / 2) = if n % 2 = 0 then n else n + 1 := by
  have hf : ⌊(n : ℚ) + 1 / 2⌋ = n := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have hd : (n : ℚ) + 1 / 2 - n = 1 / 2 := by ring
  unfold roundHalfEven
  rw [hf, hd]
  simp

/-- Exactly which r round to n: the closed interval [n − 1/2, n + 1/2] when n is even, the
open one when n is odd. -/
theorem roundHalfEven_eq_iff (r : ℚ) (n : ℤ) :
    roundHalfEven r = n ↔
      if n % 2 = 0 then (n : ℚ) - 1 / 2 ≤ r ∧ r ≤ n + 1 / 2
      else (n : ℚ) - 1 / 2 < r ∧ r < n + 1 / 2 := by
  have hlo : ((n - 1 : ℤ) : ℚ) + 1 / 2 = n - 1 / 2 := by push_cast; ring
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := roundHalfEven_bounds r
    rw [h] at h1 h2
    split_ifs with hn
    · constructor <;> linarith
    · constructor
      · refine lt_of_le_of_ne (by linarith) fun e => ?_
        have := roundHalfEven_add_half (n - 1)
        rw [hlo, e, h, ite_eq_left (by omega)] at this
        omega
      · refine lt_of_le_of_ne (by linarith) fun e => ?_
        have := roundHalfEven_add_half n
        rw [← e, h, ite_eq_right hn] at this
        omega
  · intro h
    split_ifs at h with hn
    · obtain ⟨h1, h2⟩ := h
      rcases h1.lt_or_eq with h1 | h1
      · rcases h2.lt_or_eq with h2 | h2
        · exact roundHalfEven_eq_of_abs_lt (by rw [abs_lt]; constructor <;> linarith)
        · rw [h2, roundHalfEven_add_half, ite_eq_left hn]
      · rw [← h1, ← hlo, roundHalfEven_add_half, ite_eq_right (by omega)]
        ring
    · obtain ⟨h1, h2⟩ := h
      exact roundHalfEven_eq_of_abs_lt (by rw [abs_lt]; constructor <;> linarith)

theorem roundHalfEven_mono {r s : ℚ} (h : r ≤ s) : roundHalfEven r ≤ roundHalfEven s := by
  obtain ⟨a1, a2⟩ := roundHalfEven_bounds r
  obtain ⟨b1, b2⟩ := roundHalfEven_bounds s
  rcases h.lt_or_eq with h | rfl
  · by_contra hc
    have hc' : roundHalfEven s + 1 ≤ roundHalfEven r := by omega
    have : ((roundHalfEven s + 1 : ℤ) : ℚ) ≤ roundHalfEven r := by exact_mod_cast hc'
    push_cast at this
    linarith
  · exact le_rfl

theorem roundHalfEven_le_of_lt {r : ℚ} {n : ℤ} (h : r < n + 1 / 2) : roundHalfEven r ≤ n := by
  obtain ⟨_, h2⟩ := roundHalfEven_bounds r
  have : ((roundHalfEven r : ℤ) : ℚ) < n + 1 := by linarith
  have : roundHalfEven r < n + 1 := by exact_mod_cast this
  omega

theorem le_roundHalfEven_of_lt {r : ℚ} {n : ℤ} (h : n - 1 / 2 < r) : n ≤ roundHalfEven r := by
  obtain ⟨h1, _⟩ := roundHalfEven_bounds r
  have : (n : ℚ) < roundHalfEven r + 1 := by linarith
  have : n < roundHalfEven r + 1 := by exact_mod_cast this
  omega

/-! ## 2. rnd64Val: rnd₆₄ with an unbounded exponent -/

/-- rnd₆₄ without the overflow to infinity: y rounded to a multiple of 2^q, q = quantumExp y,
ties to even. -/
def rnd64Val (y : ℚ) : ℚ := roundHalfEven (y / 2 ^ quantumExp y) * 2 ^ quantumExp y

/-- rnd₆₄ is rnd64Val, with a result of 2^1024 or more read as infinity. -/
theorem rnd64_eq (y : ℚ) :
    rnd64 y = if rnd64Val y < 2 ^ 1024 then some (rnd64Val y) else none := rfl

theorem rnd64_eq_some_iff_val {y v : ℚ} : rnd64 y = some v ↔ rnd64Val y = v ∧ v < 2 ^ 1024 := by
  rw [rnd64_eq]
  by_cases h : rnd64Val y < 2 ^ 1024
  · rw [ite_eq_left h, Option.some.injEq]
    exact ⟨fun e => ⟨e, e ▸ h⟩, fun e => e.1⟩
  · rw [ite_eq_right h]
    simp only [reduceCtorEq, false_iff, not_and]
    intro e
    rwa [← e]

theorem neg1074_le_quantumExp (y : ℚ) : -1074 ≤ quantumExp y := le_max_left _ _

private theorem two_cast : ((2 : ℕ) : ℚ) = 2 := by norm_num

theorem quantumExp_mono {y₁ y₂ : ℚ} (h0 : 0 < y₁) (h : y₁ ≤ y₂) :
    quantumExp y₁ ≤ quantumExp y₂ := by
  unfold quantumExp
  have := Int.log_mono_right (b := 2) h0 h
  omega

/-- Above the subnormals, y is at least 2^(q + 52), q = quantumExp y. -/
theorem two_zpow_le_of_quantumExp {y : ℚ} (h0 : 0 < y) (h : -1074 < quantumExp y) :
    (2 : ℚ) ^ (quantumExp y + 52) ≤ y := by
  have hq : quantumExp y + 52 = Int.log 2 y := by unfold quantumExp at h ⊢; omega
  rw [hq]
  have := Int.zpow_log_le_self (b := 2) (by norm_num) h0
  rwa [two_cast] at this

/-- y is below 2^(q + 53), q = quantumExp y. -/
theorem lt_two_zpow_quantumExp (y : ℚ) : y < (2 : ℚ) ^ (quantumExp y + 53) := by
  have h1 := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) y
  rw [two_cast] at h1
  have h2 : Int.log 2 y + 1 ≤ quantumExp y + 53 := by unfold quantumExp; omega
  exact h1.trans_le (zpow_le_zpow_right₀ (by norm_num) h2)

theorem quantumExp_le_of_lt {y : ℚ} {q : ℤ} (h0 : 0 < y) (hq : -1074 ≤ q)
    (h : y < (2 : ℚ) ^ (q + 53)) : quantumExp y ≤ q := by
  rw [← two_cast, Int.lt_zpow_iff_log_lt (by norm_num) h0] at h
  unfold quantumExp
  omega

theorem le_quantumExp_of_le {y : ℚ} {q : ℤ} (h : (2 : ℚ) ^ (q + 52) ≤ y) : q ≤ quantumExp y := by
  have h0 : 0 < y := lt_of_lt_of_le (zpow_pos (by norm_num) _) h
  rw [← two_cast, Int.zpow_le_iff_le_log (by norm_num) h0] at h
  unfold quantumExp
  omega

/-- The spacing of doubles in the binade [2^(q+52), 2^(q+53)) is 2^q. -/
theorem quantumExp_eq {y : ℚ} {q : ℤ} (hq : -1074 ≤ q) (h1 : (2 : ℚ) ^ (q + 52) ≤ y)
    (h2 : y < (2 : ℚ) ^ (q + 53)) : quantumExp y = q :=
  le_antisymm (quantumExp_le_of_lt (lt_of_lt_of_le (zpow_pos (by norm_num) _) h1) hq h2)
    (le_quantumExp_of_le h1)

theorem rnd64Val_zero : rnd64Val 0 = 0 := by
  simp [rnd64Val, roundHalfEven_zero]

theorem rnd64Val_nonneg {y : ℚ} (h : 0 ≤ y) : 0 ≤ rnd64Val y := by
  unfold rnd64Val
  have hu : (0 : ℚ) < 2 ^ quantumExp y := zpow_pos (by norm_num) _
  have : roundHalfEven 0 ≤ roundHalfEven (y / 2 ^ quantumExp y) :=
    roundHalfEven_mono (div_nonneg h hu.le)
  rw [roundHalfEven_zero] at this
  exact mul_nonneg (by exact_mod_cast this) hu.le

theorem rnd64Val_nonpos {y : ℚ} (h : y ≤ 0) : rnd64Val y ≤ 0 := by
  unfold rnd64Val
  have hu : (0 : ℚ) < 2 ^ quantumExp y := zpow_pos (by norm_num) _
  have : roundHalfEven (y / 2 ^ quantumExp y) ≤ roundHalfEven 0 :=
    roundHalfEven_mono (div_nonpos_of_nonpos_of_nonneg h hu.le)
  rw [roundHalfEven_zero] at this
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast this) hu.le

/-- rnd64Val y is at most 2^(q + 53), q = quantumExp y. -/
theorem rnd64Val_le_two_zpow (y : ℚ) : rnd64Val y ≤ (2 : ℚ) ^ (quantumExp y + 53) := by
  unfold rnd64Val
  set q := quantumExp y
  have hu : (0 : ℚ) < 2 ^ q := zpow_pos (by norm_num) _
  have h1 : y / 2 ^ q < ((2 ^ 53 : ℤ) : ℚ) + 1 / 2 := by
    rw [div_lt_iff₀ hu]
    have := lt_two_zpow_quantumExp y
    rw [zpow_add₀ (by norm_num)] at this
    push_cast
    norm_num at this ⊢
    nlinarith
  have h2 : ((roundHalfEven (y / 2 ^ q) : ℤ) : ℚ) ≤ ((2 ^ 53 : ℤ) : ℚ) := by
    exact_mod_cast roundHalfEven_le_of_lt h1
  rw [zpow_add₀ (by norm_num)]
  push_cast at h2
  norm_num at h2 ⊢
  nlinarith

/-- Above the subnormals, rnd64Val y is at least 2^(q + 52), q = quantumExp y. -/
theorem two_zpow_le_rnd64Val {y : ℚ} (h0 : 0 < y) (h : -1074 < quantumExp y) :
    (2 : ℚ) ^ (quantumExp y + 52) ≤ rnd64Val y := by
  unfold rnd64Val
  set q := quantumExp y
  have hu : (0 : ℚ) < 2 ^ q := zpow_pos (by norm_num) _
  have h1 : ((2 ^ 52 : ℤ) : ℚ) - 1 / 2 < y / 2 ^ q := by
    rw [lt_div_iff₀ hu]
    have := two_zpow_le_of_quantumExp h0 h
    rw [zpow_add₀ (by norm_num)] at this
    push_cast
    norm_num at this ⊢
    nlinarith
  have h2 : ((2 ^ 52 : ℤ) : ℚ) ≤ ((roundHalfEven (y / 2 ^ q) : ℤ) : ℚ) := by
    exact_mod_cast le_roundHalfEven_of_lt h1
  rw [zpow_add₀ (by norm_num)]
  push_cast at h2
  norm_num at h2 ⊢
  nlinarith

/-- rnd₆₄ is monotone on y ≥ 0. -/
theorem rnd64Val_mono {y₁ y₂ : ℚ} (h0 : 0 ≤ y₁) (h : y₁ ≤ y₂) : rnd64Val y₁ ≤ rnd64Val y₂ := by
  rcases h0.lt_or_eq with h0 | h0
  · have hq := quantumExp_mono h0 h
    rcases hq.lt_or_eq with hlt | heq
    · calc rnd64Val y₁ ≤ (2 : ℚ) ^ (quantumExp y₁ + 53) := rnd64Val_le_two_zpow y₁
        _ ≤ (2 : ℚ) ^ (quantumExp y₂ + 52) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ ≤ rnd64Val y₂ := two_zpow_le_rnd64Val (lt_of_lt_of_le h0 h)
            (by have := neg1074_le_quantumExp y₁; omega)
    · unfold rnd64Val
      rw [heq]
      have hu : (0 : ℚ) < 2 ^ quantumExp y₂ := zpow_pos (by norm_num) _
      apply mul_le_mul_of_nonneg_right _ hu.le
      exact_mod_cast roundHalfEven_mono (div_le_div_of_nonneg_right h hu.le)
  · rw [← h0, rnd64Val_zero]
    exact rnd64Val_nonneg (h0 ▸ h)

/-! ## 3. Convexity -/

/-- Everything between two points that read back as v reads back as v. -/
theorem rnd64_convex {y₁ y y₂ v : ℚ} (h₁ : 0 ≤ y₁) (h₁y : y₁ ≤ y) (hy₂ : y ≤ y₂)
    (hv₁ : rnd64 y₁ = some v) (hv₂ : rnd64 y₂ = some v) : rnd64 y = some v := by
  rw [rnd64_eq_some_iff_val] at hv₁ hv₂ ⊢
  obtain ⟨e₁, hv⟩ := hv₁
  obtain ⟨e₂, -⟩ := hv₂
  refine ⟨le_antisymm ?_ ?_, hv⟩
  · rw [← e₂]
    exact rnd64Val_mono (h₁.trans h₁y) hy₂
  · rw [← e₁]
    exact rnd64Val_mono h₁ h₁y

/-! ## 4. Doubles -/

theorem fracField_lt (b : ℕ) : fracField b < 2 ^ 52 := Nat.mod_lt _ (by norm_num)

theorem mant_lt (b : ℕ) : mant b < 2 ^ 53 := by
  have := fracField_lt b
  unfold mant
  split_ifs <;> omega

theorem two_pow_le_mant {b : ℕ} (h : expField b ≠ 0) : 2 ^ 52 ≤ mant b := by
  unfold mant
  rw [ite_eq_right h]
  omega

theorem mant_lt_of_expField_eq_zero {b : ℕ} (h : expField b = 0) : mant b < 2 ^ 52 := by
  unfold mant
  rw [ite_eq_left h]
  exact fracField_lt b

theorem neg1074_le_expo (b : ℕ) : -1074 ≤ expo b := by
  unfold expo
  split_ifs <;> omega

theorem expo_le {b : ℕ} (h : expField b < 2047) : expo b ≤ 971 := by
  unfold expo
  split_ifs <;> omega

theorem magnitude_pos {b : ℕ} (hm : 0 < mant b) : 0 < magnitude b :=
  mul_pos (by exact_mod_cast hm) (zpow_pos (by norm_num) _)

theorem magnitude_lt_two_zpow (b : ℕ) : magnitude b < (2 : ℚ) ^ (expo b + 53) := by
  unfold magnitude
  have hm : (mant b : ℚ) < 2 ^ 53 := by exact_mod_cast mant_lt b
  have hu : (0 : ℚ) < 2 ^ expo b := zpow_pos (by norm_num) _
  rw [zpow_add₀ (by norm_num)]
  norm_num
  nlinarith

theorem magnitude_lt_two_zpow_of_expField_eq_zero {b : ℕ} (h : expField b = 0) :
    magnitude b < (2 : ℚ) ^ (expo b + 52) := by
  unfold magnitude
  have hm : (mant b : ℚ) < 2 ^ 52 := by exact_mod_cast mant_lt_of_expField_eq_zero h
  have hu : (0 : ℚ) < 2 ^ expo b := zpow_pos (by norm_num) _
  rw [zpow_add₀ (by norm_num)]
  norm_num
  nlinarith

theorem two_zpow_le_magnitude {b : ℕ} (h : expField b ≠ 0) :
    (2 : ℚ) ^ (expo b + 52) ≤ magnitude b := by
  unfold magnitude
  have hm : (2 : ℚ) ^ 52 ≤ mant b := by exact_mod_cast two_pow_le_mant h
  have hu : (0 : ℚ) < 2 ^ expo b := zpow_pos (by norm_num) _
  rw [zpow_add₀ (by norm_num)]
  norm_num
  nlinarith

/-- Every finite double is below 2^1024. -/
theorem magnitude_lt_two_pow_1024 {b : ℕ} (hE : expField b < 2047) :
    magnitude b < 2 ^ 1024 := by
  refine (magnitude_lt_two_zpow b).trans_le ?_
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ (by norm_num) (by have := expo_le hE; push_cast; omega)

/-- The spacing of doubles at a positive double is 2^(expo b). -/
theorem quantumExp_magnitude {b : ℕ} (hm : 0 < mant b) : quantumExp (magnitude b) = expo b := by
  refine le_antisymm
    (quantumExp_le_of_lt (magnitude_pos hm) (neg1074_le_expo b) (magnitude_lt_two_zpow b)) ?_
  by_cases hE : expField b = 0
  · have : expo b = -1074 := by unfold expo; rw [ite_eq_left hE]
    rw [this]
    exact neg1074_le_quantumExp _
  · exact le_quantumExp_of_le (two_zpow_le_magnitude hE)

theorem rnd64Val_magnitude {b : ℕ} (hm : 0 < mant b) : rnd64Val (magnitude b) = magnitude b := by
  unfold rnd64Val
  rw [quantumExp_magnitude hm]
  unfold magnitude
  rw [mul_div_cancel_right₀ _ (zpow_ne_zero _ (by norm_num))]
  have := roundHalfEven_intCast (mant b)
  rw [Int.cast_natCast] at this
  rw [this, Int.cast_natCast]

/-- Every positive finite double reads back as itself. -/
theorem rnd64_magnitude {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) :
    rnd64 (magnitude b) = some (magnitude b) :=
  rnd64_eq_some_iff_val.2 ⟨rnd64Val_magnitude hm, magnitude_lt_two_pow_1024 hE⟩

/-- In a binade of spacing 2^q, the rounding is roundHalfEven, read as inequalities on y. -/
theorem rnd64Val_eq_iff_of_quantumExp {y : ℚ} {q : ℤ} (hq : quantumExp y = q) (n : ℤ) :
    rnd64Val y = n * 2 ^ q ↔
      if n % 2 = 0 then ((n : ℚ) - 1 / 2) * 2 ^ q ≤ y ∧ y ≤ ((n : ℚ) + 1 / 2) * 2 ^ q
      else ((n : ℚ) - 1 / 2) * 2 ^ q < y ∧ y < ((n : ℚ) + 1 / 2) * 2 ^ q := by
  have hu : (0 : ℚ) < 2 ^ q := zpow_pos (by norm_num) q
  have : rnd64Val y = n * 2 ^ q ↔ roundHalfEven (y / 2 ^ q) = n := by
    unfold rnd64Val
    rw [hq]
    constructor
    · intro h
      exact_mod_cast mul_right_cancel₀ hu.ne' h
    · intro h
      rw [h]
  rw [this, roundHalfEven_eq_iff]
  simp only [le_div_iff₀ hu, div_le_iff₀ hu, lt_div_iff₀ hu, div_lt_iff₀ hu]

/-! ## 5. The round trip interval -/

theorem isSkewed_iff (b : ℕ) : isSkewed b = true ↔ fracField b = 0 ∧ 2 ≤ expField b := by
  simp [isSkewed]

theorem mant_of_isSkewed {b : ℕ} (h : isSkewed b = true) : mant b = 2 ^ 52 := by
  rw [isSkewed_iff] at h
  unfold mant
  rw [ite_eq_right (by omega)]
  omega

theorem expo_of_isSkewed {b : ℕ} (h : isSkewed b = true) : -1073 ≤ expo b := by
  rw [isSkewed_iff] at h
  unfold expo
  rw [ite_eq_right (by omega)]
  omega

theorem lowerMid_of_isSkewed {b : ℕ} (h : isSkewed b = true) :
    lowerMid b = ((2 : ℚ) ^ 52 - 1 / 4) * 2 ^ expo b := by
  unfold lowerMid
  rw [ite_eq_left h, mant_of_isSkewed h]
  push_cast
  ring

theorem lowerMid_of_not_isSkewed {b : ℕ} (h : ¬ isSkewed b = true) :
    lowerMid b = ((mant b : ℚ) - 1 / 2) * 2 ^ expo b := by
  unfold lowerMid
  rw [ite_eq_right h]

theorem lowerMid_pos {b : ℕ} (hm : 0 < mant b) : 0 < lowerMid b := by
  have hm' : (1 : ℚ) ≤ mant b := by exact_mod_cast hm
  have hu : (0 : ℚ) < 2 ^ expo b := zpow_pos (by norm_num) _
  unfold lowerMid
  split_ifs <;> apply mul_pos _ hu <;> linarith

theorem lowerMid_lt_magnitude (b : ℕ) : lowerMid b < magnitude b := by
  have hu : (0 : ℚ) < 2 ^ expo b := zpow_pos (by norm_num) _
  unfold lowerMid magnitude
  split_ifs <;> nlinarith

theorem magnitude_lt_upperMid (b : ℕ) : magnitude b < upperMid b := by
  have hu : (0 : ℚ) < 2 ^ expo b := zpow_pos (by norm_num) _
  unfold upperMid magnitude
  nlinarith

/-- The round trip interval is at most 2^(expo b) wide. -/
theorem upperMid_sub_lowerMid_le (b : ℕ) : upperMid b - lowerMid b ≤ 2 ^ expo b := by
  have hu : (0 : ℚ) < 2 ^ expo b := zpow_pos (by norm_num) _
  unfold lowerMid upperMid
  split_ifs <;> nlinarith

theorem InRoundTrip.bounds {b : ℕ} {y : ℚ} (h : InRoundTrip b y) :
    lowerMid b ≤ y ∧ y ≤ upperMid b := by
  unfold InRoundTrip at h
  split_ifs at h
  · exact h
  · exact ⟨h.1.le, h.2.le⟩

/-- The heart of `rnd64_eq_some_iff`, with an unbounded exponent: y rounds to the positive
double b exactly when y lies in b's round trip interval. -/
theorem rnd64Val_eq_magnitude_iff {b : ℕ} (hm : 0 < mant b) (y : ℚ) :
    rnd64Val y = magnitude b ↔ InRoundTrip b y := by
  have hu : (0 : ℚ) < 2 ^ expo b := zpow_pos (by norm_num) _
  have hm53 : (mant b : ℚ) + 1 ≤ 2 ^ 53 := by
    have : mant b + 1 ≤ 2 ^ 53 := mant_lt b
    exact_mod_cast this
  have hv : magnitude b = (mant b : ℚ) * 2 ^ expo b := rfl
  have hup : upperMid b = ((mant b : ℚ) + 1 / 2) * 2 ^ expo b := rfl
  have he := neg1074_le_expo b
  have h53 : (2 : ℚ) ^ (expo b + 53) = 2 ^ 53 * 2 ^ expo b := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have h52 : (2 : ℚ) ^ (expo b + 52) = 2 ^ 52 * 2 ^ expo b := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have h51 : (2 : ℚ) ^ (expo b + 51) = 2 ^ 51 * 2 ^ expo b := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  -- y ≤ 0: neither holds.
  rcases le_or_gt y 0 with hy0 | hy0
  · have := rnd64Val_nonpos hy0
    have := magnitude_pos hm
    have := lowerMid_pos hm
    constructor
    · intro h
      linarith
    · intro h
      have := h.bounds.1
      linarith
  -- y ≥ 2^(e + 53): y is above b's binade, and so is its rounding.
  rcases le_or_gt ((2 : ℚ) ^ (expo b + 53)) y with hbig | hsmall
  · have hq : expo b + 1 ≤ quantumExp y :=
      le_quantumExp_of_le (by rwa [show expo b + 1 + 52 = expo b + 53 by ring])
    have h1 := two_zpow_le_rnd64Val hy0 (by omega)
    have h2 : (2 : ℚ) ^ (expo b + 53) ≤ 2 ^ (quantumExp y + 52) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    constructor
    · intro h
      rw [h, hv] at h1
      rw [h53] at h2
      nlinarith
    · intro h
      exfalso
      have := h.bounds.2
      rw [hup] at this
      rw [h53] at hbig
      nlinarith
  have hq_le : quantumExp y ≤ expo b := quantumExp_le_of_lt hy0 he hsmall
  rcases hq_le.lt_or_eq with hlt | heq
  · -- The spacing at y is finer than at b, so b is normal with exponent field ≥ 2.
    have hE : 2 ≤ expField b := by
      have := neg1074_le_quantumExp y
      unfold expo at hlt
      split_ifs at hlt <;> omega
    have hy53 := lt_two_zpow_quantumExp y
    have hval := rnd64Val_le_two_zpow y
    by_cases hs : isSkewed b = true
    · have hm52 := mant_of_isSkewed hs
      have hlo := lowerMid_of_isSkewed hs
      rcases (show quantumExp y < expo b - 1 ∨ quantumExp y = expo b - 1 by omega)
        with hlt' | heq'
      · -- Two binades below: y and its rounding are below 2^(e + 51).
        have hle : (2 : ℚ) ^ (quantumExp y + 53) ≤ 2 ^ (expo b + 51) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [h51] at hle
        constructor
        · intro h
          rw [h, hv, hm52] at hval
          push_cast at hval
          nlinarith
        · intro h
          exfalso
          have := h.bounds.1
          rw [hlo] at this
          nlinarith
      · -- The binade just below, at spacing 2^(e − 1): the skewed lower half.
        have hu2 : (2 : ℚ) ^ expo b = 2 ^ (expo b - 1) * 2 := by
          rw [← zpow_add_one₀ (by norm_num), sub_add_cancel]
        have hv' : magnitude b = ((2 ^ 53 : ℤ) : ℚ) * 2 ^ (expo b - 1) := by
          rw [hv, hm52, hu2]
          push_cast
          ring
        have hpar : mant b % 2 = 0 := by rw [hm52]; norm_num
        rw [hv', rnd64Val_eq_iff_of_quantumExp heq', ite_eq_left (by norm_num), InRoundTrip,
          ite_eq_left hpar, hlo, hup, hm52, hu2]
        rw [heq', show expo b - 1 + 53 = expo b + 52 by ring, h52, hu2] at hy53
        have hu' : (0 : ℚ) < 2 ^ (expo b - 1) := zpow_pos (by norm_num) _
        push_cast
        constructor
        · rintro ⟨h1, -⟩
          constructor <;> nlinarith
        · rintro ⟨h1, -⟩
          constructor <;> nlinarith
    · -- Not skewed, with exponent field ≥ 2: the fraction field is nonzero.
      have hm1 : (2 : ℚ) ^ 52 + 1 ≤ mant b := by
        have hf : fracField b ≠ 0 := fun hf => hs ((isSkewed_iff b).2 ⟨hf, hE⟩)
        have : 2 ^ 52 + 1 ≤ mant b := by
          unfold mant
          rw [ite_eq_right (by omega)]
          omega
        exact_mod_cast this
      have hlo := lowerMid_of_not_isSkewed hs
      have hle : (2 : ℚ) ^ (quantumExp y + 53) ≤ 2 ^ (expo b + 52) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [h52] at hle
      constructor
      · intro h
        rw [h, hv] at hval
        nlinarith
      · intro h
        exfalso
        have := h.bounds.1
        rw [hlo] at this
        nlinarith
  · -- Same spacing as b: plain roundHalfEven at b's significand.
    have hv' : magnitude b = (((mant b : ℤ)) : ℚ) * 2 ^ expo b := by rw [hv, Int.cast_natCast]
    have hpar : ((mant b : ℤ) % 2 = 0) ↔ (mant b % 2 = 0) := by omega
    rw [hv', rnd64Val_eq_iff_of_quantumExp heq, InRoundTrip]
    simp only [Int.cast_natCast]
    by_cases hs : isSkewed b = true
    · have hm52 := mant_of_isSkewed hs
      have hlo := lowerMid_of_isSkewed hs
      have hy52 : (2 : ℚ) ^ (expo b + 52) ≤ y := by
        have := two_zpow_le_of_quantumExp hy0 (by have := expo_of_isSkewed hs; omega)
        rwa [heq] at this
      have hp : mant b % 2 = 0 := by rw [hm52]; norm_num
      rw [ite_eq_left (hpar.2 hp), ite_eq_left hp, hlo, hup, hm52]
      rw [h52] at hy52
      push_cast
      constructor
      · rintro ⟨-, h2⟩
        constructor <;> nlinarith
      · rintro ⟨-, h2⟩
        constructor <;> nlinarith
    · rw [lowerMid_of_not_isSkewed hs, hup]
      by_cases hp : mant b % 2 = 0
      · rw [ite_eq_left (hpar.2 hp), ite_eq_left hp]
      · rw [ite_eq_right (fun h => hp (hpar.1 h)), ite_eq_right hp]

/-- **The round trip interval.** For a positive finite double b, y reads back as b exactly
when y lies between b's two midpoints, on them only when b's significand is even. This
covers subnormals, the smallest normal 2^−1022 (not skewed), the skewed powers of two and
DBL_MAX, whose upper midpoint 2^1024 − 2^970 reads back as infinity. -/
theorem rnd64_eq_some_iff {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) (y : ℚ) :
    rnd64 y = some (magnitude b) ↔ InRoundTrip b y := by
  rw [rnd64_eq_some_iff_val, ← rnd64Val_eq_magnitude_iff hm]
  exact and_iff_left (magnitude_lt_two_pow_1024 hE)

theorem inRoundTrip_magnitude {b : ℕ} (hm : 0 < mant b) : InRoundTrip b (magnitude b) :=
  (rnd64Val_eq_magnitude_iff hm _).1 (rnd64Val_magnitude hm)

/-! ## 6. Neighbouring patterns: order, injectivity and midpoints -/

theorem expField_of_lt {b : ℕ} (h : b < 2 ^ 63) : expField b = b / 2 ^ 52 := by
  unfold expField
  omega

/-- On the nonnegative finite patterns, magnitude is strictly increasing in the pattern. -/
theorem magnitude_strictMono {b₁ b₂ : ℕ} (h : b₁ < b₂) (hb₂ : b₂ < 2 ^ 63)
    (hE₂ : expField b₂ < 2047) : magnitude b₁ < magnitude b₂ := by
  have hE1 : expField b₁ = b₁ / 2 ^ 52 := expField_of_lt (h.trans hb₂)
  have hE2 : expField b₂ = b₂ / 2 ^ 52 := expField_of_lt hb₂
  have hf1 : fracField b₁ = b₁ % 2 ^ 52 := rfl
  have hf2 : fracField b₂ = b₂ % 2 ^ 52 := rfl
  rcases (show (expField b₁ = expField b₂ ∧ fracField b₁ < fracField b₂) ∨
      expField b₁ < expField b₂ by omega) with ⟨he, hf⟩ | hlt
  · have hexpo : expo b₁ = expo b₂ := by unfold expo; rw [he]
    have hmant : mant b₁ < mant b₂ := by
      unfold mant
      rw [he]
      split_ifs <;> omega
    unfold magnitude
    rw [hexpo]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hmant) (zpow_pos (by norm_num) _)
  · have hne : expField b₂ ≠ 0 := by omega
    have hx2 : expo b₂ = (expField b₂ : ℤ) - 1075 := by unfold expo; rw [ite_eq_right hne]
    refine lt_of_lt_of_le ?_ (two_zpow_le_magnitude hne)
    by_cases h0 : expField b₁ = 0
    · refine (magnitude_lt_two_zpow_of_expField_eq_zero h0).trans_le
        (zpow_le_zpow_right₀ (by norm_num) ?_)
      have : expo b₁ = -1074 := by unfold expo; rw [ite_eq_left h0]
      omega
    · refine (magnitude_lt_two_zpow b₁).trans_le (zpow_le_zpow_right₀ (by norm_num) ?_)
      have : expo b₁ = (expField b₁ : ℤ) - 1075 := by unfold expo; rw [ite_eq_right h0]
      omega

theorem magnitude_injective {b₁ b₂ : ℕ} (hb₁ : b₁ < 2 ^ 63) (hE₁ : expField b₁ < 2047)
    (hb₂ : b₂ < 2 ^ 63) (hE₂ : expField b₂ < 2047) (h : magnitude b₁ = magnitude b₂) :
    b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
  · exact absurd h (magnitude_strictMono hlt hb₂ hE₂).ne
  · exact heq
  · exact absurd h (magnitude_strictMono hgt hb₁ hE₁).ne'

/-- The pattern after a finite nonnegative pattern b: one more unit in the same binade, or,
at the top of a normal binade, the first pattern of the next one. -/
theorem mant_expo_succ {b : ℕ} (hb : b < 2 ^ 63) (hE : expField b < 2047) :
    (mant (b + 1) = mant b + 1 ∧ expo (b + 1) = expo b) ∨
      (mant b + 1 = 2 ^ 53 ∧ mant (b + 1) = 2 ^ 52 ∧ expo (b + 1) = expo b + 1) := by
  have hE0 := expField_of_lt hb
  have hE1 := expField_of_lt (show b + 1 < 2 ^ 63 by omega)
  have hf0 : fracField b = b % 2 ^ 52 := rfl
  have hf1 : fracField (b + 1) = (b + 1) % 2 ^ 52 := rfl
  unfold mant expo
  split_ifs <;> omega

/-- The pattern before a positive finite pattern b: one unit less in the same binade, or, at
the bottom of a binade above the smallest normal (the skewed case), the last pattern of the
binade below. -/
theorem mant_expo_pred {b : ℕ} (hb : b < 2 ^ 63) (hb0 : 0 < b) :
    (isSkewed b = false ∧ mant (b - 1) + 1 = mant b ∧ expo (b - 1) = expo b) ∨
      (isSkewed b = true ∧ mant (b - 1) + 1 = 2 ^ 53 ∧ expo (b - 1) + 1 = expo b) := by
  have hE0 := expField_of_lt hb
  have hE1 := expField_of_lt (show b - 1 < 2 ^ 63 by omega)
  have hf0 : fracField b = b % 2 ^ 52 := rfl
  have hf1 : fracField (b - 1) = (b - 1) % 2 ^ 52 := rfl
  cases h : isSkewed b
  · have hs : ¬ (fracField b = 0 ∧ 2 ≤ expField b) := fun h' => by
      rw [← isSkewed_iff, h] at h'
      exact Bool.false_ne_true h'
    refine Or.inl ⟨rfl, ?_⟩
    unfold mant expo
    split_ifs <;> omega
  · have hs := (isSkewed_iff b).1 h
    refine Or.inr ⟨rfl, ?_⟩
    unfold mant expo
    split_ifs <;> omega

/-- upperMid b is the midpoint between b and the pattern after it. Above DBL_MAX that is the
pattern of infinity, whose fields read as 2^52 · 2^972 = 2^1024. -/
theorem upperMid_eq {b : ℕ} (hb : b < 2 ^ 63) (hE : expField b < 2047) :
    upperMid b = (magnitude b + magnitude (b + 1)) / 2 := by
  unfold upperMid magnitude
  rcases mant_expo_succ hb hE with ⟨hm, he⟩ | ⟨hm0, hm, he⟩
  · rw [hm, he]
    push_cast
    ring
  · have : (mant b : ℚ) = 2 ^ 53 - 1 := by
      have : ((mant b + 1 : ℕ) : ℚ) = 2 ^ 53 := by exact_mod_cast hm0
      push_cast at this
      linarith
    rw [hm, he, this, zpow_add_one₀ (by norm_num)]
    push_cast
    ring

/-- lowerMid b is the midpoint between b and the pattern before it; for b = 1 that is 0. -/
theorem lowerMid_eq {b : ℕ} (hb : b < 2 ^ 63) (hb0 : 0 < b) :
    lowerMid b = (magnitude (b - 1) + magnitude b) / 2 := by
  unfold magnitude
  rcases mant_expo_pred hb hb0 with ⟨hs, hm, he⟩ | ⟨hs, hm, he⟩
  · rw [lowerMid_of_not_isSkewed (by simp [hs]), he]
    have : (mant b : ℚ) = mant (b - 1) + 1 := by exact_mod_cast hm.symm
    rw [this]
    ring
  · rw [lowerMid_of_isSkewed hs, mant_of_isSkewed hs, ← he, zpow_add_one₀ (by norm_num)]
    have : (mant (b - 1) : ℚ) = 2 ^ 53 - 1 := by
      have : ((mant (b - 1) + 1 : ℕ) : ℚ) = 2 ^ 53 := by exact_mod_cast hm
      push_cast at this
      linarith
    rw [this]
    push_cast
    ring

/-! ## 7. The shortest decimal is unique -/

theorem ndigits_eq_log {m : ℕ} (hm : m ≠ 0) : ndigits m = Nat.log 10 m + 1 :=
  Nat.length_digits 10 m (by norm_num) hm

/-- A number with n digits lies in [10^(n−1), 10^n). -/
theorem ndigits_bounds {m : ℕ} (hm : m ≠ 0) :
    1 ≤ ndigits m ∧ 10 ^ (ndigits m - 1) ≤ m ∧ m < 10 ^ ndigits m := by
  rw [ndigits_eq_log hm, Nat.add_sub_cancel]
  exact ⟨by omega, Nat.pow_log_le_self 10 hm, Nat.lt_pow_succ_log_self (by norm_num) m⟩

theorem ndigits_eq_of_bounds {m n : ℕ} (h1 : 10 ^ n ≤ m) (h2 : m < 10 ^ (n + 1)) :
    ndigits m = n + 1 := by
  have hm : m ≠ 0 := by have := Nat.one_le_pow n 10 (by norm_num); omega
  rw [ndigits_eq_log hm, Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

/-- d · 10^k determines d and k when d has no trailing zero. -/
theorem eq_of_mul_zpow_eq_of_le {d d' : ℕ} {k k' : ℤ} (hd : d % 10 ≠ 0) (hk : k ≤ k')
    (h : (d : ℚ) * 10 ^ k = d' * 10 ^ k') : d = d' ∧ k = k' := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k' = k + j := ⟨(k' - k).toNat, by omega⟩
  have hsplit : (10 : ℚ) ^ k' = 10 ^ k * 10 ^ j := by
    rw [hj, zpow_add₀ (by norm_num), zpow_natCast]
  rw [hsplit] at h
  have h2 : (d : ℚ) = d' * 10 ^ j := by
    apply mul_right_cancel₀ (zpow_ne_zero k (by norm_num : (10 : ℚ) ≠ 0))
    rw [h]
    ring
  have h3 : d = d' * 10 ^ j := by exact_mod_cast h2
  cases j with
  | zero =>
    simp only [pow_zero, mul_one] at h3
    exact ⟨h3, by omega⟩
  | succ j =>
    exfalso
    apply hd
    rw [h3, pow_succ, ← mul_assoc]
    omega

theorem eq_of_mul_zpow_eq {d d' : ℕ} {k k' : ℤ} (hd : d % 10 ≠ 0) (hd' : d' % 10 ≠ 0)
    (h : (d : ℚ) * 10 ^ k = d' * 10 ^ k') : d = d' ∧ k = k' := by
  rcases le_total k k' with hk | hk
  · exact eq_of_mul_zpow_eq_of_le hd hk h
  · obtain ⟨h1, h2⟩ := eq_of_mul_zpow_eq_of_le hd' hk h.symm
    exact ⟨h1.symm, h2.symm⟩

/-- If a < 10·a' and k < k', then a · 10^k < a' · 10^k'. -/
theorem mul_zpow_lt_of_lt {a a' : ℕ} {k k' : ℤ} (ha : a < 10 * a') (hk : k < k') :
    (a : ℚ) * 10 ^ k < a' * 10 ^ k' := by
  have hu : (0 : ℚ) < 10 ^ k := zpow_pos (by norm_num) _
  have hw : (10 : ℚ) ≤ 10 ^ (k' - k) := by
    have := zpow_le_zpow_right₀ (a := (10 : ℚ)) (by norm_num) (show (1 : ℤ) ≤ k' - k by omega)
    simpa using this
  have hsplit : (10 : ℚ) ^ k' = 10 ^ k * 10 ^ (k' - k) := by
    rw [← zpow_add₀ (by norm_num)]
    congr 1
    ring
  have ha' : (a : ℚ) + 1 ≤ 10 * a' := by exact_mod_cast ha
  have hau : (0 : ℚ) ≤ a' * 10 ^ k := by positivity
  rw [hsplit]
  nlinarith

/-- Two distinct decimals with the same number of digits, both even, equally far from v on
either side, cannot both be shortest: (d + 1) · 10^k lies strictly between them, reads back as
v by convexity, has as many digits, and is closer. -/
theorem IsShortest.not_tie {v : ℚ} {d d' : ℕ} {k k' : ℤ}
    (h : IsShortest v d k) (h' : IsShortest v d' k') (hn : ndigits d' = ndigits d)
    (hdist : |(d : ℚ) * 10 ^ k - v| = |(d' : ℚ) * 10 ^ k' - v|)
    (hlt : (d : ℚ) * 10 ^ k < d' * 10 ^ k') (he : d % 2 = 0) (he' : d' % 2 = 0) : False := by
  have hd0 : d ≠ 0 := fun h0 => h.no_trailing_zero (by simp [h0])
  have hd0' : d' ≠ 0 := fun h0 => h'.no_trailing_zero (by simp [h0])
  obtain ⟨hn1, hd1, hd2⟩ := ndigits_bounds hd0
  obtain ⟨-, hd1', hd2'⟩ := ndigits_bounds hd0'
  rw [hn] at hd1' hd2'
  set n := ndigits d
  -- 10^n = 10 · 10^(n − 1)
  have hpow : 10 ^ n = 10 ^ (n - 1) * 10 := by rw [← pow_succ, Nat.sub_add_cancel hn1]
  -- d is even, so d + 1 < 10^n
  have hc : d + 1 < 10 ^ n := by omega
  have hu : (0 : ℚ) < 10 ^ k := zpow_pos (by norm_num) _
  -- k ≤ k', else d' · 10^k' < d · 10^k
  have hk : k ≤ k' := by
    by_contra hk
    have := mul_zpow_lt_of_lt (a := d') (a' := d) (by omega) (show k' < k by omega)
    linarith
  -- the competitor c = (d + 1) · 10^k
  have hcx' : ((d + 1 : ℕ) : ℚ) * 10 ^ k < d' * 10 ^ k' := by
    rcases hk.lt_or_eq with hk | hk
    · exact mul_zpow_lt_of_lt (by omega) hk
    · rw [← hk] at hlt ⊢
      have : d < d' := by exact_mod_cast lt_of_mul_lt_mul_right hlt hu.le
      have : d + 1 < d' := by omega
      exact mul_lt_mul_of_pos_right (by exact_mod_cast this) hu
  have hxc : (d : ℚ) * 10 ^ k < ((d + 1 : ℕ) : ℚ) * 10 ^ k := by
    push_cast
    linarith
  have hrt : rnd64 (((d + 1 : ℕ) : ℚ) * 10 ^ k) = some v :=
    rnd64_convex (by positivity) hxc.le hcx'.le h.round_trips h'.round_trips
  have hnd : ndigits (d + 1) = n := by
    have := ndigits_eq_of_bounds (m := d + 1) (n := n - 1) (by omega)
      (by rw [Nat.sub_add_cancel hn1]; exact hc)
    omega
  have hcl := h.closest (d + 1) k hrt hnd
  -- v is the midpoint of the two decimals, and c is strictly closer to it than d · 10^k
  rcases abs_eq_abs.1 hdist with e | e
  · linarith
  · have hv : v = ((d : ℚ) * 10 ^ k + d' * 10 ^ k') / 2 := by linarith
    have h1 : |(d : ℚ) * 10 ^ k - v| = ((d' : ℚ) * 10 ^ k' - d * 10 ^ k) / 2 := by
      rw [abs_of_neg (by rw [hv]; linarith), hv]
      ring
    have h2 : |((d + 1 : ℕ) : ℚ) * 10 ^ k - v| < ((d' : ℚ) * 10 ^ k' - d * 10 ^ k) / 2 := by
      rw [abs_lt, hv]
      constructor <;> linarith
    linarith

/-- The shortest decimal that reads back as v, closest, ties to even, is unique. It holds for
every v, since it uses only the convexity of rnd₆₄. -/
theorem isShortest_unique {v : ℚ} {d d' : ℕ} {k k' : ℤ} (h : IsShortest v d k)
    (h' : IsShortest v d' k') : d = d' ∧ k = k' := by
  have hn : ndigits d = ndigits d' :=
    le_antisymm (h.shortest d' k' h'.round_trips) (h'.shortest d k h.round_trips)
  have hdist : |(d : ℚ) * 10 ^ k - v| = |(d' : ℚ) * 10 ^ k' - v| :=
    le_antisymm (h.closest d' k' h'.round_trips hn.symm) (h'.closest d k h.round_trips hn)
  by_cases hx : (d : ℚ) * 10 ^ k = d' * 10 ^ k'
  · exact eq_of_mul_zpow_eq h.no_trailing_zero h'.no_trailing_zero hx
  · have he : d % 2 = 0 := h.tie_even d' k' h'.round_trips hn.symm hdist.symm (Ne.symm hx)
    have he' : d' % 2 = 0 := h'.tie_even d k h.round_trips hn hdist hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact (h.not_tie h' hn.symm hdist hlt he he').elim
    · exact (h'.not_tie h hn hdist.symm hgt he' he).elim

end Uscale
