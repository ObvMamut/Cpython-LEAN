/-
The exact path of modes 2 and 3, and the exact decimal exponent j = ⌊log₁₀ x⌋.

What it proves:
1. `div_round_even num den`, integer division rounded half to even, is
   `roundHalfEven (num / den)` (`div_round_even_eq`).
2. `exact_round m q k`, computed as `div_round_even (exact_num m q k) (exact_den q k)` with
   naturals only, is `roundAt (m · 2^q) k`, the value rounded to a multiple of 10^k, ties to
   even (`exact_round_eq`). This holds for every k, with no bound.
3. The clamp `exact_place q k = max k (min 0 q)`. Below it, m · 2^q / 10^k is already an
   integer, so clamping k changes the integer but not the value it stands for:
   `exact_round m q k' · 10^k' = roundAt (m · 2^q) k · 10^k` (`exact_round_place`). Trailing
   zeros are stripped afterwards, so the output does not change.
4. After the clamp, for a double (m < 2^53, −1074 ≤ q ≤ 971) and k ≤ 400, numerator and
   denominator are below 2^2560 (`exact_num_lt`, `exact_den_lt`; `exact_num_lt_of_le` and
   `exact_den_lt_of_le` for any place in [min 0 q, 400]): the C needs a fixed buffer of 40
   limbs and no heap (docs/ARCHITECTURE.md#the-three-paths). In the router, the exact path
   has k = j + 1 − n with n ≥ 19 and j ≤ 308, so k ≤ 290; mode 3's one-digit check has
   k = j + 1 ≤ 309 (Router23.lean, `exact_calls_fit`).
5. `strip_zeros` removes every trailing zero (`strip_zeros_spec`), and `exact_path a k`,
   clamp, round and strip, returns the decimal roundAt v k · 10^k with no trailing zero
   (`exact_path_correct`).
6. `decimal_exponent b`, computed from Cox's `log10Pow2` (`log10_pow2`, Logs.lean) and one
   integer comparison with a power of ten, is `Int.log 10 (magnitude b)` for every positive
   finite pattern (`decimal_exponent_eq`).

What it relies on: Spec.lean, the roundHalfEven lemmas of Rnd64.lean, `log10_pow2_eq` and
`log_eq_of_bounds` of Logs.lean, and Mathlib. Over ℕ, ℤ and ℚ only.

Where it departs from Cox: Cox has no exact path. FixedWidth stops at 18 digits; modes 2 and
3 need any number of digits, so this is new (docs/ARCHITECTURE.md). The decimal exponent is
Cox's estimate log10Pow2(e + bits(m) − 1), which may be one too small, corrected here by one
comparison instead of being left to an extra digit as in FixedWidth.
-/
import Uscale.Rnd64
import Uscale.Logs

namespace Uscale

/-! ## 1. Integer division, half to even -/

/-- num / den rounded to the nearest integer, ties to even, with naturals only: the quotient,
plus one when twice the remainder is over den, or equal to den with an odd quotient. -/
def div_round_even (num den : ℕ) : ℕ :=
  if 2 * (num % den) < den then num / den
  else if den < 2 * (num % den) then num / den + 1
  else if num / den % 2 = 0 then num / den else num / den + 1

theorem div_round_even_eq (num den : ℕ) (hd : 0 < den) :
    (div_round_even num den : ℤ) = roundHalfEven ((num : ℚ) / den) := by
  have hfl : ⌊(num : ℚ) / den⌋ = ((num / den : ℕ) : ℤ) := by
    have := Rat.floor_intCast_div_natCast (num : ℤ) den
    push_cast at this
    rw [this]; omega
  have hfr : (num : ℚ) / den - ⌊(num : ℚ) / den⌋ = ((num % den : ℕ) : ℚ) / den := by
    rw [Int.self_sub_floor, Int.fract_div_natCast_eq_div_natCast_mod]
  have hd' : (0 : ℚ) < den := by exact_mod_cast hd
  have key1 : ((num % den : ℕ) : ℚ) / den < 1 / 2 ↔ 2 * (num % den) < den := by
    rw [div_lt_iff₀ hd']
    constructor
    · intro h; have : ((2 * (num % den) : ℕ) : ℚ) < den := by push_cast; linarith
      exact_mod_cast this
    · intro h; have : ((2 * (num % den) : ℕ) : ℚ) < den := by exact_mod_cast h
      push_cast at this; linarith
  have key2 : 1 / 2 < ((num % den : ℕ) : ℚ) / den ↔ den < 2 * (num % den) := by
    rw [lt_div_iff₀ hd']
    constructor
    · intro h; have : (den : ℚ) < ((2 * (num % den) : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · intro h; have : (den : ℚ) < ((2 * (num % den) : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at this; linarith
  unfold roundHalfEven div_round_even
  rw [hfr, hfl]
  by_cases h1 : 2 * (num % den) < den
  · simp only [h1, key1.mpr h1, ↓reduceIte]
  · have h1' : ¬ ((num % den : ℕ) : ℚ) / den < 1 / 2 := fun h => h1 (key1.mp h)
    simp only [h1, h1', ↓reduceIte]
    by_cases h2 : den < 2 * (num % den)
    · simp only [h2, key2.mpr h2, ↓reduceIte]; push_cast; ring
    · have h2' : ¬ 1 / 2 < ((num % den : ℕ) : ℚ) / den := fun h => h2 (key2.mp h)
      simp only [h2, h2', ↓reduceIte]
      by_cases h3 : num / den % 2 = 0
      · have h3' : ((num / den : ℕ) : ℤ) % 2 = 0 := by omega
        simp only [h3, h3', ↓reduceIte]
      · have h3' : ¬ ((num / den : ℕ) : ℤ) % 2 = 0 := by omega
        simp only [h3, h3', ↓reduceIte]; push_cast; ring

/-! ## 2. The exact path -/

/-- c^x as a quotient of natural powers: c^(max x 0) / c^(max (−x) 0). -/
theorem zpow_eq_pow_toNat_div (c : ℚ) (hc : c ≠ 0) (x : ℤ) :
    c ^ x = c ^ x.toNat / c ^ (-x).toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hc, Int.toNat_sub_toNat_neg]

/-- The numerator of m · 2^q / 10^k = m · 2^(q−k) · 5^(−k), as a natural number. -/
def exact_num (m : ℕ) (q k : ℤ) : ℕ := m * 2 ^ (q - k).toNat * 5 ^ (-k).toNat

/-- The denominator of m · 2^q / 10^k = m · 2^(q−k) · 5^(−k), as a natural number. -/
def exact_den (q k : ℤ) : ℕ := 2 ^ (k - q).toNat * 5 ^ k.toNat

/-- m · 2^q rounded to a multiple of 10^k, ties to even, in units of 10^k. -/
def exact_round (m : ℕ) (q k : ℤ) : ℕ := div_round_even (exact_num m q k) (exact_den q k)

theorem exact_den_pos (q k : ℤ) : 0 < exact_den q k := by
  unfold exact_den; positivity

theorem exact_num_div_den (m : ℕ) (q k : ℤ) :
    (exact_num m q k : ℚ) / exact_den q k = (m : ℚ) * 2 ^ q / 10 ^ k := by
  have h2 := zpow_eq_pow_toNat_div 2 (by norm_num) (q - k)
  have h5 := zpow_eq_pow_toNat_div 5 (by norm_num) (-k)
  rw [neg_sub] at h2
  rw [neg_neg] at h5
  have e : (m : ℚ) * 2 ^ q / 10 ^ k = m * ((2 : ℚ) ^ (q - k) * (5 : ℚ) ^ (-k)) := by
    rw [zpow_sub₀ (by norm_num), zpow_neg, show (10 : ℚ) = 2 * 5 by norm_num, mul_zpow]
    field_simp
  rw [e, h2, h5]
  unfold exact_num exact_den
  push_cast
  field_simp

/-- **The exact path is correct**, for every k. -/
theorem exact_round_eq (m : ℕ) (q k : ℤ) :
    (exact_round m q k : ℤ) = roundAt ((m : ℚ) * 2 ^ q) k := by
  unfold exact_round roundAt
  rw [div_round_even_eq _ _ (exact_den_pos q k), exact_num_div_den]

/-! ## 3. The clamp -/

/-- The clamped place: below min 0 q, m · 2^q / 10^k is an integer, so rounding there only
appends zeros. -/
def exact_place (q k : ℤ) : ℤ := max k (min 0 q)

/-- At or below min 0 q, m · 2^q / 10^k is the integer exact_num m q k. -/
theorem exact_den_eq_one {q k : ℤ} (h : k ≤ min 0 q) : exact_den q k = 1 := by
  unfold exact_den
  rw [Int.toNat_of_nonpos (by omega), Int.toNat_of_nonpos (by omega)]
  simp

theorem roundAt_eq_of_le {m : ℕ} {q k : ℤ} (h : k ≤ min 0 q) :
    (roundAt ((m : ℚ) * 2 ^ q) k : ℚ) * 10 ^ k = m * 2 ^ q := by
  have e := exact_num_div_den m q k
  rw [exact_den_eq_one h, Nat.cast_one, div_one] at e
  have hi := roundHalfEven_intCast (exact_num m q k : ℤ)
  push_cast at hi
  unfold roundAt
  rw [← e, hi]
  push_cast
  rw [e]
  field_simp

/-- **Clamping changes nothing**: rounding at the clamped place stands for the same decimal. -/
theorem exact_round_place (m : ℕ) (q k : ℤ) :
    (exact_round m q (exact_place q k) : ℚ) * 10 ^ exact_place q k =
      roundAt ((m : ℚ) * 2 ^ q) k * 10 ^ k := by
  have hr : ((exact_round m q (exact_place q k) : ℤ) : ℚ) =
      roundAt ((m : ℚ) * 2 ^ q) (exact_place q k) := by rw [exact_round_eq]
  push_cast at hr
  rw [hr]
  unfold exact_place
  by_cases hk : min 0 q ≤ k
  · rw [max_eq_left hk]
  · rw [max_eq_right (by omega), roundAt_eq_of_le le_rfl, roundAt_eq_of_le (by omega)]

/-! ## 4. The size bound -/

/-- At any place k ≥ min 0 q (where the clamp leaves k), the numerator is below 2^2560: at
most m · 2^971 when q ≥ 0, and m · 5^1074 < 2^2547 when q < 0. -/
theorem exact_num_lt_of_le {m : ℕ} {q k : ℤ} (hm : m < 2 ^ 53) (hq1 : -1074 ≤ q)
    (hq2 : q ≤ 971) (hk : min 0 q ≤ k) : exact_num m q k < 2 ^ 2560 := by
  unfold exact_num
  rcases le_or_gt 0 q with hq | hq
  · -- q ≥ 0: k ≥ 0, so no power of 5, and at most 2^971.
    have ha : (q - k).toNat ≤ 971 := by omega
    have hb : (-k).toNat = 0 := by omega
    rw [hb, pow_zero, mul_one]
    calc m * 2 ^ (q - k).toNat
        ≤ m * 2 ^ 971 := by gcongr
      _ < 2 ^ 53 * 2 ^ 971 := by gcongr
      _ < 2 ^ 2560 := by decide +kernel
  · -- q < 0: k ≥ q, so no power of 2, and at most 5^1074.
    have ha : (q - k).toNat = 0 := by omega
    have hb : (-k).toNat ≤ 1074 := by omega
    rw [ha, pow_zero, mul_one]
    calc m * 5 ^ (-k).toNat
        ≤ m * 5 ^ 1074 := by gcongr
      _ < 2 ^ 53 * 5 ^ 1074 := by gcongr
      _ < 2 ^ 2547 := by decide +kernel
      _ < 2 ^ 2560 := by decide +kernel

/-- At any place k ≤ 400, the denominator is below 2^2560: at most 2^1474 · 5^400. -/
theorem exact_den_lt_of_le {q k : ℤ} (hq1 : -1074 ≤ q) (hk : k ≤ 400) :
    exact_den q k < 2 ^ 2560 := by
  unfold exact_den
  have ha : (k - q).toNat ≤ 1474 := by omega
  have hb : k.toNat ≤ 400 := by omega
  calc 2 ^ (k - q).toNat * 5 ^ k.toNat
      ≤ 2 ^ 1474 * 5 ^ 400 := by gcongr
    _ < 2 ^ 2560 := by decide +kernel

/-- **The size bound**: after the clamp, the numerator is below 2^2560 for every k. -/
theorem exact_num_lt {m : ℕ} {q k : ℤ} (hm : m < 2 ^ 53) (hq1 : -1074 ≤ q) (hq2 : q ≤ 971) :
    exact_num m q (exact_place q k) < 2 ^ 2560 :=
  exact_num_lt_of_le hm hq1 hq2 (le_max_right _ _)

/-- **The size bound**: after the clamp, the denominator is below 2^2560 for k ≤ 400. -/
theorem exact_den_lt {q k : ℤ} (hq1 : -1074 ≤ q) (hk : k ≤ 400) :
    exact_den q (exact_place q k) < 2 ^ 2560 :=
  exact_den_lt_of_le hq1 (by unfold exact_place; omega)

/-! ## 5. Stripping the zeros, and the exact path -/

/-- d · 10^k with every trailing zero of d removed. The C strips the '0' characters at the end
of the digit string, which is the same thing. -/
def strip_zeros (d : ℕ) (k : ℤ) : ℕ × ℤ :=
  if 0 < d ∧ d % 10 = 0 then strip_zeros (d / 10) (k + 1) else (d, k)
termination_by d
decreasing_by omega

theorem strip_zeros_spec (d : ℕ) (k : ℤ) (hd : 0 < d) :
    (strip_zeros d k).1 % 10 ≠ 0 ∧
      ((strip_zeros d k).1 : ℚ) * 10 ^ (strip_zeros d k).2 = d * 10 ^ k := by
  induction d using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    rw [strip_zeros]
    by_cases h : 0 < d ∧ d % 10 = 0
    · rw [ite_eq_left h]
      have h10 : d = 10 * (d / 10) := by omega
      obtain ⟨h1, h2⟩ := ih (d / 10) (by omega) (k + 1) (by omega)
      refine ⟨h1, ?_⟩
      rw [h2, zpow_add_one₀ (by norm_num)]
      conv_rhs => rw [h10]
      push_cast; ring
    · rw [ite_eq_right h]
      exact ⟨by omega, rfl⟩

/-- The exact path for the positive pattern a at place k: clamp the place, round with
integers, strip the zeros. -/
def exact_path (a : ℕ) (k : ℤ) : ℕ × ℤ :=
  strip_zeros (exact_round (mant a) (expo a) (exact_place (expo a) k)) (exact_place (expo a) k)

/-- **The exact path is correct**: when v = magnitude a rounds to a nonzero multiple of 10^k,
it returns that decimal, with no trailing zero. -/
theorem exact_path_correct (a : ℕ) (k : ℤ) (h : 0 < roundAt (magnitude a) k) :
    (exact_path a k).1 % 10 ≠ 0 ∧
      ((exact_path a k).1 : ℚ) * 10 ^ (exact_path a k).2 =
        roundAt (magnitude a) k * 10 ^ k := by
  have hv := exact_round_place (mant a) (expo a) k
  rw [show (mant a : ℚ) * 2 ^ expo a = magnitude a from rfl] at hv
  have hpos : 0 < exact_round (mant a) (expo a) (exact_place (expo a) k) := by
    rcases Nat.eq_zero_or_pos (exact_round (mant a) (expo a) (exact_place (expo a) k)) with
      h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero, zero_mul] at hv
      have : (0 : ℚ) < roundAt (magnitude a) k * 10 ^ k :=
        mul_pos (by exact_mod_cast h) (zpow_pos (by norm_num) _)
      linarith
    · exact h0
  obtain ⟨h1, h2⟩ := strip_zeros_spec _ (exact_place (expo a) k) hpos
  exact ⟨h1, by unfold exact_path; rw [h2, hv]⟩

/-! ## 6. The decimal exponent -/

/-- 10^c ≤ m · 2^q, as one comparison of naturals. -/
def pow10_le (m : ℕ) (q c : ℤ) : Bool :=
  10 ^ c.toNat * 2 ^ (-q).toNat ≤ m * 2 ^ q.toNat * 10 ^ (-c).toNat

theorem pow10_le_iff (m : ℕ) (q c : ℤ) :
    pow10_le m q c = true ↔ (10 : ℚ) ^ c ≤ m * 2 ^ q := by
  have h10 := zpow_eq_pow_toNat_div 10 (by norm_num) c
  have h2 := zpow_eq_pow_toNat_div 2 (by norm_num) q
  rw [h10, h2]
  unfold pow10_le
  rw [decide_eq_true_iff]
  have a : (0 : ℚ) < 10 ^ (-c).toNat := by positivity
  have b : (0 : ℚ) < 2 ^ (-q).toNat := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ a b]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- ⌊log₁₀ x⌋ for a positive finite pattern: Cox's estimate log10Pow2(e + bits(m) − 1),
which is j or j − 1, then one comparison with 10^(estimate + 1). -/
def decimal_exponent (b : ℕ) : ℤ :=
  let t : ℤ := expo b + Nat.log 2 (mant b)
  if pow10_le (mant b) (expo b) (log10_pow2 t + 1) then log10_pow2 t + 1 else log10_pow2 t

/-- **The decimal exponent is exact**: j = ⌊log₁₀ x⌋ for every positive finite double. -/
theorem decimal_exponent_eq {b : ℕ} (hE : expField b < 2047) (hm : 0 < mant b) :
    decimal_exponent b = Int.log 10 (magnitude b) := by
  have hm0 : mant b ≠ 0 := by omega
  set t : ℤ := expo b + Nat.log 2 (mant b) with ht
  have hlog : Nat.log 2 (mant b) < 53 := by
    have := Nat.log_lt_of_lt_pow' (b := 2) (by omega) (mant_lt b)
    omega
  have hq1 := neg1074_le_expo b
  have hq2 := expo_le hE
  have hL : log10_pow2 t = Int.log 10 ((2 : ℚ) ^ t) := log10_pow2_eq (by omega) (by omega)
  -- 2^t ≤ v < 2^(t+1)
  have hlo : (2 : ℚ) ^ t ≤ magnitude b := by
    unfold magnitude
    rw [ht, add_comm, zpow_add₀ (by norm_num), zpow_natCast]
    have : ((2 ^ Nat.log 2 (mant b) : ℕ) : ℚ) ≤ mant b := by
      exact_mod_cast Nat.pow_log_le_self 2 hm0
    push_cast at this
    exact mul_le_mul_of_nonneg_right this (zpow_pos (by norm_num) _).le
  have hhi : magnitude b < 2 * (2 : ℚ) ^ t := by
    unfold magnitude
    rw [ht, add_comm, zpow_add₀ (by norm_num), zpow_natCast, ← mul_assoc, ← pow_succ']
    have : (mant b : ℚ) < ((2 ^ (Nat.log 2 (mant b) + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) (mant b)
    push_cast at this
    exact mul_lt_mul_of_pos_right this (zpow_pos (by norm_num) _)
  have hv := magnitude_pos hm
  have h2t : (0 : ℚ) < 2 ^ t := zpow_pos (by norm_num) _
  set L := log10_pow2 t
  have hL1 : (10 : ℚ) ^ L ≤ 2 ^ t := by
    rw [hL]; exact_mod_cast Int.zpow_log_le_self (b := 10) (by norm_num) h2t
  have hL2 : (2 : ℚ) ^ t < 10 ^ (L + 1) := by
    rw [hL]; exact_mod_cast Int.lt_zpow_succ_log_self (b := 10) (by norm_num) ((2 : ℚ) ^ t)
  have h10 : (0 : ℚ) < 10 ^ (L + 1) := zpow_pos (by norm_num) _
  have hup : magnitude b < (10 : ℚ) ^ (L + 1 + 1) := by
    rw [zpow_add_one₀ (by norm_num)]; linarith
  unfold decimal_exponent
  simp only
  rw [← ht]
  split_ifs with hc
  · rw [pow10_le_iff] at hc
    change (10 : ℚ) ^ (L + 1) ≤ magnitude b at hc
    exact (log_eq_of_bounds (b := 10) (by norm_num) (by exact_mod_cast hc)
      (by exact_mod_cast hup)).symm
  · rw [pow10_le_iff] at hc
    change ¬ (10 : ℚ) ^ (L + 1) ≤ magnitude b at hc
    exact (log_eq_of_bounds (b := 10) (by norm_num) (by exact_mod_cast hL1.trans hlo)
      (by exact_mod_cast (lt_of_not_ge hc))).symm

end Uscale
