/-
Cox's Short at the exact level, and its correctness (docs/PROOF.md, `short_correct` row).

Source: Russ Cox, "Floating-Point Printing and Parsing Can Be Simple And Fast", section
"Shortest-Width Printing" (fpfmt/fpfmt.go:198–232). Cox argues Short's correctness in prose
only; this proof is new.

`short_q m e` is Cox's Short on the unpacked double m · 2^e, with one change: uscale is
replaced by its exact value `uscaleQ` (Unrounded.lean). Tying the word-level uscale
(Fast.lean) to uscaleQ on Short's three inputs is not done here. log10Pow2 and skewed
are their twins `log10_pow2` and `skewed` (Logs.lean, proven equal to Int.log 10 of 2^x and of
¾ · 2^x on the needed range). The result (d, k) means d · 10^k, so k is Go's returned p.

What this file proves:
* `short_q_correct`: for a positive finite double b (expField b < 2047, mant b > 0) and (m, e)
  as unpack64 returns them, `IsShortest (magnitude b) (short_q m e).1 (short_q m e).2`;
* `short_q_correct_of_iff`: the same with rnd₆₄'s round trip interval taken as a hypothesis
  `hI`, so the decision logic does not depend on `rnd64_eq_some_iff`;
* `short_q_unpack_correct`: `ShortCorrect (fun b => short_q (unpack64 b).1 (unpack64 b).2)`;
* `short_q_no_trailing_zero`: the output d has d % 10 ≠ 0.

How (Cox's prose, made precise):
1. min · 2^e and max · 2^e are the midpoints lowerMid b and upperMid b; Short scales them by
   10^p, with p = −⌊log₁₀ F⌋ for the footprint F = upperMid b − lowerMid b, so that the scaled
   footprint lies in [1, 10) (`footprint_scaled`).
2. dmin and dmax are the least and greatest integers in the scaled round trip window W,
   [L, U] for an even significand and (L, U) for an odd one (`ceil_nudge_le_iff`,
   `le_floor_nudge_iff`, from UnroundedOps.lean's nudge lemmas).
3. ShortCore.lean's `short_pick_correct` does the rest, given the window facts proven here:
   U − L < 10, 1 ≤ L, U < 10^18, dmin ≤ dmax, round(X) in W when it has two integers, and
   `hsmall` (`short_window`, from `window_sym` and `window_skew`).

Departures from Cox's prose, all found while writing the proof:
* the width-exactly-1 discussion is not needed in Cox's form. When the window is open and has
  width 1 (2^q · 10^p = 1), X = m is an integer, so round(X) = X is strictly inside
  (`sym_round_mem`); a skewed window is always closed, since its significand 2^52 is even;
* in case 3 a skewed window needs two integers for round(X) to be valid (`skew_round_mem`);
  Cox's case split provides them;
* case 1 needs more than "one digit fewer": a decimal at a finer exponent can have as many
  digits as the trimmed multiple of 10 when W reaches below 10. That happens only for the two
  smallest subnormals, p = 324 (`hsmall`, `subnormal_scale`): for 2^−1074, W ≈ [2.47, 7.41]
  holds no multiple of 10; for 2 · 2^−1074, W ≈ [7.41, 12.35] holds 8, 9, 10, 11, 12 and X ≈
  9.88, and 10 is the closest of the one-digit candidates 8, 9 and 10.

Relies on: ShortCore.lean; UnroundedOps.lean; Rnd64.lean (`rnd64_eq_some_iff`, and the facts
about mant, expo and the midpoints); Logs.lean (`log10_pow2_eq`, `skewed_eq`); Unpack.lean for
the last corollary only. Mathlib's `Int.log` lemmas.
-/
import Uscale.ShortCore
import Uscale.Rnd64
import Uscale.Logs
import Uscale.Unpack

namespace Uscale

/-! ## The twin -/

/-- Cox's Short with uscale replaced by its exact value uscaleQ: the shortest decimal
d · 10^k that rounds back to m · 2^e. (m, e) is what unpack64 returns; k is Go's returned p. -/
def short_q (m : ℕ) (e : ℤ) : ℕ × ℤ :=
  let minExp : ℤ := -1085
  let skew : Bool := m == 2 ^ 63 && decide (minExp < e)
  -- z: extra zero bits at the bottom of m; 11 for a 53-bit significand
  let z : ℕ := if skew then 11 else if e < minExp then 11 + (minExp - e).toNat else 11
  let p : ℤ := if skew then -skewed (e + z) else -log10_pow2 (e + z)
  -- min = m − ¼ · 2^z or m − ½ · 2^z, max = m + ½ · 2^z
  let mn : ℕ := if skew then m - 2 ^ (z - 2) else m - 2 ^ (z - 1)
  let mx : ℕ := m + 2 ^ (z - 1)
  let odd : ℕ := (m >>> z) &&& 1
  let dmin := u_ceil (u_nudge (uscaleQ mn e p).toNat odd)
  let dmax := u_floor (u_nudge (uscaleQ mx e p).toNat (-(odd : ℤ)))
  if dmin ≤ dmax / 10 * 10 then trim_zeros (dmax / 10) (-(p - 1))
  else if dmin < dmax then (u_round (uscaleQ m e p).toNat, -p)
  else (dmin, -p)

/-! The pieces of `short_q`, named for the proof. -/

def short_skew (m : ℕ) (e : ℤ) : Bool := m == 2 ^ 63 && decide ((-1085 : ℤ) < e)

def short_z (m : ℕ) (e : ℤ) : ℕ :=
  if short_skew m e then 11 else if e < -1085 then 11 + (-1085 - e).toNat else 11

def short_p (m : ℕ) (e : ℤ) : ℤ :=
  if short_skew m e then -skewed (e + short_z m e) else -log10_pow2 (e + short_z m e)

def short_min (m : ℕ) (e : ℤ) : ℕ :=
  if short_skew m e then m - 2 ^ (short_z m e - 2) else m - 2 ^ (short_z m e - 1)

def short_max (m : ℕ) (e : ℤ) : ℕ := m + 2 ^ (short_z m e - 1)

def short_odd (m : ℕ) (e : ℤ) : ℕ := (m >>> short_z m e) &&& 1

def short_dmin (m : ℕ) (e : ℤ) : ℕ :=
  u_ceil (u_nudge (uscaleQ (short_min m e) e (short_p m e)).toNat (short_odd m e))

def short_dmax (m : ℕ) (e : ℤ) : ℕ :=
  u_floor (u_nudge (uscaleQ (short_max m e) e (short_p m e)).toNat (-(short_odd m e : ℤ)))

theorem short_q_eq (m : ℕ) (e : ℤ) :
    short_q m e = short_pick (short_dmin m e) (short_dmax m e)
      (u_round (uscaleQ m e (short_p m e)).toNat) (short_p m e) := rfl

/-! ## The unpacked input -/

section Unpacked

variable {b m : ℕ} {e : ℤ}

/-- Normals and subnormals in one form: m = mant b · 2^s and e = expo b − s. -/
theorem short_unpack (hm0 : 0 < mant b)
    (hmn : expField b ≠ 0 → m = mant b * 2 ^ 11 ∧ e = expo b - 11)
    (hms : expField b = 0 → m = mant b * 2 ^ (64 - Nat.size (mant b)) ∧
      e = -1074 - ((64 - Nat.size (mant b) : ℕ) : ℤ)) :
    ∃ s : ℕ, m = mant b * 2 ^ s ∧ e = expo b - s ∧ 11 ≤ s ∧
      (expField b ≠ 0 → s = 11) ∧ (expField b = 0 → 12 ≤ s ∧ expo b = -1074) := by
  by_cases hE0 : expField b = 0
  · obtain ⟨hm, he⟩ := hms hE0
    have h1 : Nat.size (mant b) ≤ 52 :=
      Nat.size_le.mpr (mant_lt_of_expField_eq_zero hE0)
    have h2 : 0 < Nat.size (mant b) := Nat.lt_size.mpr (by rw [pow_zero]; exact hm0)
    have hq : expo b = -1074 := by unfold expo; rw [ite_eq_left hE0]
    refine ⟨64 - Nat.size (mant b), hm, by rw [he, hq], by omega, fun h => absurd hE0 h,
      fun _ => ⟨by omega, hq⟩⟩
  · obtain ⟨hm, he⟩ := hmn hE0
    exact ⟨11, hm, by rw [he]; norm_num, le_rfl, fun _ => rfl, fun h => absurd h hE0⟩

theorem expo_of_normal (h : expField b ≠ 0) : expo b = (expField b : ℤ) - 1075 := by
  unfold expo; rw [ite_eq_right h]

theorem mant_of_normal (h : expField b ≠ 0) : mant b = 2 ^ 52 + fracField b := by
  unfold mant; rw [ite_eq_right h]

/-- Short's skew test is `isSkewed`. -/
theorem short_skew_eq (hm0 : 0 < mant b)
    (hmn : expField b ≠ 0 → m = mant b * 2 ^ 11 ∧ e = expo b - 11)
    (hms : expField b = 0 → m = mant b * 2 ^ (64 - Nat.size (mant b)) ∧
      e = -1074 - ((64 - Nat.size (mant b) : ℕ) : ℤ)) :
    short_skew m e = isSkewed b := by
  obtain ⟨s, hm, he, hs11, hsn, hss⟩ := short_unpack hm0 hmn hms
  rw [Bool.eq_iff_iff, short_skew, isSkewed_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases hE0 : expField b = 0
  · obtain ⟨hs12, hq⟩ := hss hE0
    rw [hE0]
    constructor
    · rintro ⟨_, h⟩; omega
    · rintro ⟨_, h⟩; omega
  · have hs := hsn hE0
    subst hs
    rw [hm, he, expo_of_normal hE0, mant_of_normal hE0]
    constructor
    · rintro ⟨h1, h2⟩; omega
    · rintro ⟨h1, h2⟩; omega

/-- z, the number of zero bits at the bottom of m, is the shift s. -/
theorem short_z_eq (hm0 : 0 < mant b)
    (hmn : expField b ≠ 0 → m = mant b * 2 ^ 11 ∧ e = expo b - 11)
    (hms : expField b = 0 → m = mant b * 2 ^ (64 - Nat.size (mant b)) ∧
      e = -1074 - ((64 - Nat.size (mant b) : ℕ) : ℤ))
    {s : ℕ} (he : e = expo b - s)
    (hsn : expField b ≠ 0 → s = 11) (hss : expField b = 0 → 12 ≤ s ∧ expo b = -1074) :
    short_z m e = s := by
  unfold short_z
  rw [short_skew_eq hm0 hmn hms]
  by_cases hE0 : expField b = 0
  · obtain ⟨hs12, hq⟩ := hss hE0
    have hsk : isSkewed b = false := by
      rw [Bool.eq_false_iff]; intro h; rw [isSkewed_iff] at h; omega
    rw [hsk, he, hq]
    simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_left (by omega)]
    omega
  · have hs := hsn hE0
    have he' : -1085 ≤ e := by rw [he, expo_of_normal hE0, hs]; omega
    split_ifs <;> omega

end Unpacked

/-! ## Scaled values -/

theorem two_pow_mul_zpow_sub (s : ℕ) (q : ℤ) : (2 : ℚ) ^ s * 2 ^ (q - s) = 2 ^ q := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring

theorem two_pow_sub_mul_zpow_sub (s j : ℕ) (q : ℤ) (hj : j ≤ s) :
    (2 : ℚ) ^ (s - j) * 2 ^ (q - s) = 2 ^ q / 2 ^ j := by
  rw [eq_div_iff (by positivity), mul_right_comm, ← pow_add, Nat.sub_add_cancel hj,
    two_pow_mul_zpow_sub]

/-- (M · 2^s − 2^(s−j)) · 2^(q−s) = (M − 1/2^j) · 2^q. -/
theorem scaled_sub (M s j : ℕ) (q : ℤ) (hj : j ≤ s) (hM : 1 ≤ M) :
    ((M * 2 ^ s - 2 ^ (s - j) : ℕ) : ℚ) * 2 ^ (q - s) = ((M : ℚ) - 1 / 2 ^ j) * 2 ^ q := by
  have hle : 2 ^ (s - j) ≤ M * 2 ^ s :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le s j)).trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [Nat.cast_sub hle]
  push_cast
  rw [sub_mul, mul_assoc, two_pow_mul_zpow_sub, two_pow_sub_mul_zpow_sub s j q hj]
  ring

/-- (M · 2^s + 2^(s−j)) · 2^(q−s) = (M + 1/2^j) · 2^q. -/
theorem scaled_add (M s j : ℕ) (q : ℤ) (hj : j ≤ s) :
    ((M * 2 ^ s + 2 ^ (s - j) : ℕ) : ℚ) * 2 ^ (q - s) = ((M : ℚ) + 1 / 2 ^ j) * 2 ^ q := by
  push_cast
  rw [add_mul, mul_assoc, two_pow_mul_zpow_sub, two_pow_sub_mul_zpow_sub s j q hj]
  ring

/-- The footprint scaled by 10^(−⌊log₁₀ F⌋) lies in [1, 10). -/
theorem footprint_scaled {F : ℚ} (hF : 0 < F) :
    1 ≤ F * 10 ^ (-Int.log 10 F) ∧ F * 10 ^ (-Int.log 10 F) < 10 := by
  have h1 := Int.zpow_log_le_self (b := 10) (by norm_num) hF
  have h2 := Int.lt_zpow_succ_log_self (b := 10) (by norm_num) F
  push_cast at h1 h2
  have hp : (0 : ℚ) < 10 ^ (-Int.log 10 F) := zpow_pos (by norm_num) _
  have e1 : (10 : ℚ) ^ Int.log 10 F * 10 ^ (-Int.log 10 F) = 1 := by
    rw [← zpow_add₀ (by norm_num)]; simp
  have e2 : (10 : ℚ) ^ (Int.log 10 F + 1) * 10 ^ (-Int.log 10 F) = 10 := by
    rw [← zpow_add₀ (by norm_num)]; simp
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hp.le; rw [e1] at this; exact this
  · have := mul_lt_mul_of_pos_right h2 hp; rw [e2] at this; exact this

/-- For the subnormals, p = 324 and 2^−1074 · 10^324 ≈ 4.94. -/
theorem log10_pow2_neg1074 : log10_pow2 (-1074) = -324 := by norm_num [log10_pow2]

set_option exponentiation.threshold 2000 in
theorem subnormal_scale :
    (19 / 4 : ℚ) < 2 ^ (-1074 : ℤ) * 10 ^ (324 : ℤ) ∧ (2 : ℚ) ^ (-1074 : ℤ) * 10 ^ (324 : ℤ) < 6 := by
  rw [zpow_neg, inv_mul_eq_div, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> norm_num

/-! ## The window -/

theorem win_of_lt {L U y : ℚ} (c : Bool) (h1 : L < y) (h2 : y < U) : Win L U c y := by
  unfold Win; split_ifs
  · exact ⟨h1.le, h2.le⟩
  · exact ⟨h1, h2⟩

/-- A symmetric window [(M − ½)h, (M + ½)h] with h ≥ 1, open or closed, holds round(M h). -/
theorem sym_round_mem (M : ℕ) (h : ℚ) (hh : 1 ≤ h) (c : Bool) :
    Win (((M : ℚ) - 1 / 2) * h) (((M : ℚ) + 1 / 2) * h) c (roundHalfEven ((M : ℚ) * h)) := by
  rcases eq_or_lt_of_le hh with h1 | h1
  · subst h1
    have hr : (roundHalfEven ((M : ℚ) * 1) : ℚ) = M := by
      rw [mul_one]
      have := rhe_closest (M : ℚ) (M : ℤ)
      push_cast at this
      rw [sub_self, abs_zero] at this
      have := abs_nonpos_iff.mp this
      linarith
    rw [hr]
    exact win_of_lt c (by linarith) (by linarith)
  · have hd := rhe_dist_le ((M : ℚ) * h)
    rw [abs_le] at hd
    exact win_of_lt c (by nlinarith) (by nlinarith)

/-- A skewed window [(M − ¼)h, (M + ½)h] with h ≥ 4/3 that holds two integers holds
round(M h). -/
theorem skew_round_mem (M h : ℚ) (hh : 4 / 3 ≤ h) {n₁ n₂ : ℤ} (h12 : n₁ < n₂)
    (hn₁ : Win ((M - 1 / 4) * h) ((M + 1 / 2) * h) true n₁)
    (hn₂ : Win ((M - 1 / 4) * h) ((M + 1 / 2) * h) true n₂) :
    Win ((M - 1 / 4) * h) ((M + 1 / 2) * h) true (roundHalfEven (M * h)) := by
  have hd := rhe_dist_le (M * h)
  rw [abs_le] at hd
  obtain ⟨h1L, _⟩ := win_bounds hn₁
  obtain ⟨_, h2U⟩ := win_bounds hn₂
  unfold Win; simp only [ite_true]
  refine ⟨?_, by nlinarith⟩
  by_contra hlt
  rw [not_le] at hlt
  have hn1 : roundHalfEven (M * h) + 1 ≤ n₁ := by
    have : (roundHalfEven (M * h) : ℚ) < n₁ := by linarith
    have : roundHalfEven (M * h) < n₁ := by exact_mod_cast this
    omega
  have hn1' : (roundHalfEven (M * h) : ℚ) + 1 ≤ n₁ := by exact_mod_cast hn1
  have h12' : (n₁ : ℚ) + 1 ≤ n₂ := by exact_mod_cast h12
  nlinarith

/-- The window facts for a symmetric footprint h = 2^q · 10^p ∈ [1, 10): M is a normal
significand (≥ 2^52), or a subnormal one with h ≈ 4.94. -/
theorem window_sym (M : ℕ) (hh : ℚ) (c : Bool) (hM1 : 1 ≤ M) (hM : (M : ℚ) ≤ 2 ^ 53 - 1)
    (h1 : 1 ≤ hh) (h10 : hh < 10) (hbig : 2 ^ 52 ≤ (M : ℚ) ∨ (19 / 4 < hh ∧ hh < 6)) :
    1 ≤ ((M : ℚ) - 1 / 2) * hh ∧ ((M : ℚ) + 1 / 2) * hh < 10 ^ 18 ∧
    (((M : ℚ) - 1 / 2) * hh ≤ 9 → 10 ≤ ((M : ℚ) + 1 / 2) * hh → 19 / 2 < (M : ℚ) * hh) ∧
    Win (((M : ℚ) - 1 / 2) * hh) (((M : ℚ) + 1 / 2) * hh) c (roundHalfEven ((M : ℚ) * hh)) := by
  have hM1' : (1 : ℚ) ≤ M := by exact_mod_cast hM1
  refine ⟨?_, by nlinarith, ?_, sym_round_mem M hh h1 c⟩
  · rcases hbig with h | ⟨h, _⟩ <;> nlinarith
  · intro hL9 hU10
    rcases hbig with h | ⟨ha, hb⟩
    · nlinarith
    · rcases (by omega : M = 1 ∨ M = 2 ∨ 3 ≤ M) with hM' | hM' | hM'
      · have : (M : ℚ) = 1 := by exact_mod_cast hM'
        rw [this] at hU10; linarith
      · have : (M : ℚ) = 2 := by exact_mod_cast hM'
        rw [this]; linarith
      · have : (3 : ℚ) ≤ M := by exact_mod_cast hM'
        nlinarith

/-- The window facts for the skewed footprint ¾ · h ∈ [1, 10), M = 2^52. -/
theorem window_skew (hh : ℚ) (h1 : 4 / 3 ≤ hh) (h10 : hh < 40 / 3) :
    1 ≤ ((2 : ℚ) ^ 52 - 1 / 4) * hh ∧ ((2 : ℚ) ^ 52 + 1 / 2) * hh < 10 ^ 18 ∧
    ¬ ((2 : ℚ) ^ 52 - 1 / 4) * hh ≤ 9 ∧
    ∃ n : ℤ, Win (((2 : ℚ) ^ 52 - 1 / 4) * hh) (((2 : ℚ) ^ 52 + 1 / 2) * hh) true n := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ⌈((2 : ℚ) ^ 52 - 1 / 4) * hh⌉, ?_⟩
  unfold Win; simp only [ite_true]
  have h1 := Int.le_ceil (((2 : ℚ) ^ 52 - 1 / 4) * hh)
  have h2 := Int.ceil_lt_add_one (((2 : ℚ) ^ 52 - 1 / 4) * hh)
  exact ⟨h1, by linarith⟩

/-! ## Short's pieces, for a positive finite double -/

theorem footprint_eq (b : ℕ) :
    upperMid b - lowerMid b = if isSkewed b then 3 / 4 * 2 ^ expo b else 2 ^ expo b := by
  rw [upperMid]
  split_ifs with hsk
  · rw [lowerMid_of_isSkewed hsk, mant_of_isSkewed hsk]; push_cast; ring
  · rw [lowerMid_of_not_isSkewed hsk]; ring

theorem footprint_pos (b : ℕ) : 0 < upperMid b - lowerMid b := by
  rw [footprint_eq]; split_ifs <;> positivity

section Pieces

variable {b m : ℕ} {e : ℤ} {s : ℕ}

/-- p = −⌊log₁₀ F⌋ for the footprint F. -/
theorem short_p_eq (hE : expField b < 2047) (hskew : short_skew m e = isSkewed b)
    (hez : e + (short_z m e : ℤ) = expo b) :
    short_p m e = -Int.log 10 (upperMid b - lowerMid b) := by
  have hq1 := neg1074_le_expo b
  have hq2 := expo_le hE
  unfold short_p
  rw [hskew, hez, footprint_eq]
  split_ifs
  · rw [skewed_eq (by omega) (by omega)]
  · rw [log10_pow2_eq (by omega) (by omega)]

/-- min · 2^e is the lower midpoint. -/
theorem short_min_scaled (hm0 : 0 < mant b) (hskew : short_skew m e = isSkewed b)
    (hz : short_z m e = s) (hm : m = mant b * 2 ^ s) (he : e = expo b - s) (hs : 11 ≤ s) :
    (short_min m e : ℚ) * 2 ^ e = lowerMid b := by
  unfold short_min lowerMid
  rw [hskew, hz, hm, he]
  split_ifs
  · rw [scaled_sub _ s 2 _ (by omega) hm0]; norm_num
  · rw [scaled_sub _ s 1 _ (by omega) hm0]; norm_num

/-- max · 2^e is the upper midpoint. -/
theorem short_max_scaled (hz : short_z m e = s) (hm : m = mant b * 2 ^ s)
    (he : e = expo b - s) (hs : 11 ≤ s) :
    (short_max m e : ℚ) * 2 ^ e = upperMid b := by
  unfold short_max upperMid
  rw [hz, hm, he, scaled_add _ s 1 _ (by omega)]
  norm_num

/-- m · 2^e is the double. -/
theorem short_val_scaled (hm : m = mant b * 2 ^ s) (he : e = expo b - s) :
    (m : ℚ) * 2 ^ e = magnitude b := by
  rw [hm, he, magnitude]; push_cast; rw [mul_assoc, two_pow_mul_zpow_sub]

/-- odd is the low bit of the significand. -/
theorem short_odd_eq (hz : short_z m e = s) (hm : m = mant b * 2 ^ s) :
    short_odd m e = mant b % 2 := by
  unfold short_odd
  rw [hz, hm, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod,
    Nat.mul_div_cancel _ (by positivity)]

end Pieces

/-- nudge(+odd).ceil() of ⟨L⟩ is the least integer in the window: n ≥ it iff n ≥ L, or n > L
when the significand M is odd. -/
theorem ceil_nudge_le_iff {L : ℚ} (hL : 0 < L) (M : ℕ) (n : ℤ) :
    (u_ceil (u_nudge (unrounded L).toNat (M % 2 : ℕ)) : ℤ) ≤ n ↔
      (if decide (M % 2 = 0) then L ≤ n else L < n) := by
  rcases Nat.mod_two_eq_zero_or_one M with h0 | h1
  · rw [h0]
    simp only [decide_true, ite_true, Nat.cast_zero, u_nudge_zero]
    rw [u_ceil_unrounded hL.le, Int.ceil_le]
  · rw [h1]
    simp only [Nat.cast_one, one_ne_zero, decide_false, Bool.false_eq_true, ite_false]
    rw [u_ceil_nudge_unrounded hL.le, lt_iff_floor_add_one_le]

/-- nudge(−odd).floor() of ⟨U⟩ is the greatest integer in the window. -/
theorem le_floor_nudge_iff {U : ℚ} (hU : 0 < U) (M : ℕ) (n : ℤ) :
    n ≤ (u_floor (u_nudge (unrounded U).toNat (-((M % 2 : ℕ) : ℤ))) : ℤ) ↔
      (if decide (M % 2 = 0) then (n : ℚ) ≤ U else (n : ℚ) < U) := by
  rcases Nat.mod_two_eq_zero_or_one M with h0 | h1
  · rw [h0]
    simp only [decide_true, ite_true, Nat.cast_zero, neg_zero, u_nudge_zero]
    rw [u_floor_unrounded hU.le, Int.le_floor]
  · rw [h1]
    simp only [Nat.cast_one, one_ne_zero, decide_false, Bool.false_eq_true, ite_false]
    rw [u_floor_nudge_unrounded hU, lt_iff_le_ceil_sub_one]

/-- The round trip interval, scaled by 10^p, is the window. -/
theorem inRoundTrip_iff_win (b : ℕ) (p : ℤ) (y : ℚ) :
    InRoundTrip b y ↔
      Win (lowerMid b * 10 ^ p) (upperMid b * 10 ^ p) (decide (mant b % 2 = 0)) (y * 10 ^ p) := by
  have h10p : (0 : ℚ) < 10 ^ p := zpow_pos (by norm_num) _
  rw [InRoundTrip, Win]
  simp only [decide_eq_true_eq]
  split_ifs
  · rw [mul_le_mul_iff_of_pos_right h10p, mul_le_mul_iff_of_pos_right h10p]
  · rw [mul_lt_mul_iff_of_pos_right h10p, mul_lt_mul_iff_of_pos_right h10p]

/-- The window facts for a positive finite double, at the p of `short_p_eq`. -/
theorem short_window {b : ℕ} (hm0 : 0 < mant b) (p : ℤ)
    (hw1 : 1 ≤ (upperMid b - lowerMid b) * 10 ^ p)
    (hw10 : (upperMid b - lowerMid b) * 10 ^ p < 10)
    (hsub : expField b = 0 → p = 324) :
    1 ≤ lowerMid b * 10 ^ p ∧ upperMid b * 10 ^ p < 10 ^ 18 ∧
    (lowerMid b * 10 ^ p ≤ 9 → 10 ≤ upperMid b * 10 ^ p → 19 / 2 < magnitude b * 10 ^ p) ∧
    (∃ n : ℤ, Win (lowerMid b * 10 ^ p) (upperMid b * 10 ^ p) (decide (mant b % 2 = 0)) n) ∧
    (∀ n₁ n₂ : ℤ, n₁ < n₂ →
      Win (lowerMid b * 10 ^ p) (upperMid b * 10 ^ p) (decide (mant b % 2 = 0)) n₁ →
      Win (lowerMid b * 10 ^ p) (upperMid b * 10 ^ p) (decide (mant b % 2 = 0)) n₂ →
      Win (lowerMid b * 10 ^ p) (upperMid b * 10 ^ p) (decide (mant b % 2 = 0))
        (roundHalfEven (magnitude b * 10 ^ p))) := by
  have hX : magnitude b * 10 ^ p = (mant b : ℚ) * (2 ^ expo b * 10 ^ p) := by
    rw [magnitude]; ring
  have hU : upperMid b * 10 ^ p = ((mant b : ℚ) + 1 / 2) * (2 ^ expo b * 10 ^ p) := by
    rw [upperMid]; ring
  rw [footprint_eq] at hw1 hw10
  by_cases hsk : isSkewed b = true
  · have hM := mant_of_isSkewed hsk
    have hL : lowerMid b * 10 ^ p = ((2 : ℚ) ^ 52 - 1 / 4) * (2 ^ expo b * 10 ^ p) := by
      rw [lowerMid_of_isSkewed hsk]; ring
    have hc : decide (mant b % 2 = 0) = true := by rw [hM]; decide
    rw [ite_eq_left hsk] at hw1 hw10
    have h1 : 4 / 3 ≤ (2 : ℚ) ^ expo b * 10 ^ p := by nlinarith
    have h2 : (2 : ℚ) ^ expo b * 10 ^ p < 40 / 3 := by nlinarith
    obtain ⟨f1, f2, f3, f4⟩ := window_skew _ h1 h2
    rw [hL, hU, hX, hc, hM]
    push_cast
    refine ⟨f1, f2, fun h => absurd h f3, f4, ?_⟩
    intro n₁ n₂ h12 hn₁ hn₂
    exact skew_round_mem _ _ h1 h12 hn₁ hn₂
  · have hL : lowerMid b * 10 ^ p = ((mant b : ℚ) - 1 / 2) * (2 ^ expo b * 10 ^ p) := by
      rw [lowerMid_of_not_isSkewed hsk]; ring
    rw [ite_eq_right hsk] at hw1 hw10
    have hMlt : (mant b : ℚ) ≤ 2 ^ 53 - 1 := by
      have h := mant_lt b
      have : ((mant b + 1 : ℕ) : ℚ) ≤ ((2 ^ 53 : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at this; linarith
    have hbig : 2 ^ 52 ≤ (mant b : ℚ) ∨
        (19 / 4 < (2 : ℚ) ^ expo b * 10 ^ p ∧ (2 : ℚ) ^ expo b * 10 ^ p < 6) := by
      by_cases hE0 : expField b = 0
      · right
        have hq : expo b = -1074 := by unfold expo; rw [ite_eq_left hE0]
        rw [hq, hsub hE0]
        exact subnormal_scale
      · left; exact_mod_cast two_pow_le_mant hE0
    obtain ⟨f1, f2, f3, f4⟩ :=
      window_sym (mant b) _ (decide (mant b % 2 = 0)) hm0 hMlt (by linarith) (by linarith) hbig
    rw [hL, hU, hX]
    exact ⟨f1, f2, f3, ⟨_, f4⟩, fun _ _ _ _ _ => f4⟩

/-! ## The main theorem -/

section Main

variable {b m : ℕ} {e : ℤ}

/-- **Short is correct at the exact level**, given what rnd₆₄ y = magnitude b means. -/
theorem short_q_correct_of_iff (hE : expField b < 2047) (hm0 : 0 < mant b)
    (hmn : expField b ≠ 0 → m = mant b * 2 ^ 11 ∧ e = expo b - 11)
    (hms : expField b = 0 → m = mant b * 2 ^ (64 - Nat.size (mant b)) ∧
      e = -1074 - ((64 - Nat.size (mant b) : ℕ) : ℤ))
    (hI : ∀ y : ℚ, 0 ≤ y → (rnd64 y = some (magnitude b) ↔ InRoundTrip b y)) :
    IsShortest (magnitude b) (short_q m e).1 (short_q m e).2 := by
  obtain ⟨s, hm, he, hs11, hsn, hss⟩ := short_unpack hm0 hmn hms
  have hskew := short_skew_eq hm0 hmn hms
  have hz := short_z_eq hm0 hmn hms he hsn hss
  have hez : e + (short_z m e : ℤ) = expo b := by rw [hz, he]; ring
  have hp := short_p_eq hE hskew hez
  obtain ⟨hw1, hw10⟩ := footprint_scaled (footprint_pos b)
  rw [← hp] at hw1 hw10
  have hsub : expField b = 0 → short_p m e = 324 := by
    intro hE0
    have hsk : ¬ isSkewed b = true := by rw [isSkewed_iff]; omega
    unfold short_p
    rw [hskew, ite_eq_right hsk, hez, (hss hE0).2, log10_pow2_neg1074]; norm_num
  obtain ⟨hL1, hU18, hsmall, hexists, hround⟩ := short_window hm0 (short_p m e) hw1 hw10 hsub
  have hLpos : 0 < lowerMid b * 10 ^ short_p m e := by linarith
  have hUpos : 0 < upperMid b * 10 ^ short_p m e := by linarith
  have hXpos : 0 < magnitude b * 10 ^ short_p m e :=
    mul_pos (magnitude_pos hm0) (zpow_pos (by norm_num) _)
  -- dmin and dmax are the least and greatest integers in the window
  have hdmin : ∀ n : ℤ, (short_dmin m e : ℤ) ≤ n ↔
      (if decide (mant b % 2 = 0) then lowerMid b * 10 ^ short_p m e ≤ n
        else lowerMid b * 10 ^ short_p m e < n) := by
    intro n
    unfold short_dmin
    rw [short_odd_eq hz hm]
    unfold uscaleQ
    rw [short_min_scaled hm0 hskew hz hm he hs11]
    exact ceil_nudge_le_iff hLpos (mant b) n
  have hdmax : ∀ n : ℤ, n ≤ (short_dmax m e : ℤ) ↔
      (if decide (mant b % 2 = 0) then (n : ℚ) ≤ upperMid b * 10 ^ short_p m e
        else (n : ℚ) < upperMid b * 10 ^ short_p m e) := by
    intro n
    unfold short_dmax
    rw [short_odd_eq hz hm]
    unfold uscaleQ
    rw [short_max_scaled hz hm he hs11]
    exact le_floor_nudge_iff hUpos (mant b) n
  have hdm : ∀ n : ℤ, Win (lowerMid b * 10 ^ short_p m e) (upperMid b * 10 ^ short_p m e)
      (decide (mant b % 2 = 0)) n ↔ (short_dmin m e : ℤ) ≤ n ∧ n ≤ short_dmax m e := by
    intro n
    rw [hdmin, hdmax]
    unfold Win
    split_ifs <;> rfl
  have hr : ((u_round (uscaleQ m e (short_p m e)).toNat : ℕ) : ℤ) =
      roundHalfEven (magnitude b * 10 ^ short_p m e) := by
    unfold uscaleQ
    rw [short_val_scaled hm he]
    exact u_round_unrounded hXpos.le
  have hne : short_dmin m e ≤ short_dmax m e := by
    obtain ⟨n, hn⟩ := hexists
    have := (hdm n).mp hn
    omega
  have hround' : short_dmin m e < short_dmax m e →
      Win (lowerMid b * 10 ^ short_p m e) (upperMid b * 10 ^ short_p m e)
        (decide (mant b % 2 = 0)) (roundHalfEven (magnitude b * 10 ^ short_p m e)) := by
    intro hlt
    exact hround _ _ (by exact_mod_cast hlt) ((hdm _).mpr ⟨le_rfl, by exact_mod_cast hne⟩)
      ((hdm _).mpr ⟨by exact_mod_cast hne, le_rfl⟩)
  have hW : ∀ y : ℚ, 0 ≤ y → (rnd64 y = some (magnitude b) ↔
      Win (lowerMid b * 10 ^ short_p m e) (upperMid b * 10 ^ short_p m e)
        (decide (mant b % 2 = 0)) (y * 10 ^ short_p m e)) := by
    intro y hy
    rw [hI y hy, inRoundTrip_iff_win]
  have hwidth : upperMid b * 10 ^ short_p m e - lowerMid b * 10 ^ short_p m e < 10 := by
    rw [← sub_mul]; exact hw10
  rw [short_q_eq]
  exact isShortest_of_shortestAt hW rfl
    (short_pick_correct (short_p m e) hwidth hL1 hU18 hsmall hdm hne hr hround')

/-- **Short is correct at the exact level**: for a positive finite double b and (m, e) as
unpack64 returns them, short_q m e is the shortest decimal that rounds back to b, the
closest of those, with an even last digit on a tie. -/
theorem short_q_correct (hE : expField b < 2047) (hm0 : 0 < mant b)
    (hmn : expField b ≠ 0 → m = mant b * 2 ^ 11 ∧ e = expo b - 11)
    (hms : expField b = 0 → m = mant b * 2 ^ (64 - Nat.size (mant b)) ∧
      e = -1074 - ((64 - Nat.size (mant b) : ℕ) : ℤ)) :
    IsShortest (magnitude b) (short_q m e).1 (short_q m e).2 :=
  short_q_correct_of_iff hE hm0 hmn hms (fun y _ => rnd64_eq_some_iff hE hm0 y)

/-- Short's digits have no trailing zero. -/
theorem short_q_no_trailing_zero (hE : expField b < 2047) (hm0 : 0 < mant b)
    (hmn : expField b ≠ 0 → m = mant b * 2 ^ 11 ∧ e = expo b - 11)
    (hms : expField b = 0 → m = mant b * 2 ^ (64 - Nat.size (mant b)) ∧
      e = -1074 - ((64 - Nat.size (mant b) : ℕ) : ℤ)) :
    (short_q m e).1 % 10 ≠ 0 :=
  (short_q_correct hE hm0 hmn hms).no_trailing_zero

end Main

/-- `ShortCorrect` (Spec.lean) for short_q on unpack64's output. -/
theorem short_q_unpack_correct :
    ShortCorrect (fun b => short_q (unpack64 b).1 (unpack64 b).2) := by
  intro b _ hE hm0
  apply short_q_correct hE hm0
  · intro h; rw [unpack64_normal h]; exact ⟨rfl, rfl⟩
  · intro h; rw [unpack64_subnormal h hm0]; exact ⟨rfl, rfl⟩

end Uscale
