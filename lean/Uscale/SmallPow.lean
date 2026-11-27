/-
Cox's Lemmas 7 and 8: small powers, p ∈ [−27, 27] (docs/PROOF.md#theorem-map).

Source: Russ Cox, "Fast Unrounded Scaling: Proof by Ivy", 19 January 2026,
<https://research.swtch.com/fp-proof>, sections "Small Positive Powers" and
"Small Negative Powers".

Both go through one spacing argument (`lowR_spacing`). If d · x · pmℝ is an integer divisible
by 2^t, with t ≤ m + b, then d · lowR is too, so an inexact lowR is at least 2^t / d away from
both 0 and 2^(m+b). Then `middleR_range_of_lowR` and `scale_inexact_mid` finish.
* p ∈ [0, 27]: x · pmℝ = x · 5^p · 2^k with k ≥ 65, so d = 1 and t = min(k, m + b).
* p ∈ [−27, −1]: x · pmℝ = x · 2^k / 5^−p with k ≥ 130, so d = 5^−p and t = min(k, m + b).

Lemma 8 in Cox's text uses "m + b ≤ 128" to make x · 2^(k−(m+b)) an integer. The spacing
argument does not need it, so it is not a hypothesis here. What Lemma 8 does need is m ≥ 64,
which Cox derives from "the output is at most 64 bits"; here it is a hypothesis.
-/
import Uscale.Carry
import Uscale.Pow10

namespace Uscale

/-- The spacing argument. If d · x · pmℝ = n with 2^t ∣ n and t ≤ m + b, an inexact lowR
satisfies 2^t ≤ d · lowR and 2^t ≤ d · (2^(m+b) − lowR). -/
theorem lowR_spacing (x : ℕ) (e p : ℤ) (d : ℕ) (n : ℤ) (t : ℕ) (hd : 0 < d)
    (hn : (d : ℚ) * ((x : ℚ) * pmR p) = n) (ht : (2 : ℤ) ^ t ∣ n)
    (htm : t ≤ (middleBits x e p).toNat + bits x) (hinex : lowR x e p ≠ 0) :
    (2 : ℚ) ^ t ≤ d * lowR x e p ∧
      (2 : ℚ) ^ t ≤ d * (2 ^ (middleBits x e p).toNat * 2 ^ bits x - lowR x e p) := by
  obtain ⟨hl0, hl1⟩ := lowR_bounds x e p
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hMb : (2 : ℤ) ^ t ∣ 2 ^ (middleBits x e p).toNat * 2 ^ bits x := by
    rw [← pow_add]
    exact pow_dvd_pow 2 htm
  -- d · lowR = n − 2^(m+b) · d · topℝ.
  have hL : ((n - 2 ^ (middleBits x e p).toNat * 2 ^ bits x * (d * topR x e p) : ℤ) : ℚ)
      = d * lowR x e p := by
    rw [lowR_eq]
    push_cast
    rw [← hn]
    ring
  -- d · (2^(m+b) − lowR) = 2^(m+b) · d · (topℝ + 1) − n.
  have hL' : ((2 ^ (middleBits x e p).toNat * 2 ^ bits x * (d * (topR x e p + 1)) - n : ℤ) : ℚ)
      = d * (2 ^ (middleBits x e p).toNat * 2 ^ bits x - lowR x e p) := by
    rw [lowR_eq]
    push_cast
    rw [← hn]
    ring
  constructor
  · have hpos : (0 : ℚ) < d * lowR x e p :=
      mul_pos hd' (lt_of_le_of_ne hl0 (Ne.symm hinex))
    rw [← hL] at hpos ⊢
    have := Int.le_of_dvd (by exact_mod_cast hpos) (dvd_sub ht (hMb.mul_right _))
    exact_mod_cast this
  · have hpos : (0 : ℚ) < d * (2 ^ (middleBits x e p).toNat * 2 ^ bits x - lowR x e p) :=
      mul_pos hd' (by linarith)
    rw [← hL'] at hpos ⊢
    have := Int.le_of_dvd (by exact_mod_cast hpos) (dvd_sub (hMb.mul_right _) ht)
    exact_mod_cast this

/-! ### Lemma 7 -/

/-- **Lemma 7** (Cox). For inexact results with p ∈ [0, 27] and b ≤ 64, Scale computes uscale
and middle ≥ 2 (so middle ≠ 1). -/
theorem small_pos_pow (x : ℕ) (e p : ℤ) (hm : 0 ≤ middleBits x e p) (hp0 : 0 ≤ p)
    (hp : p ≤ 27) (hb : bits x ≤ 64) (hinex : lowR x e p ≠ 0) :
    scale x e p = uscaleQ x e p ∧ 2 ≤ middle x e p := by
  have hk := shift_ge_of_le p hp
  obtain ⟨k, hk'⟩ : ∃ k : ℕ, p - pe p = k := ⟨(p - pe p).toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q := ⟨p.toNat, by omega⟩
  -- x · pmℝ = x · 5^q · 2^k, an integer divisible by 2^k.
  have hn : ((1 : ℕ) : ℚ) * ((x : ℚ) * pmR q) = (((x : ℤ) * 5 ^ q * 2 ^ k : ℤ) : ℚ) := by
    rw [pmR_eq_five, hk', zpow_natCast, zpow_natCast]
    push_cast
    ring
  set M := (middleBits x e (q : ℤ)).toNat with hMdef
  set t := min k (M + bits x)
  have ht : (2 : ℤ) ^ t ∣ (x : ℤ) * 5 ^ q * 2 ^ k :=
    (pow_dvd_pow 2 (min_le_left _ _)).mul_left _
  obtain ⟨hlo, hhi⟩ :=
    lowR_spacing x e q 1 _ t one_pos hn ht (min_le_right _ _) hinex
  push_cast at hlo hhi
  rw [one_mul] at hlo hhi
  -- m ≥ 1: with m = 0, the spacing would put lowR at both ≥ 2^b and ≤ 0.
  have hM : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    have htb : t = bits x := by
      simp only [t, hM0, zero_add]
      omega
    rw [htb, ← hMdef, hM0, pow_zero, one_mul] at hhi
    rw [htb] at hlo
    have : (0 : ℚ) < 2 ^ bits x := by positivity
    linarith
  have htb : bits x + 1 ≤ t := by omega
  have h2t : (2 : ℚ) ^ (bits x + 1) ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) htb
  obtain ⟨hr1, hr2⟩ :=
    middleR_range_of_lowR x e q (by linarith) (by linarith)
  obtain ⟨hs, hge⟩ := scale_inexact_mid x e q hm (by omega) hr2
  exact ⟨hs, by omega⟩

/-! ### Lemma 8 -/

/-- **Lemma 8** (Cox). For inexact results with p ∈ [−27, −1], b ≤ 64 and m ≥ 64, Scale
computes uscale and middle ≥ 2 (so middle ≠ 1). -/
theorem small_neg_pow (x : ℕ) (e p : ℤ) (hm : 64 ≤ middleBits x e p) (hp0 : -27 ≤ p)
    (hp : p < 0) (hb : bits x ≤ 64) (hinex : lowR x e p ≠ 0) :
    scale x e p = uscaleQ x e p ∧ 2 ≤ middle x e p := by
  have hk := shift_ge_of_neg p hp
  obtain ⟨k, hk'⟩ : ∃ k : ℕ, p - pe p = k := ⟨(p - pe p).toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = -(q : ℤ) := ⟨(-p).toNat, by omega⟩
  have hq : q ≤ 27 := by omega
  -- 5^q · x · pmℝ = x · 2^k, an integer divisible by 2^k.
  have hn : ((5 ^ q : ℕ) : ℚ) * ((x : ℚ) * pmR (-(q : ℤ))) = (((x : ℤ) * 2 ^ k : ℤ) : ℚ) := by
    rw [pmR_eq_five, hk', zpow_natCast, zpow_neg, zpow_natCast]
    push_cast
    field_simp
  set M := (middleBits x e (-(q : ℤ))).toNat with hMdef
  set t := min k (M + bits x)
  have ht : (2 : ℤ) ^ t ∣ (x : ℤ) * 2 ^ k := (pow_dvd_pow 2 (min_le_left _ _)).mul_left _
  obtain ⟨hlo, hhi⟩ :=
    lowR_spacing x e _ (5 ^ q) _ t (by positivity) hn ht (min_le_right _ _) hinex
  push_cast at hlo hhi
  -- t ≥ b + 64, and 5^q < 2^63, so 5^q · 2^(b+1) < 2^t.
  have htb : bits x + 64 ≤ t := by omega
  have h5 : (5 : ℚ) ^ q < 2 ^ 63 :=
    calc (5 : ℚ) ^ q ≤ 5 ^ 27 := pow_le_pow_right₀ (by norm_num) hq
      _ < 2 ^ 63 := by norm_num
  have key : (5 : ℚ) ^ q * 2 ^ (bits x + 1) ≤ 2 ^ t :=
    calc (5 : ℚ) ^ q * 2 ^ (bits x + 1) ≤ 2 ^ 63 * 2 ^ (bits x + 1) := by gcongr
      _ = 2 ^ (bits x + 64) := by ring
      _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) htb
  have h5pos : (0 : ℚ) < 5 ^ q := by positivity
  have hlo' : (2 : ℚ) ^ (bits x + 1) ≤ lowR x e (-(q : ℤ)) :=
    le_of_mul_le_mul_left (key.trans hlo) h5pos
  have hhi' : (2 : ℚ) ^ (bits x + 1)
      ≤ 2 ^ M * 2 ^ bits x - lowR x e (-(q : ℤ)) :=
    le_of_mul_le_mul_left (key.trans hhi) h5pos
  obtain ⟨hr1, hr2⟩ := middleR_range_of_lowR x e _ hlo' (by linarith)
  obtain ⟨hs, hge⟩ := scale_inexact_mid x e _ (by omega) (by omega) hr2
  exact ⟨hs, by omega⟩

/-! ### Small powers, exact or not -/

/-- Lemmas 3, 7 and 8 together. For p ∈ [−27, 27], b ≤ 64 and m ≥ 64, Scale computes
uscale and middle ≠ 1, whether or not the result is exact. -/
theorem scale_small (x : ℕ) (e p : ℤ) (hm : 64 ≤ middleBits x e p) (hp0 : -27 ≤ p)
    (hp : p ≤ 27) (hb : bits x ≤ 64) :
    scale x e p = uscaleQ x e p ∧ middle x e p ≠ 1 := by
  by_cases hex : lowR x e p = 0
  · obtain ⟨hs, h0⟩ := scale_exact x e p (by omega) hex
    exact ⟨hs, by omega⟩
  · rcases le_or_gt 0 p with hp' | hp'
    · obtain ⟨hs, h2⟩ := small_pos_pow x e p (by omega) hp' hp hb hex
      exact ⟨hs, by omega⟩
    · obtain ⟨hs, h2⟩ := small_neg_pow x e p hm hp0 hp' hb hex
      exact ⟨hs, by omega⟩

end Uscale
