/-
The table of rounded-up powers of ten, with naturals only (docs/PROOF.md#the-table).

`pm p = ⌈10^p / 2^pe⌉` is defined over ℚ through `Int.clog`. `pmNat p` computes the same
entry with natural numbers and `Nat.log2`, which the kernel evaluates with GMP, and
`pmNat_eq` proves the two agree for every p. The large powers check evaluates `pmNat`, and
the header export prints it.
* p ≥ 0, with L = ⌊log₂ 10^p⌋: pe = L − 127, so pm = 10^p · 2^(127−L) when L ≤ 127 and
  ⌈10^p / 2^(L−127)⌉ otherwise.
* p < 0, with N = 10^−p and L' = ⌊log₂(N − 1)⌋: ⌈log₂ N⌉ = L' + 1, so pe = −128 − L' and
  pm = ⌈2^(128+L') / N⌉.
-/
import Uscale.Pow10
import Uscale.ModFirst

namespace Uscale

/-- The table entry pm p, computed with naturals only. -/
def pmNat (p : ℤ) : ℕ :=
  if 0 ≤ p then
    if Nat.log2 (10 ^ p.toNat) ≤ 127 then
      10 ^ p.toNat * 2 ^ (127 - Nat.log2 (10 ^ p.toNat))
    else
      (10 ^ p.toNat + 2 ^ (Nat.log2 (10 ^ p.toNat) - 127) - 1)
        / 2 ^ (Nat.log2 (10 ^ p.toNat) - 127)
  else
    (2 ^ (128 + Nat.log2 (10 ^ (-p).toNat - 1)) + 10 ^ (-p).toNat - 1) / 10 ^ (-p).toNat

/-- ⌈A / B⌉₊ = (A + B − 1) / B. -/
theorem ceil_natCast_div {A B : ℕ} (hB : 0 < B) : ⌈(A : ℚ) / B⌉₊ = (A + B - 1) / B := by
  obtain ⟨h1, h2⟩ := ceil_div_spec (c := B) (lo := A) hB
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hB']
    have : (A : ℚ) ≤ B * (((A + B - 1) / B : ℕ) : ℚ) := by exact_mod_cast h1
    linarith
  · apply h2
    have h := Nat.le_ceil ((A : ℚ) / B)
    rw [div_le_iff₀ hB'] at h
    have : (A : ℚ) ≤ B * (⌈(A : ℚ) / B⌉₊ : ℚ) := by linarith
    exact_mod_cast this

/-- pe is the only exponent e that puts 10^p / 2^e in [2^127, 2^128). -/
theorem pe_unique (p e : ℤ) (h1 : (2 : ℚ) ^ (127 : ℤ) ≤ 10 ^ p / 2 ^ e)
    (h2 : (10 : ℚ) ^ p / 2 ^ e < 2 ^ (128 : ℤ)) : pe p = e := by
  have g1 := pmR_ge p
  have g2 := pmR_lt p
  have hu : pmR p = 10 ^ p / 2 ^ e * 2 ^ (e - pe p) := by
    rw [pmR, zpow_sub₀ two_ne_zero]
    field_simp
  have h128 : (2 : ℚ) ^ (128 : ℤ) = 2 ^ (127 : ℤ) * 2 := by norm_num
  have ht : (0 : ℚ) < 10 ^ p / 2 ^ e := by positivity
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- pe < e, so 2^(e − pe) ≥ 2 and pmℝ ≥ 2^128.
    have hk : (2 : ℚ) ≤ 2 ^ (e - pe p) := by
      calc (2 : ℚ) = 2 ^ (1 : ℤ) := by norm_num
        _ ≤ 2 ^ (e - pe p) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    nlinarith
  · -- pe > e, so 2^(e − pe) ≤ 1/2 and pmℝ < 2^127.
    have hk : (2 : ℚ) ^ (e - pe p) ≤ 1 / 2 := by
      calc (2 : ℚ) ^ (e - pe p) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    nlinarith

/-- For p = n ≥ 0, pe = ⌊log₂ 10^n⌋ − 127. -/
theorem pe_of_nonneg (n : ℕ) : pe n = (Nat.log2 (10 ^ n) : ℤ) - 127 := by
  set L := Nat.log2 (10 ^ n)
  have hN0 : 10 ^ n ≠ 0 := by positivity
  have hL1 : ((2 ^ L : ℕ) : ℚ) ≤ ((10 ^ n : ℕ) : ℚ) := by exact_mod_cast Nat.log2_self_le hN0
  have hL2 : ((10 ^ n : ℕ) : ℚ) < ((2 ^ (L + 1) : ℕ) : ℚ) := by exact_mod_cast Nat.lt_log2_self
  push_cast at hL1 hL2
  rw [pow_succ] at hL2
  have hpos : (0 : ℚ) < 2 ^ L := by positivity
  have h127 : (0 : ℚ) < 2 ^ (127 : ℤ) := by positivity
  -- 10^n / 2^(L − 127) = 10^n · 2^127 / 2^L.
  have hval : (10 : ℚ) ^ (n : ℤ) / 2 ^ ((L : ℤ) - 127)
      = 10 ^ n * 2 ^ (127 : ℤ) / 2 ^ L := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    field_simp
  apply pe_unique
  · rw [hval, le_div_iff₀ hpos]; nlinarith
  · rw [hval, div_lt_iff₀ hpos]
    have : (2 : ℚ) ^ (128 : ℤ) = 2 ^ (127 : ℤ) * 2 := by norm_num
    rw [this]; nlinarith

/-- For p = −n < 0, pe = −128 − ⌊log₂(10^n − 1)⌋. -/
theorem pe_of_neg (n : ℕ) (hn : 1 ≤ n) :
    pe (-(n : ℤ)) = -128 - (Nat.log2 (10 ^ n - 1) : ℤ) := by
  set L := Nat.log2 (10 ^ n - 1)
  have h10 : 10 ≤ 10 ^ n := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hN0 : 10 ^ n - 1 ≠ 0 := by omega
  have hL1 : 2 ^ L ≤ 10 ^ n - 1 := Nat.log2_self_le hN0
  have hL2 : 10 ^ n - 1 < 2 ^ (L + 1) := Nat.lt_log2_self
  -- So 2^L < 10^n ≤ 2^(L+1).
  have hq1 : ((2 ^ L : ℕ) : ℚ) < ((10 ^ n : ℕ) : ℚ) := by exact_mod_cast (by omega)
  have hq2 : ((10 ^ n : ℕ) : ℚ) ≤ ((2 ^ (L + 1) : ℕ) : ℚ) := by exact_mod_cast (by omega)
  push_cast at hq1 hq2
  rw [pow_succ] at hq2
  have hN : (0 : ℚ) < 10 ^ n := by positivity
  -- 10^−n / 2^(−128 − L) = 2^128 · 2^L / 10^n.
  have hval : (10 : ℚ) ^ (-(n : ℤ)) / 2 ^ (-128 - (L : ℤ))
      = 2 ^ (128 : ℤ) * 2 ^ L / 10 ^ n := by
    rw [show (-128 - (L : ℤ)) = -((128 : ℤ) + L) by ring, zpow_neg, zpow_neg,
      zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast]
    field_simp
  have h128 : (2 : ℚ) ^ (128 : ℤ) = 2 ^ (127 : ℤ) * 2 := by norm_num
  have h127 : (0 : ℚ) < 2 ^ (127 : ℤ) := by positivity
  apply pe_unique
  · rw [hval, le_div_iff₀ hN, h128]; nlinarith
  · rw [hval, div_lt_iff₀ hN]; nlinarith

/-- **The integer table is the proven table**: pmNat p = pm p for every p. -/
theorem pmNat_eq (p : ℤ) : pmNat p = pm p := by
  unfold pmNat pm pmR
  split_ifs with hp hL
  · -- p = n ≥ 0 and L ≤ 127: pmℝ is the natural 10^n · 2^(127 − L).
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = n := ⟨p.toNat, by omega⟩
    simp only [Int.toNat_natCast] at hL
    rw [pe_of_nonneg, Int.toNat_natCast]
    have hexp : (Nat.log2 (10 ^ n) : ℤ) - 127 = -((127 - Nat.log2 (10 ^ n) : ℕ) : ℤ) := by
      omega
    rw [hexp, zpow_neg, zpow_natCast, zpow_natCast, div_inv_eq_mul]
    have : (10 : ℚ) ^ n * 2 ^ (127 - Nat.log2 (10 ^ n))
        = ((10 ^ n * 2 ^ (127 - Nat.log2 (10 ^ n)) : ℕ) : ℚ) := by push_cast; ring
    rw [this, Nat.ceil_natCast]
  · -- p = n ≥ 0 and L > 127: pmℝ = 10^n / 2^(L − 127).
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = n := ⟨p.toNat, by omega⟩
    simp only [Int.toNat_natCast] at hL
    rw [pe_of_nonneg, Int.toNat_natCast]
    have hexp : (Nat.log2 (10 ^ n) : ℤ) - 127 = ((Nat.log2 (10 ^ n) - 127 : ℕ) : ℤ) := by
      omega
    rw [hexp, zpow_natCast, zpow_natCast]
    have : (10 : ℚ) ^ n / 2 ^ (Nat.log2 (10 ^ n) - 127)
        = ((10 ^ n : ℕ) : ℚ) / ((2 ^ (Nat.log2 (10 ^ n) - 127) : ℕ) : ℚ) := by push_cast; ring
    rw [this, ceil_natCast_div (by positivity)]
  · -- p = −n < 0: pmℝ = 2^(128 + L') / 10^n.
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = -(n : ℤ) := ⟨(-p).toNat, by omega⟩
    have hn : 1 ≤ n := by omega
    rw [pe_of_neg n hn, neg_neg, Int.toNat_natCast]
    have : (10 : ℚ) ^ (-(n : ℤ)) / 2 ^ (-128 - (Nat.log2 (10 ^ n - 1) : ℤ))
        = ((2 ^ (128 + Nat.log2 (10 ^ n - 1)) : ℕ) : ℚ) / ((10 ^ n : ℕ) : ℚ) := by
      rw [show (-128 - (Nat.log2 (10 ^ n - 1) : ℤ))
          = -(((128 + Nat.log2 (10 ^ n - 1) : ℕ)) : ℤ) by push_cast; ring,
        zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      push_cast
      field_simp
    rw [this, ceil_natCast_div (by positivity)]

/-! ### Every entry fits in 128 bits -/

/-- pm ≥ 2^127: the top bit of every entry is set. -/
theorem two_pow_127_le_pm (p : ℤ) : 2 ^ 127 ≤ pm p := by
  have h : ((2 ^ 127 : ℕ) : ℚ) ≤ pmR p := by
    have : ((2 ^ 127 : ℕ) : ℚ) = (2 : ℚ) ^ (127 : ℤ) := by norm_num
    rw [this]
    exact pmR_ge p
  show 2 ^ 127 ≤ ⌈pmR p⌉₊
  exact Nat.cast_le.mp (h.trans (Nat.le_ceil _))

/-- `tableFits lo k = true`: the entries for p = lo, …, lo + k − 1 are below 2^128. -/
def tableFits (lo : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (pmNat (lo + k) < 2 ^ 128) && tableFits lo k

theorem tableFits_spec {lo : ℤ} {k : ℕ} (h : tableFits lo k = true) {i : ℕ} (hi : i < k) :
    pmNat (lo + i) < 2 ^ 128 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [tableFits, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h.2 hlt
    · rw [heq]; exact h.1

/-- Checked by the kernel: the 801 entries for p ∈ [−400, 400] are below 2^128. -/
theorem tableFits_all : tableFits (-400) 801 = true := by decide +kernel

/-- pm < 2^128 for p ∈ [−400, 400], so each entry is two 64-bit words. -/
theorem pm_lt_two_pow_128 {p : ℤ} (h1 : -400 ≤ p) (h2 : p ≤ 400) : pm p < 2 ^ 128 := by
  have := tableFits_spec tableFits_all (i := (p + 400).toNat) (by omega)
  rwa [show (-400 : ℤ) + ((p + 400).toNat : ℕ) = p by omega, pmNat_eq] at this

end Uscale
