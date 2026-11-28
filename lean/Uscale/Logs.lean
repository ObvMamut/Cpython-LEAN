/-
Cox's fixed-point logarithms, and the ranges on which they are exact.

Source: Russ Cox, "Floating-Point Printing and Parsing Can Be Simple And Fast", the functions
`log10Pow2`, `log2Pow10` and `skewed` (fpfmt/fpfmt.go:78–88 and 234–238).

Each one is a multiply and an arithmetic right shift. An arithmetic right shift by s is floor
division by 2^s, and so is Lean's `/` on ℤ, which is Euclidean division: for a positive
divisor the two agree (`ediv_two_pow_eq_floor`, and core's `Int.shiftRight_eq_div_pow`).

What this file proves, each on the largest symmetric range [−R, R] where it is true:

| twin         | equals                       | exact on      | first failure | needed            |
|--------------|------------------------------|---------------|---------------|-------------------|
| `log10_pow2` | `Int.log 10 (2 ^ x)`         | [−1650, 1650] | x = ±1651     | [−1074, 1023]     |
| `log2_pow10` | `Int.log 2 (10 ^ x)`         | [−642, 642]   | x = ±643      | [−400, 400]       |
| `skewed`     | `Int.log 10 (3/4 · 2 ^ e)`   | [−2936, 2936] | e = 2937      | [−1074, 971]      |

The failures are proven too (`log10_pow2_ne_log`, and so on), so each range is the largest
symmetric one. The needed ranges: Short calls log10Pow2 and skewed at e + z ∈ [−1074, 971],
FixedWidth calls log10Pow2 at e + 63 ∈ [−1074, 1023], and log2Pow10 runs over the range of
`uscale_correct`, p ∈ [−400, 400]. The C calls it on less: the packed table's p ∈ [−308, 341]
(PackedTable.lean) and mode 3's router at p ∈ [−309, 341] (Mode3Fast.lean). Finally, the table
exponent of Scale.lean is pe p = log2_pow10 p − 127 on [−642, 642] (`pe_eq_log2_pow10`).

How: for each x in range the kernel checks, with natural numbers only, that the twin's value
k satisfies b^k ≤ A / B < b^(k+1), where A / B is the argument as a fraction of naturals
(`powBounds`, `logCheck`, `decide +kernel`). `log_eq_of_powBounds` turns that into the
`Int.log` statement.

Relies on: Mathlib's `Int.log` and its Galois connection with zpow (`Int.zpow_le_iff_le_log`,
`Int.lt_zpow_iff_log_lt`, `Int.clog_inv`); `pe` from Scale.lean. The range checks run in the
kernel with `decide +kernel`; the compiler is not trusted.
-/
import Uscale.Scale

namespace Uscale

/-! ### The twins -/

/-- Cox's `log10Pow2(x) = (x * 78913) >> 18`: ⌊x · log₁₀ 2⌋, with log₁₀ 2 ≈ 78913 / 2^18. -/
def log10_pow2 (x : ℤ) : ℤ := x * 78913 / 2 ^ 18

/-- Cox's `log2Pow10(x) = (x * 108853) >> 15`: ⌊x · log₂ 10⌋, with log₂ 10 ≈ 108853 / 2^15. -/
def log2_pow10 (x : ℤ) : ℤ := x * 108853 / 2 ^ 15

/-- Cox's `skewed(e) = (e*631305 - 261663) >> 21`: ⌊log₁₀(¾ · 2^e)⌋ = ⌊e · log₁₀ 2 − log₁₀ 4/3⌋,
the decimal exponent for the skewed footprint ¾ · 2^e. -/
def skewed (e : ℤ) : ℤ := (e * 631305 - 261663) / 2 ^ 21

/-- An arithmetic right shift by s is floor division by 2^s, and so is `/` on ℤ. Core's
`Int.shiftRight_eq_div_pow` gives x >>> s = x / 2^s. -/
theorem ediv_two_pow_eq_floor (x : ℤ) (s : ℕ) : x / 2 ^ s = ⌊(x : ℚ) / 2 ^ s⌋ := by
  have h := Rat.floor_intCast_div_natCast x (2 ^ s)
  push_cast at h
  exact h.symm

/-! ### From natural number bounds to `Int.log` -/

/-- `powBounds b A B k`: b^k ≤ A / B < b^(k+1), with naturals only. For k = j ≥ 0 that is
b^j · B ≤ A < b^(j+1) · B; for k = −(j+1) < 0 it is B ≤ A · b^(j+1) and A · b^j < B. -/
def powBounds (b A B : ℕ) : ℤ → Bool
  | .ofNat j => b ^ j * B ≤ A && A < b ^ (j + 1) * B
  | .negSucc j => B ≤ A * b ^ (j + 1) && A * b ^ j < B

/-- k = ⌊log_b r⌋ as soon as b^k ≤ r < b^(k+1). -/
theorem log_eq_of_bounds {b : ℕ} (hb : 1 < b) {r : ℚ} {k : ℤ} (h1 : (b : ℚ) ^ k ≤ r)
    (h2 : r < (b : ℚ) ^ (k + 1)) : Int.log b r = k := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  have hr : 0 < r := lt_of_lt_of_le (zpow_pos hb' k) h1
  have g1 := (Int.zpow_le_iff_le_log hb hr).mp h1
  have g2 := (Int.lt_zpow_iff_log_lt hb hr).mp h2
  omega

/-- What the kernel checks is enough: `powBounds b A B k` gives Int.log b (A / B) = k. -/
theorem log_eq_of_powBounds {b A B : ℕ} (hb : 1 < b) (hB : 0 < B) {k : ℤ}
    (h : powBounds b A B k = true) : Int.log b ((A : ℚ) / B) = k := by
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  have hb' : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  cases k with
  | ofNat j =>
    simp only [powBounds, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : ((b ^ j * B : ℕ) : ℚ) ≤ A := by exact_mod_cast h.1
    have h2 : (A : ℚ) < ((b ^ (j + 1) * B : ℕ) : ℚ) := by exact_mod_cast h.2
    push_cast at h1 h2
    refine log_eq_of_bounds hb ?_ ?_
    · rw [Int.ofNat_eq_natCast, zpow_natCast, le_div_iff₀ hB']
      exact h1
    · rw [Int.ofNat_eq_natCast, ← Nat.cast_succ, zpow_natCast, div_lt_iff₀ hB']
      exact h2
  | negSucc j =>
    simp only [powBounds, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (B : ℚ) ≤ ((A * b ^ (j + 1) : ℕ) : ℚ) := by exact_mod_cast h.1
    have h2 : ((A * b ^ j : ℕ) : ℚ) < B := by exact_mod_cast h.2
    push_cast at h1 h2
    have hj : Int.negSucc j + 1 = -(j : ℤ) := by rw [Int.negSucc_eq]; ring
    refine log_eq_of_bounds hb ?_ ?_
    · rw [zpow_negSucc, inv_eq_one_div, div_le_div_iff₀ (by positivity) hB']
      linarith
    · rw [hj, zpow_neg, zpow_natCast, inv_eq_one_div, div_lt_div_iff₀ hB' (by positivity)]
      linarith

/-- c^x as a fraction of naturals: c^(max x 0) / c^(max (−x) 0). -/
theorem zpow_eq_div_toNat (c : ℕ) (hc : c ≠ 0) (x : ℤ) :
    (c : ℚ) ^ x = ((c ^ x.toNat : ℕ) : ℚ) / ((c ^ (-x).toNat : ℕ) : ℚ) := by
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  push_cast
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hc', Int.toNat_sub_toNat_neg]

/-- The same, for a numeral base such as 2 or 10. -/
theorem zpow_eq_div_toNat' (c : ℕ) [c.AtLeastTwo] (x : ℤ) :
    (OfNat.ofNat c : ℚ) ^ x = ((c ^ x.toNat : ℕ) : ℚ) / ((c ^ (-x).toNat : ℕ) : ℚ) := by
  have hc : c ≠ 0 := by have := Nat.AtLeastTwo.prop (n := c); omega
  rw [← zpow_eq_div_toNat c hc x]; rfl

/-! ### The kernel checker -/

/-- `logCheck f b num den lo k = true`: for x = lo, …, lo + k − 1,
`powBounds b (num x) (den x) (f x)`, that is, f x = ⌊log_b (num x / den x)⌋. -/
def logCheck (f : ℤ → ℤ) (b : ℕ) (num den : ℤ → ℕ) (lo : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 => powBounds b (num (lo + k)) (den (lo + k)) (f (lo + k)) && logCheck f b num den lo k

theorem logCheck_spec {f : ℤ → ℤ} {b : ℕ} {num den : ℤ → ℕ} {lo : ℤ} {k : ℕ}
    (h : logCheck f b num den lo k = true) {i : ℕ} (hi : i < k) :
    powBounds b (num (lo + i)) (den (lo + i)) (f (lo + i)) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [logCheck, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h.2 hlt
    · rw [heq]; exact h.1

/-- Reads a `logCheck` over [−R, R] at one x in that range. -/
theorem powBounds_of_logCheck {f : ℤ → ℤ} {b : ℕ} {num den : ℤ → ℕ} {R : ℕ}
    (h : logCheck f b num den (-R) (2 * R + 1) = true) {x : ℤ} (h1 : -R ≤ x) (h2 : x ≤ R) :
    powBounds b (num x) (den x) (f x) = true := by
  have := logCheck_spec h (i := (x + R).toNat) (by omega)
  rwa [show -(R : ℤ) + ((x + R).toNat : ℕ) = x by omega] at this

/-! ### log10_pow2 -/

/-- Checked by the kernel: log10_pow2 x = ⌊log₁₀ 2^x⌋ for the 3301 values x ∈ [−1650, 1650]. -/
theorem logCheck_log10_pow2 :
    logCheck log10_pow2 10 (fun x => 2 ^ x.toNat) (fun x => 2 ^ (-x).toNat) (-1650) 3301
      = true := by
  decide +kernel

/-- **log10_pow2 is exact** on [−1650, 1650]: it is ⌊log₁₀ 2^x⌋. -/
theorem log10_pow2_eq {x : ℤ} (h1 : -1650 ≤ x) (h2 : x ≤ 1650) :
    log10_pow2 x = Int.log 10 ((2 : ℚ) ^ x) := by
  have h := powBounds_of_logCheck (R := 1650) logCheck_log10_pow2 h1 h2
  rw [zpow_eq_div_toNat' 2 x, log_eq_of_powBounds (by norm_num) (by positivity) h]

/-- … and not beyond: at x = ±1651 it is off by one. -/
theorem log10_pow2_ne_log :
    log10_pow2 1651 ≠ Int.log 10 ((2 : ℚ) ^ (1651 : ℤ)) ∧
      log10_pow2 (-1651) ≠ Int.log 10 ((2 : ℚ) ^ (-1651 : ℤ)) := by
  have e1 : Int.log 10 ((2 : ℚ) ^ (1651 : ℤ)) = 497 := by
    rw [zpow_eq_div_toNat' 2 1651]
    exact log_eq_of_powBounds (by norm_num) (pow_pos (by norm_num) _) (by decide +kernel)
  have e2 : Int.log 10 ((2 : ℚ) ^ (-1651 : ℤ)) = -498 := by
    rw [zpow_eq_div_toNat' 2 (-1651)]
    exact log_eq_of_powBounds (by norm_num) (pow_pos (by norm_num) _) (by decide +kernel)
  rw [e1, e2]
  constructor <;> decide

/-! ### log2_pow10 -/

/-- Checked by the kernel: log2_pow10 x = ⌊log₂ 10^x⌋ for the 1285 values x ∈ [−642, 642]. -/
theorem logCheck_log2_pow10 :
    logCheck log2_pow10 2 (fun x => 10 ^ x.toNat) (fun x => 10 ^ (-x).toNat) (-642) 1285
      = true := by
  decide +kernel

/-- **log2_pow10 is exact** on [−642, 642]: it is ⌊log₂ 10^x⌋. -/
theorem log2_pow10_eq {x : ℤ} (h1 : -642 ≤ x) (h2 : x ≤ 642) :
    log2_pow10 x = Int.log 2 ((10 : ℚ) ^ x) := by
  have h := powBounds_of_logCheck (R := 642) logCheck_log2_pow10 h1 h2
  rw [zpow_eq_div_toNat' 10 x, log_eq_of_powBounds (by norm_num) (by positivity) h]

/-- … and not beyond: at x = ±643 it is off by one. -/
theorem log2_pow10_ne_log :
    log2_pow10 643 ≠ Int.log 2 ((10 : ℚ) ^ (643 : ℤ)) ∧
      log2_pow10 (-643) ≠ Int.log 2 ((10 : ℚ) ^ (-643 : ℤ)) := by
  have e1 : Int.log 2 ((10 : ℚ) ^ (643 : ℤ)) = 2135 := by
    rw [zpow_eq_div_toNat' 10 643]
    exact log_eq_of_powBounds (by norm_num) (pow_pos (by norm_num) _) (by decide +kernel)
  have e2 : Int.log 2 ((10 : ℚ) ^ (-643 : ℤ)) = -2136 := by
    rw [zpow_eq_div_toNat' 10 (-643)]
    exact log_eq_of_powBounds (by norm_num) (pow_pos (by norm_num) _) (by decide +kernel)
  rw [e1, e2]
  constructor <;> decide

/-- The table exponent is ⌊log₂ 10^p⌋ − 127, for every p: ⌈log₂ 10^−p⌉ = −⌊log₂ 10^p⌋. -/
theorem pe_eq_log (p : ℤ) : pe p = Int.log 2 ((10 : ℚ) ^ p) - 127 := by
  rw [pe, zpow_neg, Int.clog_inv]
  ring

/-- **M2's exponent is log2_pow10**: pe p = log2_pow10 p − 127 on [−642, 642], which
contains the proofs' range [−400, 400] and the C table's [−308, 341]. -/
theorem pe_eq_log2_pow10 {p : ℤ} (h1 : -642 ≤ p) (h2 : p ≤ 642) :
    pe p = log2_pow10 p - 127 := by
  rw [pe_eq_log, log2_pow10_eq h1 h2]

/-! ### skewed -/

/-- ¾ · 2^e as a fraction of naturals. -/
theorem skewed_arg_eq (e : ℤ) :
    (3 / 4 : ℚ) * 2 ^ e = ((3 * 2 ^ e.toNat : ℕ) : ℚ) / ((4 * 2 ^ (-e).toNat : ℕ) : ℚ) := by
  have hz := zpow_eq_div_toNat 2 (by norm_num) e
  push_cast at hz ⊢
  rw [hz]
  field_simp

/-- Checked by the kernel: skewed e = ⌊log₁₀(¾ · 2^e)⌋ for the 5873 values e ∈ [−2936, 2936]. -/
theorem logCheck_skewed :
    logCheck skewed 10 (fun e => 3 * 2 ^ e.toNat) (fun e => 4 * 2 ^ (-e).toNat) (-2936) 5873
      = true := by
  decide +kernel

/-- **skewed is exact** on [−2936, 2936]: it is ⌊log₁₀(¾ · 2^e)⌋. -/
theorem skewed_eq {e : ℤ} (h1 : -2936 ≤ e) (h2 : e ≤ 2936) :
    skewed e = Int.log 10 ((3 / 4 : ℚ) * 2 ^ e) := by
  have h := powBounds_of_logCheck (R := 2936) logCheck_skewed h1 h2
  rw [skewed_arg_eq, log_eq_of_powBounds (by norm_num) (by positivity) h]

/-- … and not beyond: at e = 2937 it is off by one. (At e = −2937 it is still exact.) -/
theorem skewed_ne_log : skewed 2937 ≠ Int.log 10 ((3 / 4 : ℚ) * 2 ^ (2937 : ℤ)) := by
  have e1 : Int.log 10 ((3 / 4 : ℚ) * 2 ^ (2937 : ℤ)) = 884 := by
    rw [skewed_arg_eq]
    exact log_eq_of_powBounds (by norm_num) (by positivity) (by decide +kernel)
  rw [e1]
  decide

end Uscale
