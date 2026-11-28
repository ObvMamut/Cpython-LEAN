/-
The p and shift ranges of Short and FixedWidth, so that their proofs can call
`uscale_correct` with lp = log2_pow10 p (docs/PROOF.md#theorem-map).

Source: Russ Cox, "Floating-Point Printing and Parsing Can Be Simple And Fast", `func Short`
and `func FixedWidth` (fpfmt/fpfmt.go:96–110 and 198–232).

What this file proves.
* `uscale_correct_of_shiftOk`: `uscale_correct` with lp = log2_pow10 p, the C's choice, and
  its range hypotheses folded into one Boolean `shiftOk e p`: p in the C table's range
  [−308, 341] (inside `uscale_correct`'s |p| ≤ 400) and 1 ≤ s = −(e + log2_pow10 p + 3) ≤ 63.
* `shiftOk` for every e that unpack64 returns, in each of the four ways the two printers
  choose p, checked by the kernel:
  - FixedWidth, p = n − 1 − log10_pow2 (e + 63), e ∈ [−1137, 960], n ∈ [1, 18]
    (`fixed_shiftOk`); there p ranges over [−307, 341] and s over [1, 60];
  - Short, normal, p = −log10_pow2 (e + 11), e ∈ [−1085, 960] (`short_shiftOk_normal`);
  - Short, skewed, p = −skewed (e + 11), e ∈ [−1084, 960] (`short_shiftOk_skewed`);
  - Short, subnormal, z = 11 + (−1085 − e), p = −log10_pow2 (e + z), e ∈ [−1137, −1086]
    (`short_shiftOk_subnormal`); there p = 324 always.
  In Short p ranges over [−292, 324] and s over [5, 58].

Relies on: Logs.lean (`log10_pow2`, `log2_pow10`, `skewed`, `pe_eq_log2_pow10`), Fast.lean
(`uscale_correct`). No `native_decide`.

Where it departs from Cox: nothing; these are the formulas of his Go code.
-/
import Uscale.Fast
import Uscale.Logs

namespace Uscale

/-- p ∈ [−308, 341], the C table's range (PackedTable.lean), and the shift
s = −(e + log2_pow10 p + 3) is in [1, 63]. -/
def shiftOk (e p : ℤ) : Bool :=
  decide (-308 ≤ p) && decide (p ≤ 341) && decide (1 ≤ -(e + log2_pow10 p + 3)) &&
    decide (-(e + log2_pow10 p + 3) ≤ 63)

/-- **The fast uscale is exact**, with lp = log2_pow10 p as the C computes it. -/
theorem uscale_correct_of_shiftOk (x : ℕ) (e p : ℤ) (hx1 : 2 ^ 62 ≤ x) (hx2 : x < 2 ^ 64)
    (hx9 : 2 ^ 9 ∣ x) (h : shiftOk e p = true) :
    (uscale x (prescale e p (log2_pow10 p)) : ℤ) = uscaleQ x e p := by
  simp only [shiftOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine uscale_correct x e p _ hx1 hx2 hx9 (abs_le.mpr ⟨by omega, by omega⟩) ?_ h3 h4
  rw [pe_eq_log2_pow10 (by omega) (by omega)]
  ring

/-- `allOk f lo k = true`: f (lo + i) = true for i < k. -/
def allOk (f : ℤ → Bool) (lo : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 => f (lo + k) && allOk f lo k

theorem allOk_spec {f : ℤ → Bool} {lo : ℤ} {k : ℕ} (h : allOk f lo k = true) {i : ℕ}
    (hi : i < k) : f (lo + i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [allOk, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h.2 hlt
    · rw [heq]; exact h.1

/-- Reads an `allOk` over [lo, lo + k − 1] at one point. -/
theorem allOk_at {f : ℤ → Bool} {lo : ℤ} {k : ℕ} (h : allOk f lo k = true) {e : ℤ}
    (h1 : lo ≤ e) (h2 : e < lo + k) : f e = true := by
  have := allOk_spec h (i := (e - lo).toNat) (by omega)
  rwa [show lo + ((e - lo).toNat : ℕ) = e by omega] at this

/-- FixedWidth's p for n digits. -/
def fixedP (e n : ℤ) : ℤ := n - 1 - log10_pow2 (e + 63)

/-- Checked by the kernel: FixedWidth's p and s are in range for e ∈ [−1137, 960] and
n ∈ [1, 18] (2098 × 18 pairs). -/
theorem fixed_check :
    allOk (fun e => allOk (fun n => shiftOk e (fixedP e n)) 1 18) (-1137) 2098 = true := by
  decide +kernel

theorem fixed_shiftOk {e n : ℤ} (he1 : -1137 ≤ e) (he2 : e ≤ 960) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 18) : shiftOk e (n - 1 - log10_pow2 (e + 63)) = true :=
  allOk_at (allOk_at fixed_check he1 (by omega)) hn1 (by omega)

/-- Checked by the kernel: Short's p and s for a normal, symmetric footprint. -/
theorem short_check_normal :
    allOk (fun e => shiftOk e (-log10_pow2 (e + 11))) (-1085) 2046 = true := by
  decide +kernel

theorem short_shiftOk_normal {e : ℤ} (he1 : -1085 ≤ e) (he2 : e ≤ 960) :
    shiftOk e (-log10_pow2 (e + 11)) = true :=
  allOk_at short_check_normal he1 (by omega)

/-- Checked by the kernel: Short's p and s for a skewed footprint (a power of two above the
smallest normal). -/
theorem short_check_skewed :
    allOk (fun e => shiftOk e (-skewed (e + 11))) (-1084) 2045 = true := by
  decide +kernel

theorem short_shiftOk_skewed {e : ℤ} (he1 : -1084 ≤ e) (he2 : e ≤ 960) :
    shiftOk e (-skewed (e + 11)) = true :=
  allOk_at short_check_skewed he1 (by omega)

/-- Checked by the kernel: Short's p and s for a subnormal, z = 11 + (−1085 − e). -/
theorem short_check_subnormal :
    allOk (fun e => shiftOk e (-log10_pow2 (e + (11 + (-1085 - e))))) (-1137) 52 = true := by
  decide +kernel

theorem short_shiftOk_subnormal {e : ℤ} (he1 : -1137 ≤ e) (he2 : e ≤ -1086) :
    shiftOk e (-log10_pow2 (e + (11 + (-1085 - e)))) = true :=
  allOk_at short_check_subnormal he1 (by omega)

end Uscale
