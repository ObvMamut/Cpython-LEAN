/-
The fast uscale on the inputs a decimal parser gives it: a full 64-bit x (D-39).

Source: Russ Cox, "Floating-Point Printing and Parsing Can Be Simple And Fast", `func Parse`
(fpfmt/fpfmt.go), and "Fast Unrounded Scaling: Proof by Ivy", section "Large Powers,
Parsing". Parse passes x = d << (64 − bits d) for a decimal d < 10^19, so x is any value in
[2^63, 2^64), and D-39 has the C decline unless s = −(e + lp + 3) lies in [8, 63].

What this file proves.
* `uscale_correct_parse`: for 2^63 ≤ x < 2^64, |p| ≤ 400, lp = pe p + 127 (= ⌊log₂ 10^p⌋)
  and 8 ≤ s = −(e + lp + 3) ≤ 63,
    uscale x (prescale e p lp) = uscaleQ x e p = ⟨x · 2^e · 10^p⟩,
  with no divisibility hypothesis on x (Fast.lean's `uscale_correct` needs 2^9 ∣ x).
* `uscale_correct_parse_of_range`: the same with lp = log2_pow10 p, the C's choice, for
  p in the C table's range [−308, 341].

How. Fast.lean's `uscale_eq_of_inner` reduces the theorem to `Inner x p N`,
2^64 < x · pm mod 2^N ≤ 2^N − 2^64 with N = s + 129 ≥ 137, for inexact results.
* |p| ≤ 27: Fast.lean's `uscale_correct_small`, which holds for any x < 2^64.
* 28 ≤ |p| ≤ 400, from below: M2's parsing check (`checkAll_parse`, b = 64 and m = 73) gives
  c · x mod 2^137 ≥ 2^65 for every x ∈ [2^63, 2^64).
* 28 ≤ |p| ≤ 400, from above: a new kernel check (`checkParseHiAll_true`) gives
  (−c) · x mod 2^137 ≥ 2^65, so c · x mod 2^137 ≤ 2^137 − 2^65 (`mod_add_le_of_neg`).
* Both bounds lift from 2^137 to 2^N, as `inner_large` lifts them from 2^121: x · c mod 2^N is
  2^137 · q + (x · c mod 2^137) with q < 2^(N − 137).

Relies on: Fast.lean (`uscale_eq_of_inner`, `uscale_correct_small`, `Inner`), LargePow.lean
(`checkGe_correct`, `checkAll_parse`, `checkEntry_of_checkAll`), FastTable.lean
(`mod_add_le_of_neg`), FastRange.lean (`allOk`), Logs.lean (`pe_eq_log2_pow10`), Table.lean
(`pmNat_eq`). No native_decide.

Where it departs from Cox. As in FastTable.lean: Cox's parsing check bounds the middle from
below only, which is all that the unoptimized uscale needs; the optimized fix-up also needs
the bound from above, which Cox does not state. It is checked here.
-/
import Uscale.FastRange

namespace Uscale

/-! ### The check from above, for parsing -/

/-- The upper-side check for one table entry c: every x ∈ [2^63, 2^64) has
2^65 ≤ (−c) · x mod 2^137, where −c mod 2^137 is 2^137 − c mod 2^137. -/
def checkParseHi (c : ℕ) : Bool :=
  checkGe 300 (2 ^ 137 - c % 2 ^ 137) (2 ^ 137) (2 ^ 65) (2 ^ 63) (2 ^ 64 - 1)

/-- Every large power, p ∈ [−400, −28] ∪ [28, 400] (746 entries), passes `checkParseHi`. -/
def checkParseHiAll : Bool :=
  allOk (fun p => checkParseHi (pmNat p)) (-400) 373 &&
    allOk (fun p => checkParseHi (pmNat p)) 28 373

/-- The parser's check from above, evaluated by the kernel. -/
theorem checkParseHiAll_true : checkParseHiAll = true := by decide +kernel

theorem checkParseHi_of_large {p : ℤ} (h1 : 28 ≤ |p|) (h2 : |p| ≤ 400) :
    checkParseHi (pmNat p) = true := by
  have h := checkParseHiAll_true
  simp only [checkParseHiAll, Bool.and_eq_true] at h
  rcases abs_cases p with ⟨hp, _⟩ | ⟨hp, _⟩
  · exact allOk_at (f := fun p => checkParseHi (pmNat p)) h.2 (by omega) (by omega)
  · exact allOk_at (f := fun p => checkParseHi (pmNat p)) h.1 (by omega) (by omega)

/-- Both checks for a large power: every x ∈ [2^63, 2^64) has
2^65 ≤ x · c mod 2^137 ≤ 2^137 − 2^65, with c = pm p. -/
theorem parse_mod_bounds {p : ℤ} (hp1 : 28 ≤ |p|) (hp2 : |p| ≤ 400) {x : ℕ}
    (hx1 : 2 ^ 63 ≤ x) (hx2 : x < 2 ^ 64) :
    2 ^ 65 ≤ x * pmNat p % 2 ^ 137 ∧ x * pmNat p % 2 ^ 137 + 2 ^ 65 ≤ 2 ^ 137 := by
  have hlo : checkGe 300 (pmNat p) (2 ^ 137) (2 ^ 65) (2 ^ 63) (2 ^ 64 - 1) = true := by
    rw [pmNat_eq]
    exact checkEntry_of_checkAll checkAll_parse hp1 hp2
  have h1 := checkGe_correct hlo hx1 (by omega)
  have h2 := checkGe_correct (checkParseHi_of_large hp1 hp2) hx1 (by omega)
  rw [Nat.mul_comm x]
  exact ⟨h1, mod_add_le_of_neg (by positivity) (by positivity) h2⟩

/-- Large powers, 28 ≤ |p| ≤ 400: `Inner` for every x ∈ [2^63, 2^64) and N ≥ 137. -/
theorem inner_large_parse {x : ℕ} {p : ℤ} {N : ℕ} (hx1 : 2 ^ 63 ≤ x) (hx2 : x < 2 ^ 64)
    (hp1 : 28 ≤ |p|) (hp2 : |p| ≤ 400) (hN : 137 ≤ N) : Inner x p N := by
  obtain ⟨hc1, hc2⟩ := parse_mod_bounds hp1 hp2 hx1 hx2
  unfold Inner
  set c := pmNat p
  -- Y = x · c mod 2^N has Y mod 2^137 = x · c mod 2^137.
  have hpowN : (2 : ℕ) ^ N = 2 ^ 137 * 2 ^ (N - 137) := by
    rw [← pow_add, show 137 + (N - 137) = N by omega]
  have hY : x * c % 2 ^ N % 2 ^ 137 = x * c % 2 ^ 137 :=
    Nat.mod_mod_of_dvd _ ⟨2 ^ (N - 137), hpowN⟩
  have hYlt : x * c % 2 ^ N < 2 ^ 137 * 2 ^ (N - 137) := by
    rw [← hpowN]; exact Nat.mod_lt _ (by positivity)
  have hYsplit := Nat.div_add_mod (x * c % 2 ^ N) (2 ^ 137)
  rw [hY] at hYsplit
  generalize x * c % 2 ^ N = Y at hYsplit hYlt ⊢
  rw [hpowN]
  generalize 2 ^ (N - 137) = K at hYlt ⊢
  have hq : Y / 2 ^ 137 < K := by
    by_contra h
    rw [not_lt] at h
    have : 2 ^ 137 * K ≤ 2 ^ 137 * (Y / 2 ^ 137) := Nat.mul_le_mul_left _ h
    omega
  have hq' : 2 ^ 137 * (Y / 2 ^ 137) + 2 ^ 137 ≤ 2 ^ 137 * K := by
    have := Nat.mul_le_mul_left (2 ^ 137) (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at this
    exact this
  constructor <;> omega

/-! ### The main theorem -/

/-- **The fast uscale is exact on parsing inputs.** For 2^63 ≤ x < 2^64, |p| ≤ 400,
lp = ⌊log₂ 10^p⌋ = pe p + 127 and 8 ≤ s = −(e + lp + 3) ≤ 63, Cox's optimized uscale
returns the exact unrounded value ⟨x · 2^e · 10^p⟩, read as an integer. -/
theorem uscale_correct_parse (x : ℕ) (e p lp : ℤ) (hx1 : 2 ^ 63 ≤ x) (hx2 : x < 2 ^ 64)
    (hp : |p| ≤ 400) (hlp : lp = pe p + 127) (hs1 : 8 ≤ -(e + lp + 3))
    (hs2 : -(e + lp + 3) ≤ 63) : (uscale x (prescale e p lp) : ℤ) = uscaleQ x e p := by
  by_cases hsmall : |p| ≤ 27
  · exact uscale_correct_small x e p lp hx2 hsmall hlp (by omega) hs2
  · have hp' := abs_le.mp hp
    refine uscale_eq_of_inner x e p lp hx2 hp'.1 hp'.2 hlp (by omega) hs2 (fun _ => ?_)
    exact inner_large_parse hx1 hx2 (by rw [not_le] at hsmall; exact hsmall) hp (by omega)

/-- **The fast uscale is exact on parsing inputs**, with lp = log2_pow10 p as the C computes
it, for p in the C table's range [−308, 341] and 8 ≤ s ≤ 63. -/
theorem uscale_correct_parse_of_range (x : ℕ) (e p : ℤ) (hx1 : 2 ^ 63 ≤ x)
    (hx2 : x < 2 ^ 64) (hp1 : -308 ≤ p) (hp2 : p ≤ 341) (hs1 : 8 ≤ -(e + log2_pow10 p + 3))
    (hs2 : -(e + log2_pow10 p + 3) ≤ 63) :
    (uscale x (prescale e p (log2_pow10 p)) : ℤ) = uscaleQ x e p := by
  refine uscale_correct_parse x e p _ hx1 hx2 (abs_le.mpr ⟨by omega, by omega⟩) ?_ hs1 hs2
  rw [pe_eq_log2_pow10 (by omega) (by omega)]
  ring

end Uscale
