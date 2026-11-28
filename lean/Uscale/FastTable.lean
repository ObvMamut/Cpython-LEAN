/-
The table in Cox's optimized form, pm = hi · 2^64 − lo, and the large powers check that the
fast uscale needs (docs/ARCHITECTURE.md#powers-of-ten-table).

Source: Russ Cox, "Floating-Point Printing and Parsing Can Be Simple And Fast", section
"Omit Needless Multiplications": "we will change the pmHiLo from representing hi·2^64+lo to
hi·2^64−lo", so that the high word hi = ⌈pm / 2^64⌉ is rounded up.

What this file proves:
* `pmNat_add_pmLo`, `pmLo_lt`: pm = hi · 2^64 − lo with 0 ≤ lo < 2^64, for every p.
* `two_pow_63_le_pmHi`, `pmHi_lt`: 2^63 ≤ hi < 2^64 for |p| ≤ 400, so hi is one 64-bit word
  with its top bit set. The upper bound is a kernel check (`hiFits_all`): hi < 2^64 needs
  pm ≤ 2^128 − 2^64, which pm < 2^128 alone does not give.
* `inner_of_checkFast`: for every large power, 28 ≤ |p| ≤ 400, and every x′ ∈ [2^53, 2^55),
  2^55 < x′ · pm mod 2^121 ≤ 2^121 − 2^55. The kernel checks it for all 746 entries
  (`checkFastAll_true`), two `checkGe` calls per entry, one of them on −pm mod 2^121.

Relies on: `pmNat` and `pmNat_eq` (Table.lean), `checkGe` and `checkGe_correct`
(LargePow.lean), `two_pow_127_le_pm` (Table.lean). No `native_decide`.

Where it departs from Cox. M2's check (`checkEntry`) bounds the middle from below only, which
is all that the unoptimized uscale needs. The optimized uscale also needs a bound from above:
its fix-up ignores the borrow out of the discarded low word of x · lo, and that borrow
matters only when x · pm mod 2^N is within 2^64 of 2^N (see Fast.lean). Cox's text does not
state this second check; it is new here. The x′ range [2^53, 2^55) is x / 2^9 for the 63- and
64-bit inputs that Short and FixedWidth pass, all multiples of 2^9.
-/
import Uscale.LargePow

namespace Uscale

/-! ### hi and lo -/

/-- The high word of the table entry, rounded up: hi = ⌈pm / 2^64⌉.
Lean twin of the first column of `uscale_pow10` in c/uscale_pow10.h. -/
def pmHi (p : ℤ) : ℕ := (pmNat p + 2 ^ 64 - 1) / 2 ^ 64

/-- The low word, the amount hi · 2^64 overshoots pm: lo = hi · 2^64 − pm.
Lean twin of the second column of `uscale_pow10` in c/uscale_pow10.h. -/
def pmLo (p : ℤ) : ℕ := pmHi p * 2 ^ 64 - pmNat p

/-- pm + lo = hi · 2^64, that is, pm = hi · 2^64 − lo. -/
theorem pmNat_add_pmLo (p : ℤ) : pmNat p + pmLo p = pmHi p * 2 ^ 64 := by
  unfold pmLo pmHi
  omega

/-- lo < 2^64, for every p. -/
theorem pmLo_lt (p : ℤ) : pmLo p < 2 ^ 64 := by
  unfold pmLo pmHi
  omega

/-- hi ≥ 2^63, for every p, since pm ≥ 2^127. -/
theorem two_pow_63_le_pmHi (p : ℤ) : 2 ^ 63 ≤ pmHi p := by
  have h := two_pow_127_le_pm p
  rw [← pmNat_eq] at h
  unfold pmHi
  omega

/-- `hiFits lo k = true`: the high words for p = lo, …, lo + k − 1 are below 2^64. -/
def hiFits (lo : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (pmHi (lo + k) < 2 ^ 64) && hiFits lo k

theorem hiFits_spec {lo : ℤ} {k : ℕ} (h : hiFits lo k = true) {i : ℕ} (hi : i < k) :
    pmHi (lo + i) < 2 ^ 64 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [hiFits, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h.2 hlt
    · rw [heq]; exact h.1

/-- Checked by the kernel: the 801 high words for p ∈ [−400, 400] are below 2^64. -/
theorem hiFits_all : hiFits (-400) 801 = true := by decide +kernel

/-- hi < 2^64 for p ∈ [−400, 400]: the rounded-up high word is still one 64-bit word. -/
theorem pmHi_lt {p : ℤ} (h1 : -400 ≤ p) (h2 : p ≤ 400) : pmHi p < 2 ^ 64 := by
  have := hiFits_spec hiFits_all (i := (p + 400).toNat) (by omega)
  rwa [show (-400 : ℤ) + ((p + 400).toNat : ℕ) = p by omega] at this

/-! ### The large powers check for the fast uscale -/

/-- The check for one table entry c: every x′ ∈ [2^53, 2^55) has
2^55 + 1 ≤ c · x′ mod 2^121 (first call) and 2^55 ≤ (−c) · x′ mod 2^121 (second call), where
−c mod 2^121 is 2^121 − c mod 2^121. -/
def checkFast (c : ℕ) : Bool :=
  checkGe 300 c (2 ^ 121) (2 ^ 55 + 1) (2 ^ 53) (2 ^ 55 - 1) &&
    checkGe 300 (2 ^ 121 - c % 2 ^ 121) (2 ^ 121) (2 ^ 55) (2 ^ 53) (2 ^ 55 - 1)

/-- (−c) · x mod M ≥ L > 0 gives c · x mod M ≤ M − L. -/
theorem mod_add_le_of_neg {c M L x : ℕ} (hM : 0 < M) (hL : 0 < L)
    (h : L ≤ (M - c % M) * x % M) : c * x % M + L ≤ M := by
  -- c · x + (M − c mod M) · x = M · (c / M + 1) · x is a multiple of M.
  have hsum : (c * x + (M - c % M) * x) % M = 0 := by
    have hc : c + (M - c % M) = M * (c / M + 1) := by
      have := Nat.div_add_mod c M
      have := Nat.mod_lt c hM
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [← Nat.add_mul, hc, Nat.mul_assoc, Nat.mul_mod_right]
  rw [Nat.add_mod] at hsum
  have h1 := Nat.mod_lt (c * x) hM
  have h2 := Nat.mod_lt ((M - c % M) * x) hM
  -- The two residues add up to 0 or M, and the second is positive, so they add up to M.
  have hlt : c * x % M + (M - c % M) * x % M < 2 * M := by omega
  have hM' : c * x % M + (M - c % M) * x % M = M := by
    rcases Nat.lt_or_ge (c * x % M + (M - c % M) * x % M) M with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at hsum
      omega
    · have : (c * x % M + (M - c % M) * x % M) % M
          = c * x % M + (M - c % M) * x % M - M := by
        rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)]
      omega
  omega

/-- What a passing `checkFast c` gives: for every x′ ∈ [2^53, 2^55),
2^55 < c · x′ mod 2^121 and c · x′ mod 2^121 + 2^55 ≤ 2^121. -/
theorem checkFast_spec {c : ℕ} (h : checkFast c = true) {x : ℕ} (hx1 : 2 ^ 53 ≤ x)
    (hx2 : x < 2 ^ 55) : 2 ^ 55 < c * x % 2 ^ 121 ∧ c * x % 2 ^ 121 + 2 ^ 55 ≤ 2 ^ 121 := by
  simp only [checkFast, Bool.and_eq_true] at h
  have hlo := checkGe_correct h.1 hx1 (by omega)
  have hhi := checkGe_correct h.2 hx1 (by omega)
  exact ⟨by omega, mod_add_le_of_neg (by positivity) (by positivity) hhi⟩

/-- `checkFastRange lo k = true`: the entries for p = lo, …, lo + k − 1 all pass. -/
def checkFastRange (lo : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkFast (pmNat (lo + k)) && checkFastRange lo k

theorem checkFastRange_spec {lo : ℤ} {k : ℕ} (h : checkFastRange lo k = true) {i : ℕ}
    (hi : i < k) : checkFast (pmNat (lo + i)) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checkFastRange, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h.2 hlt
    · rw [heq]; exact h.1

/-- Every large power, p ∈ [−400, −28] ∪ [28, 400] (746 entries), passes `checkFast`. -/
def checkFastAll : Bool := checkFastRange (-400) 373 && checkFastRange 28 373

/-- The fast uscale's check, evaluated by the kernel. -/
theorem checkFastAll_true : checkFastAll = true := by decide +kernel

theorem checkFast_of_large {p : ℤ} (h1 : 28 ≤ |p|) (h2 : |p| ≤ 400) :
    checkFast (pmNat p) = true := by
  have h := checkFastAll_true
  simp only [checkFastAll, Bool.and_eq_true] at h
  rcases abs_cases p with ⟨hp, _⟩ | ⟨hp, _⟩
  · have := checkFastRange_spec h.2 (i := (p - 28).toNat) (by omega)
    rwa [show (28 : ℤ) + ((p - 28).toNat : ℕ) = p by omega] at this
  · have := checkFastRange_spec h.1 (i := (p + 400).toNat) (by omega)
    rwa [show (-400 : ℤ) + ((p + 400).toNat : ℕ) = p by omega] at this

end Uscale
